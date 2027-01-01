//! What the word that violates one property says about the others. The word is
//! a result already, so a limit met here does not take it away.

use std::collections::BTreeSet;

use dive_eval::{ErrorClass, EvalError};

use super::{GraphCheck, NativeWord};
use crate::analyze::{AnalysisError, EvaluationErrors, budget_limit, false_on};

/// The properties other than the one a word was found for.
#[derive(Clone, Debug, Default)]
pub struct Others {
    /// Those that are false on the word too.
    pub violated: Vec<String>,
    /// Those without an answer.
    pub open: Vec<Open>,
}

/// A property that could not be evaluated on a word.
#[derive(Clone, Debug)]
pub struct Open {
    /// Its name.
    pub property: String,
    /// The error of a part of it, and the failure that names the part. `None`
    /// when the run reached a limit or was canceled first.
    pub cause: Option<(Box<EvalError>, Box<AnalysisError>)>,
}

impl GraphCheck<'_> {
    /// Evaluates the properties that `word` does not name yet on it. The
    /// caller has confirmed `word` before, so a limit that the run reaches here
    /// leaves the remaining properties open.
    ///
    /// # Errors
    /// An inconsistency in dive.
    pub fn others(&self, word: &NativeWord) -> Result<Others, AnalysisError> {
        let mut others = Others::default();
        let _budget = crate::budget::enter(&self.options.budget);
        let Ok(_registration) = self.control.enter(&self.model.evaluator) else {
            return Err(AnalysisError::Inconsistent(
                "another driver owns evaluator control",
            ));
        };
        self.control
            .release_held_time(dive_runtime::budget::HoldPoint::OtherProperties);
        let mut stopped = false;
        let mut seen: BTreeSet<&str> = word.properties.iter().map(String::as_str).collect();
        for (claim, prepared) in self.model.property_claims().iter().zip(&self.plans) {
            if !seen.insert(&claim.name) {
                continue;
            }
            let mut errors = EvaluationErrors::default();
            let answer = if stopped {
                Err(AnalysisError::Limit(crate::budget::EXHAUSTED))
            } else {
                false_on(
                    self.model,
                    (&claim.name, &prepared.plan),
                    (&word.states, word.back_to, word.view_closing.as_ref()),
                    self.limits.atom_cells,
                    (&self.control, &mut errors),
                )
            };
            let cause = match answer {
                Ok(true) => {
                    others.violated.push(claim.name.clone());
                    continue;
                }
                Ok(false) => continue,
                Err(failure @ AnalysisError::Atom { .. }) => match errors.attributed {
                    Some(cause) if cause.class() != ErrorClass::Bug => {
                        Some((cause, Box::new(failure)))
                    }
                    _ => {
                        return Err(AnalysisError::Inconsistent(
                            "a property failed on the word of another one",
                        ));
                    }
                },
                Err(error) if stops(&error) => {
                    stopped = true;
                    None
                }
                Err(AnalysisError::Limit(_)) => None,
                Err(error) => return Err(error),
            };
            others.open.push(Open {
                property: claim.name.clone(),
                cause,
            });
        }
        Ok(others)
    }
}

/// Whether `error` ends the run, and not only the evaluation of one property.
fn stops(error: &AnalysisError) -> bool {
    budget_limit(error)
        || matches!(
            error,
            AnalysisError::Stopped(_) | AnalysisError::BudgetMeasurement(_)
        )
}
