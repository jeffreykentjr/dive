//! Whole-label selections for bounded SMT searches.

use dive_smt::Obligations;
use dive_symbolic::system::System;
use regex_lite::Regex;

use super::{Json, Row, UsageError};

#[derive(Clone, Debug)]
struct Filter {
    source: String,
    regex: Regex,
}

fn compile(key: &str, pattern: &str) -> Result<Option<Filter>, UsageError> {
    if pattern.is_empty() {
        return Ok(None);
    }
    let invalid = |err| UsageError::new(format!("invalid {key}: {err}"));
    // Check the expression by itself first. An unmatched parenthesis must
    // never let an alternative escape the full-label anchors.
    Regex::new(pattern).map_err(invalid)?;
    let regex = Regex::new(&format!(r"\A(?:{pattern})\z")).map_err(invalid)?;
    Ok(Some(Filter {
        source: pattern.to_owned(),
        regex,
    }))
}

/// Restrict a bounded SMT search to selected branches or invariant checks.
/// The default includes every branch and every check. Induction rejects
/// filters, since restricted coverage cannot establish a proof.
///
/// ```
/// use dive_api::symbolic::{CheckRequest, Strategy, UsageError};
/// let mut r = CheckRequest::new("M.tla".into(), "M.cfg".into(), Strategy::smt(Some(2), None));
/// r.guidance.set_transition("0->.*|1->0|2->1")?;
/// r.guidance.set_invariant("2->state0")?;
/// r.validate()?;
/// # Ok::<(), UsageError>(())
/// ```
#[derive(Clone, Debug, Default)]
pub struct Guidance {
    transition: Option<Filter>,
    invariant: Option<Filter>,
}

impl Guidance {
    /// Select whole labels of the form STEP->BRANCH. Step zero selects
    /// initial branches. An empty expression clears the selection.
    ///
    /// # Errors
    ///
    /// Returns a usage error for an invalid regular expression.
    pub fn set_transition(&mut self, pattern: &str) -> Result<(), UsageError> {
        self.transition = compile("--transition-filter", pattern)?;
        Ok(())
    }

    /// Select whole labels of the form STEP->stateINDEX. Both numbers
    /// start at zero. An empty expression clears the selection.
    ///
    /// # Errors
    ///
    /// Returns a usage error for an invalid regular expression.
    pub fn set_invariant(&mut self, pattern: &str) -> Result<(), UsageError> {
        self.invariant = compile("--invariant-filter", pattern)?;
        Ok(())
    }

    /// Whether any selection restricts the scope of this search.
    #[must_use]
    pub fn active(&self) -> bool {
        self.transition.is_some() || self.invariant.is_some()
    }

    pub(super) fn describe(&self, row: &mut Row) {
        if self.active() {
            row.insert("filtered", true);
        }
        if let Some(filter) = &self.transition {
            row.insert("transition_filter", filter.source.as_str());
        }
        if let Some(filter) = &self.invariant {
            row.insert("invariant_filter", filter.source.as_str());
        }
    }

    pub(super) fn bounded(
        &self,
        system: &System,
        bound: u32,
        row: &mut Row,
    ) -> Result<Obligations, String> {
        if !self.active() {
            return dive_smt::bounded(system, bound);
        }
        let mut skipped_transitions = 0_usize;
        let mut skipped_invariants = 0_usize;
        let mut last_step = 0_usize;
        let obligations = dive_smt::bounded_filtered(
            system,
            bound,
            |step, branch| {
                let keep = self
                    .transition
                    .as_ref()
                    .is_none_or(|f| f.regex.is_match(&format!("{step}->{branch}")));
                skipped_transitions += usize::from(!keep);
                if keep {
                    last_step = step;
                }
                keep
            },
            |step, index| {
                let keep = self
                    .invariant
                    .as_ref()
                    .is_none_or(|f| f.regex.is_match(&format!("{step}->state{index}")));
                skipped_invariants += usize::from(!keep);
                keep
            },
        )?;
        row.insert("skipped_transitions", skipped_transitions);
        row.insert("skipped_invariants", skipped_invariants);
        row.insert("last_selected_step", last_step);
        row.insert("initial_branches", system.init.len());
        let branches = system.actions.iter().flat_map(|a| &a.branches);
        row.insert("next_branches", branches.count());
        let names = system
            .invariants
            .iter()
            .map(|p| Json::from(p.name.as_str()));
        row.insert("invariant_names", Json::Array(names.collect()));
        Ok(obligations)
    }
}
