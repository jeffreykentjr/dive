//! The plain claim of an evaluation error: the path to the last state is
//! valid, and evaluating one named place there raises the reported error.
//!
//! The claim says nothing about the order of the search, so it needs no
//! history and has no limit on states, variables or values. Ordinary
//! validation decides the path; this module decides the error on a fresh
//! runtime. An error of another kind or at another place refutes the claim.
//!
//! A check that the search does not reach is not a place of the error: a
//! constraint after one that excludes the state, or the `VIEW` of a state
//! outside the model.

use dive_eval::next::Flow;
use dive_eval::{Ec, ErrorClass, EvalError, HostControl, St};
use dive_model::{Model, Named};
use dive_value::Value;

use crate::temporal::{PartValues, TemporalError, TemporalRole};
use crate::validate::TraceHost;
use crate::{Check, ErrorEndpoint, ErrorPlace, Failure, State, Validation};

/// Evaluates `endpoint`'s place in the last of `states`, a valid path.
///
/// # Errors
/// An interruption, a resource failure or a bug, never an evaluation error of
/// the specification.
pub(crate) fn confirm(
    model: &Model,
    states: &[State],
    ec: &str,
    endpoint: &ErrorEndpoint,
    host: &TraceHost,
    control: Option<&dyn HostControl>,
) -> Result<Validation, EvalError> {
    let Some((state, before)) = states.split_last() else {
        return Ok(Validation::Unsupported("the trace has no states".into()));
    };
    let mut claim = Claim {
        model,
        ec,
        endpoint,
        host,
        control,
        open: None,
    };
    if let Some(refusal) = claim.preflight()? {
        return Ok(refusal);
    }
    let found = match (endpoint.place(), before.last()) {
        (ErrorPlace::Next, _) => claim.next(state)?,
        (ErrorPlace::View, _) => claim.view(state, states.len())?,
        (ErrorPlace::ActionProperty, Some(source)) => claim.any(
            &model.implied_actions,
            &St::action(source.clone(), state.clone()),
            before.len(),
        )?,
        (ErrorPlace::Constraint, _) => {
            let here = St::state(state.clone());
            claim.first(&model.constraints, &here, states.len())? == Reached::Claimed
        }
        (ErrorPlace::ActionConstraint, Some(source)) => {
            let here = St::state(state.clone());
            let step = St::action(source.clone(), state.clone());
            claim.first(&model.constraints, &here, states.len())? == Reached::All
                && claim.first(&model.action_constraints, &step, before.len())? == Reached::Claimed
        }
        (ErrorPlace::TemporalState, _) | (ErrorPlace::TemporalStep, Some(_)) => {
            claim.temporal(states)?
        }
        (
            ErrorPlace::ActionProperty | ErrorPlace::ActionConstraint | ErrorPlace::TemporalStep,
            None,
        ) => false,
    };
    poll(control)?;
    Ok(match claim.open {
        _ if found => Validation::Valid,
        Some(reason) => Validation::Unsupported(reason),
        None => Validation::Invalid(Failure {
            state: before.len(),
            check: Check::Ending,
            detail: format!(
                "evaluating {} does not raise the claimed error",
                endpoint.place().text()
            ),
        }),
    })
}

/// Whether some temporal property depends on a part that raises the error
/// `ec` at `endpoint` in the last of `states`, or on the last step when the
/// endpoint's place is [`ErrorPlace::TemporalStep`].
///
/// A part that the behavior up to that state does not need, such as the
/// conclusion of an implication that is already true, does not matter: the
/// property has its value without it. The state the last step leads to counts
/// too: where it makes the property true, the step does not matter. This
/// checks neither the initial state nor the steps.
///
/// # Errors
/// What the validator does not decide, an interruption or a bug.
pub fn temporal_error_matters(
    model: &Model,
    states: &[State],
    ec: &str,
    endpoint: &ErrorEndpoint,
) -> Result<bool, TemporalError> {
    temporal_error_role(model, states, ec, endpoint, &|_| true).map(|role| role.is_some())
}

/// The temporal property, among those of [`Model::implied_temporals`] whose
/// index `asks` accepts, or the fairness condition with the part that
/// [`temporal_error_matters`] finds.
///
/// # Errors
/// As [`temporal_error_matters`].
pub fn temporal_error_role(
    model: &Model,
    states: &[State],
    ec: &str,
    endpoint: &ErrorEndpoint,
    asks: &dyn Fn(usize) -> bool,
) -> Result<Option<TemporalRole>, TemporalError> {
    role(model, states, ec, endpoint, asks, None)
}

/// [`temporal_error_matters`] for one of many paths through the same states.
/// `ids` names the state at each position: equal numbers are equal states in
/// every call with the same `values`, which keeps what each part of the
/// properties gives in a state or on a step, so none is evaluated twice.
///
/// # Errors
/// As [`temporal_error_matters`].
pub fn temporal_error_matters_among(
    model: &Model,
    states: &[State],
    ids: &[usize],
    ec: &str,
    endpoint: &ErrorEndpoint,
    values: &mut PartValues,
) -> Result<bool, TemporalError> {
    if ids.len() != states.len() {
        return Err(TemporalError::Invalid(
            "a prefix with a state that has no number".into(),
        ));
    }
    role(model, states, ec, endpoint, &|_| true, Some((ids, values))).map(|role| role.is_some())
}

fn role(
    model: &Model,
    states: &[State],
    ec: &str,
    endpoint: &ErrorEndpoint,
    asks: &dyn Fn(usize) -> bool,
    known: Option<(&[usize], &mut PartValues)>,
) -> Result<Option<TemporalRole>, TemporalError> {
    let step = endpoint.place() == ErrorPlace::TemporalStep;
    let claims = |error: &EvalError| {
        error.class() == ErrorClass::Eval
            && error.ec().name() == ec
            && endpoint.matches(&model.ir, error)
    };
    crate::temporal::demands(model, states, step, &claims, asks, known)
}

/// How far a list of checks that stops at the first false one gets.
#[derive(PartialEq, Eq)]
enum Reached {
    /// Every check is true.
    All,
    /// One raises the claimed error.
    Claimed,
    /// One is false or raises another error, so no later one is evaluated.
    Stopped,
}

struct Claim<'a> {
    model: &'a Model,
    ec: &'a str,
    endpoint: &'a ErrorEndpoint,
    host: &'a TraceHost,
    control: Option<&'a dyn HostControl>,
    /// Why a place that did not raise the error leaves the claim open: its
    /// value is not specified (D-062), or the validator cannot evaluate it.
    open: Option<String>,
}

impl Claim<'_> {
    /// Refuses unsupported features, and side effects of the actions this
    /// claim runs again.
    fn preflight(&self) -> Result<Option<Validation>, EvalError> {
        if !matches!(self.endpoint.place(), ErrorPlace::Next | ErrorPlace::View) {
            return Ok(crate::next_error::feature_preflight(self.model));
        }
        crate::next_error::effects_preflight(self.model, false, self.control, Some(self.host))
    }

    /// Whether `error` is the claimed one.
    fn claims(&mut self, error: EvalError) -> Result<bool, EvalError> {
        match error.class() {
            ErrorClass::Eval => {
                Ok(error.ec().name() == self.ec && self.endpoint.matches(&self.model.ir, &error))
            }
            ErrorClass::Unsupported => {
                self.open.get_or_insert_with(|| error.to_string());
                Ok(false)
            }
            _ => Err(error),
        }
    }

    /// Evaluates `check` at `st`, whose level is `level`.
    fn check(&mut self, check: &Named, st: &St, level: usize) -> Result<Reached, EvalError> {
        poll(self.control)?;
        self.host.set_replay_level(level);
        let error = match self.model.eval(&check.pred, st) {
            Ok(Value::Bool(true)) => return Ok(Reached::All),
            Ok(Value::Bool(false)) => return Ok(Reached::Stopped),
            Ok(_) => EvalError::coded(Ec::ExpectedValue, String::new()).at(check.pred.location),
            Err(error) => error,
        };
        Ok(if self.claims(error)? {
            Reached::Claimed
        } else {
            Reached::Stopped
        })
    }

    /// The constraints in order, as the search evaluates them.
    fn first(&mut self, checks: &[Named], st: &St, level: usize) -> Result<Reached, EvalError> {
        for check in checks {
            match self.check(check, st, level)? {
                Reached::All => {}
                stopped => return Ok(stopped),
            }
        }
        Ok(Reached::All)
    }

    /// Whether one of `checks` raises the claimed error.
    fn any(&mut self, checks: &[Named], st: &St, level: usize) -> Result<bool, EvalError> {
        for check in checks {
            if self.check(check, st, level)? == Reached::Claimed {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `Next` from `state`. Each action stops at its first error, whatever
    /// successors it generates before it.
    fn next(&mut self, state: &State) -> Result<bool, EvalError> {
        for action in &self.model.actions {
            let error = self.generate(action, state, |_, _| Ok(false))?;
            if let Generated::Error(error) = error
                && self.claims(error)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The `VIEW` of the states that `Next` generates from `source`, the
    /// state at level `level`, and that the constraints admit.
    fn view(&mut self, source: &State, level: usize) -> Result<bool, EvalError> {
        let model = self.model;
        let Some(view) = &model.view else {
            return Ok(false);
        };
        for action in &model.actions {
            self.host.set_replay_level(level);
            let found = self.generate(action, source, |claim, state| {
                let state = State::from(state);
                let here = St::state(state.clone());
                let step = St::action(source.clone(), state);
                let admitted = claim.first(&model.constraints, &here, level + 1)? == Reached::All
                    && claim.first(&model.action_constraints, &step, level)? == Reached::All;
                claim.host.set_replay_level(level + 1);
                let found = admitted
                    && match model.eval(&view.pred, &here) {
                        Ok(_) => false,
                        Err(error) => claim.claims(error)?,
                    };
                claim.host.set_replay_level(level);
                Ok(found)
            })?;
            match found {
                Generated::Found => return Ok(true),
                Generated::Error(error) if error.class() == ErrorClass::Unsupported => {
                    self.open.get_or_insert_with(|| error.to_string());
                }
                Generated::Error(_) | Generated::End => {}
            }
        }
        Ok(false)
    }

    /// Whether the temporal properties need the part that raises the error.
    fn temporal(&mut self, states: &[State]) -> Result<bool, EvalError> {
        match temporal_error_matters(self.model, states, self.ec, self.endpoint) {
            Ok(matters) => Ok(matters),
            Err(TemporalError::Interrupted(error)) => Err(error),
            Err(TemporalError::Fault(message)) => Err(EvalError::bug(message)),
            Err(error) => {
                self.open.get_or_insert_with(|| error.to_string());
                Ok(false)
            }
        }
    }

    /// Runs `action` from `source` and stops at the first complete successor
    /// that `visit` accepts.
    fn generate(
        &mut self,
        action: &dive_eval::next::Action,
        source: &State,
        mut visit: impl FnMut(&mut Self, &[Option<Value>]) -> Result<bool, EvalError>,
    ) -> Result<Generated, EvalError> {
        poll(self.control)?;
        let model = self.model;
        let mut stopped = None;
        let outcome = model.evaluator.next_states(action, source, 0, &mut |next| {
            let accepted = poll(self.control).and_then(|()| {
                if next.state.iter().any(Option::is_none) {
                    return Ok(false);
                }
                visit(self, next.state)
            });
            match accepted {
                Ok(false) => Flow::Continue,
                decided => {
                    stopped = Some(decided);
                    Flow::Stop
                }
            }
        });
        match (stopped, outcome) {
            (Some(Err(error)), _) => Err(error),
            (Some(Ok(_)), _) => Ok(Generated::Found),
            (None, Err(failure)) => match failure.error.class() {
                ErrorClass::Eval | ErrorClass::Unsupported => Ok(Generated::Error(failure.error)),
                _ => Err(failure.error),
            },
            (None, Ok(_)) => Ok(Generated::End),
        }
    }
}

/// How the run of an action ends.
enum Generated {
    /// At a successor the caller accepts.
    Found,
    /// At an error of the action.
    Error(EvalError),
    /// After its last successor.
    End,
}

pub(crate) fn poll(control: Option<&dyn HostControl>) -> Result<(), EvalError> {
    control.map_or(Ok(()), |control| {
        control.check().map_err(EvalError::interrupted)
    })
}
