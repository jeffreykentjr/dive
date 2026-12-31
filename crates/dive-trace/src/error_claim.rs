//! The plain claim of an evaluation error: the path to the last state is
//! valid, and evaluating one named place there raises the reported error.
//!
//! The claim says nothing about the order of the search, so it needs no
//! history and has no limit on states, variables or values. Ordinary
//! validation decides the path; this module decides the error on a fresh
//! runtime. An error of another kind or at another place refutes the claim.

use dive_eval::next::Flow;
use dive_eval::{ErrorClass, EvalError, HostControl};
use dive_model::Model;

use crate::{Check, ErrorEndpoint, ErrorPlace, Failure, State, Validation};

/// Evaluates `endpoint`'s place in `state`, state `index` of a valid path.
///
/// # Errors
/// An interruption, a resource failure or a bug, never an evaluation error of
/// the specification.
pub(crate) fn confirm(
    model: &Model,
    state: &State,
    index: usize,
    ec: &str,
    endpoint: &ErrorEndpoint,
    host: &crate::validate::TraceHost,
    control: Option<&dyn HostControl>,
) -> Result<Validation, EvalError> {
    match endpoint.place() {
        ErrorPlace::Next => next(model, state, index, ec, endpoint, host, control),
    }
}

/// `Next` from the last state. Each action stops at its first error, whatever
/// successors it generates before it; the claim holds when one of them stops
/// at the claimed error.
fn next(
    model: &Model,
    state: &State,
    index: usize,
    ec: &str,
    endpoint: &ErrorEndpoint,
    host: &crate::validate::TraceHost,
    control: Option<&dyn HostControl>,
) -> Result<Validation, EvalError> {
    if let Some(refusal) = crate::next_error::effects_preflight(model, false, control, Some(host))?
    {
        return Ok(refusal);
    }
    let mut open = None;
    for action in &model.actions {
        poll(control)?;
        let mut stopped = None;
        let outcome = model.evaluator.next_states(action, state, 0, &mut |_| {
            if let Err(error) = poll(control) {
                stopped = Some(error);
                return Flow::Stop;
            }
            Flow::Continue
        });
        if let Some(error) = stopped {
            return Err(error);
        }
        let Err(failure) = outcome else { continue };
        let error = failure.error;
        match error.class() {
            ErrorClass::Eval if error.ec().name() == ec && endpoint.matches(&model.ir, &error) => {
                poll(control)?;
                return Ok(Validation::Valid);
            }
            ErrorClass::Eval => {}
            ErrorClass::Unsupported => {
                open.get_or_insert_with(|| error.to_string());
            }
            _ => return Err(error),
        }
    }
    poll(control)?;
    Ok(open.map_or_else(
        || {
            Validation::Invalid(Failure {
                state: index,
                check: Check::Ending,
                detail: "evaluating Next in the last state does not raise the claimed error".into(),
            })
        },
        Validation::Unsupported,
    ))
}

pub(crate) fn poll(control: Option<&dyn HostControl>) -> Result<(), EvalError> {
    control.map_or(Ok(()), |control| {
        control.check().map_err(EvalError::interrupted)
    })
}
