//! Confirms an evaluation error that a simulation met in `Init`, an invariant
//! or a safety property.
//!
//! Core reports only that a check has no value. The value evaluator reads the
//! same check in the same state again, which gives the error's class and its
//! source, and the trace then claims that error. The independent validator
//! decides the claim, as it does for `dive check`. An error of `Init` or of an
//! initial predicate has no trace that could claim it: there, as in `dive
//! check`, it is confirmed when the value evaluator raises an error too.

use dive_eval::next::{Flow, StateVals};
use dive_eval::{Ec, ErrorClass, EvalError, St};
use dive_model::{Model, Named};
use dive_sim::Place;
use dive_trace::{Ending, ErrorEndpoint, ErrorPlace};
use dive_value::Value;

use crate::simulate_traces::Claim;

/// How an error is confirmed.
pub(crate) enum Confirmation {
    /// By a trace with this ending, once the validator accepts it.
    Claim(Claim),
    /// By the value evaluator, which raises an error there too.
    Reproduced,
}

/// How the error that the search met at `place` is confirmed; `states` is the
/// trace to the state checked, empty when there is none.
///
/// # Errors
/// Why it cannot be confirmed.
pub(crate) fn confirm(
    model: &Model,
    place: &Place,
    states: &[StateVals],
) -> Result<Confirmation, String> {
    let Place::Check {
        kind,
        name,
        occurrence,
    } = place
    else {
        return initial(model).map(|()| Confirmation::Reproduced);
    };
    let (last, before) = states
        .split_last()
        .ok_or("the state it was met in was not kept")?;
    let invariant = *kind == "invariant";
    let (checks, state) = match before.last() {
        _ if invariant => (&model.invariants, St::state(last.clone())),
        Some(source) => (
            &model.implied_actions,
            St::action(source.clone(), last.clone()),
        ),
        None => (&model.implied_inits, St::state(last.clone())),
    };
    let check = checks
        .iter()
        .filter(|check| check.name == *name)
        .nth(occurrence.map_or(0, |number| number.saturating_sub(1)))
        .ok_or("its check is not in the model")?;
    let error = raised(model, check, &state)?;
    let ec = error.ec().name().to_owned();
    if invariant {
        let name = name.clone();
        return Ok(Confirmation::Claim((
            Ending::InvariantError { name, ec },
            *occurrence,
        )));
    }
    if before.is_empty() {
        return Ok(Confirmation::Reproduced);
    }
    let endpoint = ErrorEndpoint::from_error(&model.ir, &error, ErrorPlace::ActionProperty)
        .ok_or("the error has no place in the specification")?;
    Ok(Confirmation::Claim((
        Ending::EvaluationError { ec, endpoint },
        None,
    )))
}

/// The error of `check` at `state`; a value that is not a Boolean is one.
fn raised(model: &Model, check: &Named, state: &St) -> Result<EvalError, String> {
    match model.eval(&check.pred, state) {
        Ok(Value::Bool(_)) => Err("the value evaluator raises no error there".to_owned()),
        Ok(_) => Ok(EvalError::coded(Ec::ExpectedValue, String::new()).at(check.pred.location)),
        Err(error) if error.class() == ErrorClass::Eval => Ok(error),
        Err(error) => Err(error.to_string()),
    }
}

/// Whether enumerating `Init`, or a constraint on a state it gives, raises an
/// error.
fn initial(model: &Model) -> Result<(), String> {
    let mut met = None;
    let outcome = model
        .evaluator
        .init_states(&model.init_actions, &mut |candidate| {
            if !candidate.complete() {
                return Flow::Continue;
            }
            let state = St::state(candidate.state.iter().cloned().collect());
            for check in &model.constraints {
                match model.eval(&check.pred, &state) {
                    Ok(Value::Bool(true)) => {}
                    Ok(Value::Bool(false)) => break,
                    _ => {
                        met = Some(raised(model, check, &state).map(|_| ()));
                        return Flow::Stop;
                    }
                }
            }
            Flow::Continue
        });
    match (met, outcome) {
        (Some(met), _) => met,
        (None, Err(failure)) if failure.error.class() == ErrorClass::Eval => Ok(()),
        (None, Err(failure)) => Err(failure.error.to_string()),
        (None, Ok(_)) => Err("the value evaluator raises no error there".to_owned()),
    }
}

/// `message` with the check and the state in which it arose.
pub(crate) fn located(place: &Place, states: usize, message: &str) -> String {
    match place {
        Place::Init => message.to_owned(),
        Place::Check { kind, name, .. } if states > 0 => {
            format!("{kind} {name} has no value in state {states}: {message}")
        }
        Place::Check { kind, name, .. } => format!("{kind} {name} has no value: {message}"),
    }
}
