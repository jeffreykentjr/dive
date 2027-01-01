//! The note on a temporal property that has no value on an initial state,
//! beside a report of something else.

use std::sync::Arc;

use dive_eval::next::StateVals;
use dive_eval::{ErrorClass, EvalError};
use dive_liveness::formula::AtomKind;
use dive_liveness::plan::{AtomTest, PredicateAtom};
use dive_model::Model;
use dive_runtime::budget::EvaluationControl;
use dive_runtime::{CheckResult, ErrorSite, InitialPropertyError, Verdict};
use dive_trace::temporal::{TemporalError, TemporalRole};
use dive_trace::{ErrorEndpoint, ErrorPlace};

use super::roots_failure;
use crate::core_native_graph::{NativeGraph, source_error};
use crate::core_native_values::NativeValues;

/// What the report is about, so that the note does not repeat it.
#[derive(Default)]
pub(super) struct Reported<'a> {
    /// The property it finds false.
    pub(super) property: Option<&'a str>,
    /// Its error on an initial state.
    pub(super) error: Option<&'a EvalError>,
}

/// Adds the note to a result that reports a deadlock, a violation or an error
/// other than a temporal property's.
pub(super) fn add(
    model: &Model,
    result: &mut CheckResult,
    control: &Arc<EvaluationControl>,
    capture: (&NativeGraph, &mut NativeValues<'_>),
    atoms: &[&PredicateAtom],
) {
    let mut reported = Reported::default();
    match &result.verdict {
        Verdict::InvariantViolated { property, .. }
        | Verdict::PropertyViolatedInitially { property }
        | Verdict::ActionPropertyViolated { property } => reported.property = Some(property),
        Verdict::EvaluationError {
            site: ErrorSite::InitialTemporal | ErrorSite::TemporalState | ErrorSite::TemporalStep,
            ..
        }
        | Verdict::Success => return,
        // `WF_v(Next)` has no value where Next has none.
        Verdict::EvaluationError { cause, .. }
            if result
                .counterexample
                .as_ref()
                .is_some_and(|word| word.states.len() == 1) =>
        {
            reported.error = Some(cause);
        }
        verdict if !verdict.is_verdict() => return,
        _ => {}
    }
    // The capture may end before the state that violates an invariant.
    let first = result
        .counterexample
        .as_ref()
        .and_then(|word| word.states.first())
        .map(|state| state.values.iter().cloned().map(Some).collect());
    match find(model, &reported, first, control, capture, atoms) {
        Ok(Some(error)) => {
            result.notes.push(error.note.clone());
            result.initial_property_error = Some(error);
        }
        Ok(None) => {}
        Err(verdict) => {
            result.verdict = verdict;
            result.counterexample = None;
        }
    }
}

/// The note, when a temporal property needs a part that fails on an initial
/// state that the search reached, or on `first`, and the report is not about
/// that. The note names the property or the fairness condition, the part, its error
/// and the state.
pub(super) fn find(
    model: &Model,
    reported: &Reported<'_>,
    first: Option<StateVals>,
    control: &Arc<EvaluationControl>,
    (graph, values): (&NativeGraph, &mut NativeValues<'_>),
    atoms: &[&PredicateAtom],
) -> Result<Option<InitialPropertyError>, Verdict> {
    let names = model.implied_temporal_action_names();
    let name = |i: usize| names.get(i).unwrap_or(&model.implied_temporals[i].name);
    let asks = |i: usize| {
        reported.property.is_none_or(|reported| {
            name(i) != reported && model.implied_temporals[i].name != reported
        })
    };
    if !(0..model.implied_temporals.len()).any(asks) {
        return Ok(None);
    }
    let _scope = control
        .enter(&model.evaluator)
        .map_err(|error| Verdict::InternalError {
            message: format!("could not control the initial temporal states: {error}"),
        })?;
    let place =
        |error: &EvalError| ErrorEndpoint::from_error(&model.ir, error, ErrorPlace::TemporalState);
    let known = reported
        .error
        .and_then(|error| Some((error.ec(), place(error)?)));
    let look = |state: &StateVals| -> Result<Option<InitialPropertyError>, Verdict> {
        let failed = |error: &EvalError| roots_failure(control, error);
        model
            .evaluator
            .poll_host_control()
            .map_err(|error| failed(&error))?;
        let here = dive_eval::St::state(state.clone());
        for atom in atoms {
            if atom.kind != AtomKind::State || matches!(atom.test, AtomTest::Nonstuttering { .. }) {
                continue;
            }
            let error = match atom.evaluate(model, &here) {
                Err(error) if error.is_of_specification() => error,
                Err(error)
                    if !matches!(error.class(), ErrorClass::Eval | ErrorClass::Unsupported) =>
                {
                    return Err(failed(&error));
                }
                _ => continue,
            };
            let Some(endpoint) = place(&error) else {
                continue;
            };
            if known
                .as_ref()
                .is_some_and(|(ec, at)| *ec == error.ec() && *at == endpoint)
            {
                continue;
            }
            let role = match dive_trace::temporal_error_role(
                model,
                std::slice::from_ref(state),
                error.ec().name(),
                &endpoint,
                &asks,
            ) {
                Ok(Some(role)) => role,
                Err(TemporalError::Interrupted(error)) => return Err(failed(&error)),
                Err(TemporalError::Fault(message)) => {
                    return Err(Verdict::InternalError { message });
                }
                Ok(None) | Err(_) => continue,
            };
            return Ok(Some(described(model, atom, state, &error, role)));
        }
        Ok(None)
    };
    let input = graph.input();
    for &root in input.roots {
        let Some(&row) = input.representatives.get(root) else {
            continue;
        };
        let state = values
            .read_retained_prefix(graph, row as usize, control)
            .map_err(source_error)?;
        if let Some(note) = look(&state)? {
            return Ok(Some(note));
        }
    }
    first.map_or(Ok(None), |state| look(&state))
}

/// The error of `atom` on `state`, which `role` needs, and its note.
fn described(
    model: &Model,
    atom: &PredicateAtom,
    state: &StateVals,
    error: &EvalError,
    role: TemporalRole,
) -> InitialPropertyError {
    let (property, fairness, subject) = match role {
        TemporalRole::Property(i) => {
            let names = model.implied_temporal_action_names();
            let name = names.get(i).unwrap_or(&model.implied_temporals[i].name);
            let subject = format!("The temporal property {name}");
            (Some(name.clone()), None, subject)
        }
        TemporalRole::Fairness(i) => {
            let place = model.location(&model.temporals[i].pred);
            let subject = format!("The fairness condition at {place}");
            (None, Some(place), subject)
        }
    };
    let location =
        dive_runtime::position(error, &model.ir).unwrap_or_else(|| model.location(&atom.pred));
    let note = format!(
        "{subject} cannot be evaluated on an initial state, at {location}: {}\nThe state is\n{}",
        error.message(),
        crate::core_ending::state_text(model, state).trim_end()
    );
    InitialPropertyError {
        property,
        fairness,
        code: error.ec().code(),
        location,
        note,
    }
}
