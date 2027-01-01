//! The note on a temporal property that has no value on an initial state,
//! beside a report of something else.

use std::sync::Arc;

use dive_eval::next::StateVals;
use dive_eval::{Ec, ErrorClass, EvalError, HostControl};
use dive_liveness::formula::AtomKind;
use dive_liveness::plan::{AtomTest, PredicateAtom};
use dive_model::Model;
use dive_runtime::budget::{EvaluationControl, HoldPoint};
use dive_runtime::{CheckResult, ErrorSite, InitialPropertyError, Verdict};
use dive_trace::temporal::{TemporalError, TemporalRole, refutes_prefix_despite_errors};
use dive_trace::{ErrorEndpoint, ErrorPlace};

use super::work::Work;
use crate::core_native_graph::{NativeGraph, source_error};
use crate::core_native_values::NativeValues;

/// The most work of one search for a note: the predicates on the initial states
/// and the loop steps of evaluating them. The result is already found, so this
/// is a fraction of a second.
const MAX_WORK: u64 = 100_000;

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
        Err(message) => {
            result.verdict = Verdict::InternalError { message };
            result.counterexample = None;
        }
    }
}

/// The note, when a temporal property needs a part that fails on an initial
/// state that the search reached, or on `first`, and the report is not about
/// that. A property that is false there whatever the part is gets no note.
/// The note names the property or the fairness condition, the part, its error
/// and the state.
///
/// The result is found already, so the search for a note never ends the run:
/// past [`MAX_WORK`], or at a limit of the run, there is no note. When only
/// the value of the whole property is open then, the note stands.
///
/// # Errors
/// The description of an inconsistency in dive.
pub(super) fn find(
    model: &Model,
    reported: &Reported<'_>,
    first: Option<StateVals>,
    control: &Arc<EvaluationControl>,
    (graph, values): (&NativeGraph, &mut NativeValues<'_>),
    atoms: &[&PredicateAtom],
) -> Result<Option<InitialPropertyError>, String> {
    let mut search = Search {
        model,
        property: reported.property,
        known: None,
        atoms,
        work: Work::new(control, MAX_WORK),
    };
    if !(0..model.implied_temporals.len()).any(|i| search.asks(i)) {
        return Ok(None);
    }
    search.known = reported
        .error
        .and_then(|error| Some((error.ec(), search.place(error)?)));
    control.release_held_time(HoldPoint::InitialNote);
    let _scope = model
        .evaluator
        .host_control(Some(search.work.clone()))
        .map_err(|error| format!("could not control the initial temporal states: {error}"))?;
    model.evaluator.restart_work_count();
    match search.states((graph, values), first, control) {
        Ok(note) => Ok(note),
        Err(End::Limit) => Ok(None),
        Err(End::Bug(message)) => Err(format!("the initial temporal states failed: {message}")),
    }
}

struct Search<'a> {
    model: &'a Model,
    /// The property the report finds false.
    property: Option<&'a str>,
    /// The error the report is about.
    known: Option<(Ec, ErrorEndpoint)>,
    atoms: &'a [&'a PredicateAtom],
    work: Arc<Work>,
}

impl Search<'_> {
    /// Whether the report is not about the property with the temporal part `i`.
    fn asks(&self, i: usize) -> bool {
        self.property.is_none_or(|reported| {
            let own = &self.model.implied_temporals[i].name;
            let names = self.model.implied_temporal_action_names();
            names.get(i).unwrap_or(own) != reported && own != reported
        })
    }

    fn place(&self, error: &EvalError) -> Option<ErrorEndpoint> {
        ErrorEndpoint::from_error(&self.model.ir, error, ErrorPlace::TemporalState)
    }

    /// The first note on an initial state of the graph, or on `first`.
    fn states(
        &self,
        (graph, values): (&NativeGraph, &mut NativeValues<'_>),
        first: Option<StateVals>,
        control: &EvaluationControl,
    ) -> Result<Option<InitialPropertyError>, End> {
        let input = graph.input();
        for &root in input.roots {
            let Some(&row) = input.representatives.get(root) else {
                continue;
            };
            let state = values
                .read_retained_prefix(graph, row as usize, control)
                .map_err(|error| match source_error(error) {
                    Verdict::InternalError { message } => End::Bug(message),
                    _ => End::Limit,
                })?;
            if let Some(note) = self.state(&state)? {
                return Ok(Some(note));
            }
        }
        first.map_or(Ok(None), |state| self.state(&state))
    }

    fn state(&self, state: &StateVals) -> Result<Option<InitialPropertyError>, End> {
        let here = dive_eval::St::state(state.clone());
        for atom in self.atoms {
            if atom.kind != AtomKind::State || matches!(atom.test, AtomTest::Nonstuttering { .. }) {
                continue;
            }
            self.work.add(1);
            if self.work.passed() || self.work.check().is_err() {
                return Err(End::Limit);
            }
            let Err(error) = atom.evaluate(self.model, &here) else {
                continue;
            };
            match error.class() {
                ErrorClass::Eval if error.is_of_specification() => {}
                ErrorClass::Eval | ErrorClass::Unsupported | ErrorClass::ResourceLimit => continue,
                ErrorClass::Interrupted => return Err(End::Limit),
                ErrorClass::Bug => return Err(End::Bug(error.to_string())),
            }
            let Some(endpoint) = self.place(&error) else {
                continue;
            };
            if self.known == Some((error.ec(), endpoint.clone())) {
                continue;
            }
            if let Some(role) = self.role(state, &error, &endpoint)? {
                return Ok(Some(described(self.model, atom, state, &error, role)));
            }
        }
        Ok(None)
    }

    /// The property or the fairness condition that needs the part with `error`
    /// on `state`. Where the work ends before it is known whether the property
    /// is false anyway, it is taken to need the part.
    fn role(
        &self,
        state: &StateVals,
        error: &EvalError,
        endpoint: &ErrorEndpoint,
    ) -> Result<Option<TemporalRole>, End> {
        let states = std::slice::from_ref(state);
        // The parts of properties that another conjunct makes false here.
        let mut refuted = Vec::new();
        loop {
            let role = match dive_trace::temporal_error_role(
                self.model,
                states,
                error.ec().name(),
                endpoint,
                &|i| self.asks(i) && !refuted.contains(&i),
            ) {
                Ok(role) => role,
                Err(TemporalError::Interrupted(_)) => return Err(End::Limit),
                Err(TemporalError::Fault(message)) => return Err(End::Bug(message)),
                Err(_) => None,
            };
            let Some(TemporalRole::Property(i)) = role else {
                return Ok(role);
            };
            match false_anyway(self.model, i, states) {
                Ok(true) => refuted.push(i),
                Err(TemporalError::Fault(message)) => return Err(End::Bug(message)),
                Ok(false) | Err(_) => return Ok(role),
            }
        }
    }
}

/// Why the search for a note ended early.
enum End {
    /// Its work passed the bound, or the run is at a limit or canceled.
    Limit,
    /// An inconsistency in dive.
    Bug(String),
}

/// Whether the configured property with the temporal part `i` is false after
/// `states`, whatever its parts without a value are.
fn false_anyway(model: &Model, i: usize, states: &[StateVals]) -> Result<bool, TemporalError> {
    let name = model.implied_temporal_action_names().get(i);
    let mut all = model.configured_properties.iter();
    all.find(|property| Some(&property.name) == name)
        .map_or(Ok(false), |property| {
            refutes_prefix_despite_errors(model, &property.pred, states)
        })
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
