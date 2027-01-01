//! The error of a temporal property on a behavior that violates another one.

use std::sync::Arc;

use dive_eval::{ErrorClass, EvalError, St};
use dive_liveness::formula::AtomKind;
use dive_liveness::plan::PredicateAtom;
use dive_model::Model;
use dive_runtime::budget::{EvaluationControl, HoldPoint};
use dive_runtime::{ErrorSite, TraceState};
use dive_trace::temporal::TemporalError;
use dive_trace::{ErrorEndpoint, ErrorPlace, PartValues};

use super::label_error::{LabelError, MAX_WORK};
use super::work::Work;
use crate::behavior::Step;
use crate::temporal::Report;

/// The first error of a part that a property needs on the behavior that
/// `report` has confirmed as a violation, with the behavior up to there and a
/// note on the violated properties. `None` when no property without an answer
/// has an error of the specification, when none needs the part that fails, or
/// at a limit: the violation is found already, and stands.
///
/// # Errors
/// The description of an inconsistency in dive.
pub(super) fn find(
    model: &Model,
    report: &Report,
    atoms: &[PredicateAtom],
    control: &Arc<EvaluationControl>,
) -> Result<Option<LabelError>, String> {
    if !report.unevaluated().iter().any(|open| open.cause.is_some()) {
        return Ok(None);
    }
    let Some((word, steps)) = report.native_word() else {
        return Ok(None);
    };
    control.release_held_time(HoldPoint::ErrorBesideViolation);
    let mut states = word.states.clone();
    let mut ids: Vec<usize> = (0..states.len()).collect();
    // The step that closes the loop.
    let closing = word.view_closing.as_ref();
    ids.push(closing.map_or(word.back_to, |_| states.len()));
    states.extend(closing.or_else(|| word.states.get(word.back_to)).cloned());
    let mut search = Search {
        model,
        atoms,
        states: &states,
        ids: &ids,
        parts: PartValues::default(),
        work: Work::new(control, MAX_WORK),
    };
    let found = {
        let _scope = model
            .evaluator
            .host_control(Some(search.work.clone()))
            .map_err(|error| format!("could not control the error search: {error}"))?;
        model.evaluator.restart_work_count();
        search.first(steps)?
    };
    let Some((error, last, site)) = found else {
        return Ok(None);
    };
    let path = states.iter().take(last + 1).enumerate();
    let path: Option<Vec<_>> = path.map(|(i, s)| shown(model, steps, i, s)).collect();
    let path = path.ok_or("a state of a confirmed behavior is incomplete")?;
    Ok(Some(
        LabelError::new(&error, site, path).with_note(violated(&word.properties)),
    ))
}

/// The note on an error that another behavior than that of `report` shows,
/// when a property has an error of the specification on that one.
pub(super) fn graph_note(report: &Report) -> Option<String> {
    let mut open = report.unevaluated().iter();
    open.find(|open| open.cause.is_some())?;
    Some(violated(&report.native_word()?.0.properties))
}

/// What the report of the error says about the violation.
fn violated(names: &[String]) -> String {
    let (subject, them) = match names {
        [name] => (format!("The temporal property {name} is"), "it"),
        names => (
            format!("The temporal properties {} are", names.join(", ")),
            "them",
        ),
    };
    format!(
        "{subject} violated too. To see the behavior, check {them} without the property that cannot be evaluated."
    )
}

/// State `i` of the behavior with what led to it.
fn shown(model: &Model, steps: &[Step], i: usize, state: &dive_trace::State) -> Option<TraceState> {
    let (label, action) = match i.checked_sub(1) {
        None => ("<Initial predicate>".to_owned(), None),
        Some(step) => {
            let label = steps.get(step).map_or("Stuttering", Step::label);
            let mut actions = model.actions.iter();
            let action = actions.find(|action| action.label() == label);
            let name = action.and_then(|action| crate::core_engine::action_name(model, action));
            (label.to_owned(), name)
        }
    };
    Some(TraceState {
        label,
        action,
        values: state.iter().cloned().collect::<Option<_>>()?,
        text: None,
        partial: None,
        draws: Vec::new(),
    })
}

struct Search<'a> {
    model: &'a Model,
    atoms: &'a [PredicateAtom],
    /// The behavior, with the state its loop returns to.
    states: &'a [dive_trace::State],
    /// Equal numbers are equal states.
    ids: &'a [usize],
    parts: PartValues,
    work: Arc<Work>,
}

/// An error, the last state of the behavior that shows it, and its site.
type Place = (EvalError, usize, ErrorSite);

impl Search<'_> {
    fn first(&mut self, steps: &[Step]) -> Result<Option<Place>, String> {
        for (i, step) in steps.iter().enumerate() {
            let [before, after] = &self.states[i..i + 2] else {
                return Err("a step without its states".into());
            };
            let state = (AtomKind::State, St::state(before.clone()), i);
            let next = St::action(before.clone(), after.clone());
            let taken = (AtomKind::Action, next, i + 1);
            // No action of Next takes a stuttering step.
            let taken = (!matches!(step, Step::Stuttering)).then_some(taken);
            for (kind, here, last) in std::iter::once(state).chain(taken) {
                if let Some(found) = self.at(kind, &here, last)? {
                    return Ok(Some(found));
                }
                if self.work.passed() {
                    return Ok(None);
                }
            }
        }
        Ok(None)
    }

    /// The first error of a part of `kind` at the end of the behavior up to
    /// `last` that a property needs there.
    fn at(&mut self, kind: AtomKind, here: &St, last: usize) -> Result<Option<Place>, String> {
        let (site, place) = match kind {
            AtomKind::State => (ErrorSite::TemporalState, ErrorPlace::TemporalState),
            AtomKind::Action => (ErrorSite::TemporalStep, ErrorPlace::TemporalStep),
        };
        let mut tried = Vec::new();
        for atom in self.atoms.iter().filter(|atom| atom.kind == kind) {
            self.work.add(1);
            let Err(error) = atom.evaluate(self.model, here) else {
                continue;
            };
            match error.class() {
                ErrorClass::Bug => return Err(error.to_string()),
                ErrorClass::Interrupted => return Ok(None),
                _ if !error.is_of_specification() => continue,
                _ => {}
            }
            let Some(endpoint) = ErrorEndpoint::from_error(&self.model.ir, &error, place) else {
                continue;
            };
            let same = (endpoint, error.ec());
            if tried.contains(&same) {
                continue;
            }
            self.work.add((last + 1).saturating_mul(self.atoms.len()));
            match dive_trace::temporal_error_matters_among(
                self.model,
                &self.states[..=last],
                &self.ids[..=last],
                error.ec().name(),
                &same.0,
                &mut self.parts,
            ) {
                Ok(true) => return Ok(Some((error, last, site))),
                Err(TemporalError::Interrupted(_)) => return Ok(None),
                Err(TemporalError::Fault(message)) => return Err(message),
                Ok(false) | Err(_) => tried.push(same),
            }
        }
        Ok(None)
    }
}
