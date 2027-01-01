//! An error of a part of a temporal property, found while the behavior graph
//! is labeled: the path to the state or step where the part fails.

use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::Arc;

use dive_eval::next::StateVals;
use dive_eval::{Ec, ErrorClass, EvalError, HostControlScope, St};
use dive_liveness::analyze::periodic::PeriodicFailure;
use dive_liveness::analyze::{DetailedFailure, LabelPosition};
use dive_liveness::formula::AtomKind;
use dive_liveness::plan::PredicateAtom;
use dive_model::Model;
use dive_runtime::budget::{EvaluationControl, HoldPoint};
use dive_runtime::capture::CsrTargetStorage;
use dive_runtime::{CheckResult, Counterexample, ErrorSite, Stats, TraceState, Verdict};
use dive_trace::temporal::TemporalError;
use dive_trace::{ErrorEndpoint, ErrorPlace, PartValues};

use super::work::Work;
use crate::core_native_graph::{NativeGraph, poll, source_error};
use crate::core_native_values::NativeValues;

/// The error and the behavior that ends with it.
pub(super) struct LabelError {
    verdict: Verdict,
    states: Vec<TraceState>,
    notes: Vec<String>,
}

impl LabelError {
    /// The error of `site` at the end of the behavior `states`.
    pub(super) fn new(error: &EvalError, site: ErrorSite, states: Vec<TraceState>) -> Self {
        Self {
            verdict: dive_runtime::class::temporal_error(error, site),
            states,
            notes: Vec::new(),
        }
    }

    /// This error with a note for the reader.
    pub(super) fn with_note(mut self, note: String) -> Self {
        self.notes.push(note);
        self
    }

    /// `safety`, whose search ended without an error, with this error and the
    /// counts of the states the analysis had.
    pub(super) fn into_result(self, safety: CheckResult, explored: Option<Stats>) -> CheckResult {
        let mut result = safety;
        if let Some(stats) = explored {
            result.stats = Some(stats);
        }
        result.verdict = self.verdict;
        result.counterexample = Some(Counterexample {
            states: self.states,
            ending_draws: Vec::new(),
            violates: None,
        });
        result.tlc_prints_stats = true;
        result.notes.extend(self.notes);
        result
    }
}

/// The counts of the states that the failed analysis had.
pub(super) fn explored(failure: &PeriodicFailure) -> Option<Stats> {
    failure
        .failure
        .failure()
        .exploration
        .as_deref()
        .or(failure.prefix.as_deref())
        .map(|explored| explored.stats)
}

/// What the failed labels of a behavior graph say about its properties.
pub(super) enum Found {
    /// The error of a part that a property needs, with the path to it.
    Error(LabelError),
    /// No property needs a part that fails, as far as the graph goes, or the
    /// failure is not one this search is about: the error is not one of the
    /// specification or has no source position, or the graph's paths are not
    /// behaviors, because a `VIEW` or `SYMMETRY` reduces it.
    Nothing,
    /// The search passed [`MAX_WORK`]. The text names the first part that
    /// fails.
    Limit(String),
}

/// The most work of one search: the predicates of temporal properties on the
/// states and steps of the graph and along the paths to them, and the loop
/// steps of evaluating them.
pub(super) const MAX_WORK: u64 = 1_000_000;

/// The first error of a failed label that a temporal property needs. The
/// analysis stops at one failed label; when no property needs that one, the
/// states and steps of the graph are tried in order of their distance from the
/// initial states. In `(n = 1) ~> ([f |-> n].g = 1)` the right side fails
/// everywhere and matters only after a state with `n = 1`.
pub(super) fn find(
    model: &Model,
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    failure: &DetailedFailure,
    atoms: &[PredicateAtom],
    control: &Arc<EvaluationControl>,
) -> Result<Found, Verdict> {
    let Some((error, position)) = failed_label(failure) else {
        return Ok(Found::Nothing);
    };
    if !error.is_of_specification() || reduced(model) {
        return Ok(Found::Nothing);
    }
    let input = graph.input();
    let tree = Tree::new(&input, control)?;
    let mut search = Search {
        model,
        graph,
        values,
        control,
        atoms,
        tree: &tree,
        tried: Vec::new(),
        parts: PartValues::default(),
        // The error the analysis met takes one path, however long.
        work: Work::new(control, u64::MAX),
    };
    let edge = position.target.and_then(|end| {
        edges(&input, position.vertex).find(|&edge| target(&input, edge) == Some(end))
    });
    if let Some(found) = search.needed(error, position, edge)? {
        return Ok(Found::Error(found));
    }
    control.release_held_time(HoldPoint::LabelSearch);
    search.work = Work::new(control, MAX_WORK);
    model.evaluator.restart_work_count();
    match search.later()? {
        Some(found) => Ok(Found::Error(found)),
        None if search.work.passed() => Ok(Found::Limit(format!(
            "a part of a temporal property that has no value where no property needs it, at {}: {error}; the search for a state where one does passed {MAX_WORK} steps of evaluation (core)",
            error.origin().map_or_else(
                || "an unknown position".to_owned(),
                |origin| model.evaluator.location(origin)
            ),
        ))),
        None => Ok(Found::Nothing),
    }
}

/// The first error that a property needs on the graph, in order of distance
/// from the initial states, where the behavior that violates another property
/// shows none. `None` at [`MAX_WORK`] too: the violation is found already.
pub(super) fn beside(
    model: &Model,
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    atoms: &[PredicateAtom],
    control: &Arc<EvaluationControl>,
) -> Result<Option<LabelError>, Verdict> {
    if reduced(model) {
        return Ok(None);
    }
    let input = graph.input();
    let tree = Tree::new(&input, control)?;
    let mut search = Search {
        model,
        graph,
        values,
        control,
        atoms,
        tree: &tree,
        tried: Vec::new(),
        parts: PartValues::default(),
        work: Work::new(control, MAX_WORK),
    };
    model.evaluator.restart_work_count();
    search.later()
}

/// Whether the paths of the graph may not be behaviors.
fn reduced(model: &Model) -> bool {
    model.view.is_some() || (model.symmetry.is_some() && !model.symmetry_liveness().unreduced())
}

/// The error of the label the analysis stopped at, when it is one of dive's
/// own evaluation.
pub(super) fn own(failure: &DetailedFailure) -> Option<&EvalError> {
    failed_label(failure)
        .map(|(error, _)| error)
        .filter(|error| error.class() == ErrorClass::Eval && !error.is_of_specification())
}

struct Search<'a, 'v> {
    model: &'a Model,
    graph: &'a NativeGraph,
    values: &'a mut NativeValues<'v>,
    control: &'a Arc<EvaluationControl>,
    atoms: &'a [PredicateAtom],
    tree: &'a Tree<'a>,
    /// The errors that no property needs at the first failed label, and at the
    /// state or step the search is at.
    tried: Vec<(LabelPosition, ErrorEndpoint, Ec)>,
    /// What the parts of the properties give in the states and on the steps of
    /// the paths, so that each is evaluated once.
    parts: PartValues,
    work: Arc<Work>,
}

impl Search<'_, '_> {
    /// The first error that a property needs, over the graph's states and
    /// steps, each visited once. It stops when the work passes [`MAX_WORK`] or
    /// the run's budget ends.
    fn later(&mut self) -> Result<Option<LabelError>, Verdict> {
        let tree = self.tree;
        for &vertex in &tree.order {
            poll(self.control)?;
            let before = self.state(vertex)?;
            let here = St::state(before.clone());
            if let Some(found) = self.place(AtomKind::State, &here, vertex, None)? {
                return Ok(Some(found));
            }
            if self.atoms.iter().any(|atom| atom.kind == AtomKind::Action) {
                let mut seen = BTreeSet::new();
                for edge in edges(tree.input, vertex) {
                    // The step that repeats the last state is not one of Next.
                    let step = tree
                        .input
                        .actions
                        .get(edge)
                        .is_some_and(|id| (id as usize) < self.model.actions.len());
                    let Some(next) = target(tree.input, edge) else {
                        continue;
                    };
                    if !step || !seen.insert(next) {
                        continue;
                    }
                    poll(self.control)?;
                    let after = self.state(next)?;
                    let here = St::action(before.clone(), after);
                    if let Some(found) =
                        self.place(AtomKind::Action, &here, vertex, Some((next, edge)))?
                    {
                        return Ok(Some(found));
                    }
                }
            }
            if self.work.passed() {
                return Ok(None);
            }
        }
        Ok(None)
    }

    /// The first error of a predicate at one state, or on `step` from it to a
    /// target by an edge, that a property needs there.
    fn place(
        &mut self,
        kind: AtomKind,
        here: &St,
        vertex: usize,
        step: Option<(usize, usize)>,
    ) -> Result<Option<LabelError>, Verdict> {
        let position = LabelPosition {
            vertex,
            target: step.map(|(target, _)| target),
        };
        self.tried.truncate(1);
        for atom in self.atoms.iter().filter(|atom| atom.kind == kind) {
            self.work.add(1);
            if self.work.passed() {
                return Ok(None);
            }
            let value = {
                let _scope = self.enter()?;
                atom.evaluate(self.model, here)
            };
            let error = match value {
                Err(error) if error.is_of_specification() => error,
                Err(error)
                    if !matches!(
                        error.class(),
                        ErrorClass::Eval | ErrorClass::Unsupported | ErrorClass::ResourceLimit
                    ) =>
                {
                    return self.stopped(&error);
                }
                _ => continue,
            };
            if let Some(found) = self.needed(&error, position, step.map(|(_, edge)| edge))? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// Counts and bounds what the evaluator does until the scope ends.
    fn enter(&self) -> Result<HostControlScope, Verdict> {
        self.model
            .evaluator
            .host_control(Some(self.work.clone()))
            .map_err(|error| inconsistent(&error.to_string()))
    }

    /// What `error`, not one of the specification, says about the search: no
    /// error found when the work passed its bound, or how the run ends.
    fn stopped(&self, error: &EvalError) -> Result<Option<LabelError>, Verdict> {
        match self.control.verdict(error) {
            Some(verdict) => Err(verdict),
            None if error.class() == ErrorClass::Interrupted && self.work.passed() => Ok(None),
            None => Err(inconsistent(&error.to_string())),
        }
    }

    /// `error` at `position` with a shortest path to it, when a property needs
    /// the part that raises it there. `edge` is the step to the target.
    fn needed(
        &mut self,
        error: &EvalError,
        position: LabelPosition,
        edge: Option<usize>,
    ) -> Result<Option<LabelError>, Verdict> {
        let (model, control) = (self.model, self.control);
        let (site, place) = if position.target.is_some() {
            (ErrorSite::TemporalStep, ErrorPlace::TemporalStep)
        } else {
            (ErrorSite::TemporalState, ErrorPlace::TemporalState)
        };
        let Some(endpoint) = ErrorEndpoint::from_error(&model.ir, error, place) else {
            return Ok(None);
        };
        let tried = (position, endpoint, error.ec());
        if self.tried.contains(&tried) {
            return Ok(None);
        }
        let Some(path) = self.tree.path(position, edge) else {
            return Err(inconsistent("a failed label has no path"));
        };
        self.work.add(path.len().saturating_mul(self.atoms.len()));
        let ids: Vec<usize> = path.iter().map(|&(vertex, _)| vertex).collect();
        let mut states = Vec::with_capacity(path.len());
        for &(vertex, _) in &path {
            poll(control)?;
            states.push(self.state(vertex)?);
        }
        let matters = {
            let _scope = self.enter()?;
            dive_trace::temporal_error_matters_among(
                model,
                &states,
                &ids,
                error.ec().name(),
                &tried.1,
                &mut self.parts,
            )
        };
        match matters {
            Ok(true) => {}
            Err(TemporalError::Interrupted(error)) => return self.stopped(&error),
            Err(TemporalError::Fault(message)) => return Err(Verdict::InternalError { message }),
            Ok(false) | Err(_) => {
                self.tried.push(tried);
                return Ok(None);
            }
        }
        let states = path
            .iter()
            .zip(&states)
            .map(|(&(_, edge), state)| trace_state(model, self.tree.input, edge, state))
            .collect::<Result<_, _>>()?;
        Ok(Some(LabelError::new(error, site, states)))
    }

    fn state(&mut self, vertex: usize) -> Result<StateVals, Verdict> {
        let row = self
            .tree
            .input
            .representatives
            .get(vertex)
            .ok_or_else(|| inconsistent("a failed label has no state"))?;
        self.values
            .read_retained(self.graph, *row as usize, self.control)
            .map_err(source_error)
    }
}

fn inconsistent(message: &str) -> Verdict {
    Verdict::InternalError {
        message: format!("temporal label error: {message}"),
    }
}

pub(super) fn failed_label(failure: &DetailedFailure) -> Option<(&EvalError, LabelPosition)> {
    failure
        .state_evaluation()
        .and_then(|state| Some((state.core_cause()?, state.position()?)))
        .or_else(|| {
            failure
                .action_evaluation()
                .and_then(|action| Some((action.core_cause()?, action.position()?)))
        })
}

/// The vertices of a path from an initial state, each with the edge into it.
type Path = Vec<(usize, Option<usize>)>;

const UNSEEN: usize = usize::MAX;
const ROOT: usize = usize::MAX - 1;

/// A shortest path to every vertex.
struct Tree<'a> {
    input: &'a CsrTargetStorage<'a>,
    /// The source of the edge that first reaches each vertex, and that edge.
    reached: Vec<(usize, usize)>,
    /// The vertices, the closest to an initial state first.
    order: Vec<usize>,
}

fn edges(input: &CsrTargetStorage<'_>, vertex: usize) -> Range<usize> {
    match (input.offsets.get(vertex), input.offsets.get(vertex + 1)) {
        (Some(&start), Some(&end)) => start..end,
        _ => 0..0,
    }
}

fn target(input: &CsrTargetStorage<'_>, edge: usize) -> Option<usize> {
    input.targets.get(edge).map(|target| target as usize)
}

impl<'a> Tree<'a> {
    fn new(input: &'a CsrTargetStorage<'a>, control: &EvaluationControl) -> Result<Self, Verdict> {
        let mut reached = vec![(UNSEEN, 0_usize); input.representatives.len()];
        let mut order = Vec::new();
        for &root in input.roots {
            if let Some(entry) = reached.get_mut(root)
                && entry.0 == UNSEEN
            {
                *entry = (ROOT, 0);
                order.push(root);
            }
        }
        let mut visited = 0_usize;
        while let Some(&vertex) = order.get(visited) {
            if visited.is_multiple_of(1024) {
                poll(control)?;
            }
            visited += 1;
            for edge in edges(input, vertex) {
                if let Some(next) = target(input, edge)
                    && let Some(entry) = reached.get_mut(next)
                    && entry.0 == UNSEEN
                {
                    *entry = (vertex, edge);
                    order.push(next);
                }
            }
        }
        Ok(Self {
            input,
            reached,
            order,
        })
    }

    /// The path to `position`, whose step is `edge`.
    fn path(&self, position: LabelPosition, edge: Option<usize>) -> Option<Path> {
        let mut path = Vec::new();
        if let Some(end) = position.target {
            path.push((end, Some(edge?)));
        }
        let mut vertex = position.vertex;
        loop {
            match *self.reached.get(vertex)? {
                (UNSEEN, _) => return None,
                (ROOT, _) => {
                    path.push((vertex, None));
                    break;
                }
                (source, edge) => {
                    path.push((vertex, Some(edge)));
                    vertex = source;
                }
            }
        }
        path.reverse();
        Some(path)
    }
}

/// A state of the counterexample, labeled as the search labels its own.
fn trace_state(
    model: &Model,
    input: &CsrTargetStorage<'_>,
    edge: Option<usize>,
    state: &dive_trace::State,
) -> Result<TraceState, Verdict> {
    let (label, action) = match edge {
        None => ("<Initial predicate>".to_owned(), None),
        Some(edge) => match input
            .actions
            .get(edge)
            .and_then(|id| model.actions.get(id as usize))
        {
            Some(action) => (
                action.label().to_owned(),
                crate::core_engine::action_name(model, action),
            ),
            None => ("Stuttering".to_owned(), None),
        },
    };
    Ok(TraceState {
        label,
        action,
        values: state
            .iter()
            .cloned()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| inconsistent("a failed label's state is incomplete"))?,
        text: None,
        partial: None,
        draws: Vec::new(),
    })
}
