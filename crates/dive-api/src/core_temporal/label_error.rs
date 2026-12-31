//! An error of a part of a temporal property, found while the behavior graph
//! is labeled: the path to the state or step where the part fails.

use std::collections::VecDeque;
use std::sync::Arc;

use dive_eval::{ErrorClass, EvalError};
use dive_liveness::analyze::periodic::PeriodicFailure;
use dive_liveness::analyze::{DetailedFailure, LabelPosition};
use dive_model::Model;
use dive_runtime::budget::EvaluationControl;
use dive_runtime::capture::CsrTargetStorage;
use dive_runtime::{CheckResult, Counterexample, ErrorSite, TraceState, Verdict};
use dive_trace::temporal::TemporalError;
use dive_trace::{ErrorEndpoint, ErrorPlace};

use crate::core_native_graph::{NativeGraph, poll, source_error};
use crate::core_native_values::NativeValues;

/// The error and the behavior that ends with it.
pub(super) struct LabelError {
    verdict: Verdict,
    states: Vec<TraceState>,
}

impl LabelError {
    /// `safety`, whose search ended without an error, with this error and the
    /// counts of the states the analysis had.
    pub(super) fn into_result(self, safety: CheckResult, failure: &PeriodicFailure) -> CheckResult {
        let mut result = safety;
        let explored = failure
            .failure
            .failure()
            .exploration
            .as_deref()
            .or(failure.prefix.as_deref());
        if let Some(explored) = explored {
            result.stats = Some(explored.stats);
        }
        result.verdict = self.verdict;
        result.counterexample = Some(Counterexample {
            states: self.states,
            ending_draws: Vec::new(),
            violates: None,
        });
        result.tlc_prints_stats = true;
        result
    }
}

/// The error of a failed label, when a temporal property needs the part that
/// raises it. `None` leaves the failure as it is: the error is not one of the
/// specification, has no source position, or no property needs the part; or
/// the graph's paths are not behaviors, because a `VIEW` or `SYMMETRY`
/// reduces it.
pub(super) fn find(
    model: &Model,
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    failure: &DetailedFailure,
    control: &Arc<EvaluationControl>,
) -> Result<Option<LabelError>, Verdict> {
    let Some((error, position)) = failed_label(failure) else {
        return Ok(None);
    };
    let reduced = model.view.is_some()
        || (model.symmetry.is_some() && !model.symmetry_liveness().unreduced());
    if error.class() != ErrorClass::Eval || reduced {
        return Ok(None);
    }
    let (site, place) = if position.target.is_some() {
        (ErrorSite::TemporalStep, ErrorPlace::TemporalStep)
    } else {
        (ErrorSite::TemporalState, ErrorPlace::TemporalState)
    };
    let Some(endpoint) = ErrorEndpoint::from_error(&model.ir, error, place) else {
        return Ok(None);
    };
    let input = graph.input();
    let Some(path) = shortest_path(&input, position, control)? else {
        return Err(inconsistent("a failed label has no path"));
    };
    let mut states = Vec::with_capacity(path.len());
    for &(vertex, _) in &path {
        poll(control)?;
        let row = input
            .representatives
            .get(vertex)
            .ok_or_else(|| inconsistent("a failed label has no state"))?;
        states.push(
            values
                .read_retained(graph, *row as usize, control)
                .map_err(source_error)?,
        );
    }
    let matters = {
        let _scope = control
            .enter(&model.evaluator)
            .map_err(|error| inconsistent(&error.to_string()))?;
        dive_trace::temporal_error_matters(model, &states, error.ec().name(), &endpoint)
    };
    match matters {
        Ok(true) => {}
        Err(TemporalError::Interrupted(error)) => {
            return Err(control
                .verdict(&error)
                .unwrap_or_else(|| inconsistent(&error.to_string())));
        }
        Err(TemporalError::Fault(message)) => return Err(Verdict::InternalError { message }),
        Ok(false) | Err(_) => return Ok(None),
    }
    let states = path
        .iter()
        .zip(&states)
        .map(|(&(_, edge), state)| trace_state(model, &input, edge, state))
        .collect::<Result<_, _>>()?;
    Ok(Some(LabelError {
        verdict: dive_runtime::class::temporal_error(error, site),
        states,
    }))
}

fn inconsistent(message: &str) -> Verdict {
    Verdict::InternalError {
        message: format!("temporal label error: {message}"),
    }
}

fn failed_label(failure: &DetailedFailure) -> Option<(&EvalError, LabelPosition)> {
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

/// A shortest path from an initial state to `position`.
fn shortest_path(
    input: &CsrTargetStorage<'_>,
    position: LabelPosition,
    control: &EvaluationControl,
) -> Result<Option<Path>, Verdict> {
    const UNSEEN: usize = usize::MAX;
    const ROOT: usize = usize::MAX - 1;
    // The source of the edge that first reaches each vertex, and that edge.
    let mut reached = vec![(UNSEEN, 0_usize); input.representatives.len()];
    let mut queue = VecDeque::new();
    for &root in input.roots {
        if let Some(entry) = reached.get_mut(root)
            && entry.0 == UNSEEN
        {
            *entry = (ROOT, 0);
            queue.push_back(root);
        }
    }
    let edges = |vertex: usize| match (input.offsets.get(vertex), input.offsets.get(vertex + 1)) {
        (Some(&start), Some(&end)) => start..end,
        _ => 0..0,
    };
    let target = |edge: usize| input.targets.get(edge).map(|target| target as usize);
    let known = |reached: &[(usize, usize)], vertex: usize| {
        reached.get(vertex).is_some_and(|entry| entry.0 != UNSEEN)
    };
    let mut visited = 0_usize;
    while !known(&reached, position.vertex)
        && let Some(vertex) = queue.pop_front()
    {
        if visited.is_multiple_of(1024) {
            poll(control)?;
        }
        visited += 1;
        for edge in edges(vertex) {
            if let Some(next) = target(edge)
                && let Some(entry) = reached.get_mut(next)
                && entry.0 == UNSEEN
            {
                *entry = (vertex, edge);
                queue.push_back(next);
            }
        }
    }
    if !known(&reached, position.vertex) {
        return Ok(None);
    }
    let mut path = Vec::new();
    if let Some(end) = position.target {
        let Some(edge) = edges(position.vertex).find(|&edge| target(edge) == Some(end)) else {
            return Ok(None);
        };
        path.push((end, Some(edge)));
    }
    let mut vertex = position.vertex;
    loop {
        match reached[vertex] {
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
    Ok(Some(path))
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
