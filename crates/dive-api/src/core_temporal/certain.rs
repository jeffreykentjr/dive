//! A violation that stands whatever the value of a part of a temporal property
//! that cannot be evaluated: `~(<>(n = 0) \/ []<>(1 \div n = 0))` is false on
//! every behavior with a state where `n = 0`.

use std::collections::BTreeSet;
use std::sync::Arc;

use dive_ir::Ir;
use dive_liveness::analyze::periodic::external::{GraphCheck, NativeAnalysis, NativeFinal};
use dive_liveness::analyze::periodic::{Checks, PeriodicFailure};
use dive_liveness::analyze::{ActionEvaluation, BadPrefixWord, StateEvaluation};
use dive_runtime::budget::EvaluationControl;
use dive_runtime::capture::{CsrCapture, CsrComplete, CsrPrefix};
use dive_runtime::{CheckOptions, CheckResult};

use super::label_error::{MAX_WORK, failed_label};
use crate::core_native_graph::NativeGraph;
use crate::core_native_values::NativeValues;
use crate::temporal::Report;

/// Whether `failure` is an error of the specification in a part of a property.
pub(super) fn possible(failure: &PeriodicFailure) -> bool {
    failed_label(&failure.failure).is_some_and(|(error, _)| error.is_of_specification())
}

/// What violates a property whatever the parts without a value are.
pub(super) enum Found {
    /// A finite behavior that no continuation can repair.
    Prefix(BadPrefixWord),
    /// A periodic behavior.
    Word(Box<NativeAnalysis>, Checks),
}

/// The violation that the graph has whatever the parts without a value are,
/// after an analysis that [`possible`] accepts. `level` is the last complete level
/// of an unfinished graph. `None` when there is no such violation, when the
/// graph is over [`MAX_WORK`] labels, or at a limit of the run.
pub(super) fn find(
    check: &GraphCheck<'_>,
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    (safety, level): (&CheckResult, Option<u64>),
    (options, control): (&CheckOptions, &EvaluationControl),
) -> Option<Found> {
    if labels(check, graph) > MAX_WORK {
        return None;
    }
    let mut certain = check.despite_missing_parts().ok()?;
    let none = BTreeSet::new();
    let mut read = |row, control: &EvaluationControl| values.read_retained(graph, row, control);
    if certain.bad_prefix_possible(&none) {
        let graph = CsrCapture::checked_targets(graph.input(), graph.limits(), control).ok()?;
        if let Some(word) = certain
            .bad_prefix_native_with_reader(&none, &graph, &mut read)
            .ok()?
        {
            return Some(Found::Prefix(word));
        }
    }
    let (safety, options) = (safety.clone(), options.clone());
    let (input, limits) = (graph.input(), graph.limits());
    let found = if let Some(level) = level {
        let prefix =
            CsrPrefix::from_target_producer(input, level, safety, options, limits, control).ok()?;
        if !certain.search_prefix(prefix.graph(), &mut read).ok()? {
            return None;
        }
        certain.finish_native_prefix(prefix, &mut read)
    } else {
        let complete =
            CsrComplete::from_target_producer(input, safety, options, limits, control).ok()?;
        certain.finish_native(complete, &mut read)
    };
    match found.ok()? {
        // Without such a word the graph says nothing about the property.
        (NativeAnalysis::Final(NativeFinal::Holds(_)), _) => None,
        (found, checks) => Some(Found::Word(Box::new(found), checks)),
    }
}

/// The labels of one analysis: the predicates of every property in each state
/// and on each step.
fn labels(check: &GraphCheck<'_>, graph: &NativeGraph) -> u64 {
    let input = graph.input();
    let steps = input.offsets.last().copied().unwrap_or(0);
    let places = input.representatives.len().saturating_add(steps);
    u64::try_from(places.saturating_mul(check.native_predicates().count())).unwrap_or(u64::MAX)
}

/// What a report of such a violation says about the part that `failure` met.
pub(super) fn note(ir: &Arc<Ir>, failure: &PeriodicFailure, report: &Report) -> Option<String> {
    let (error, _) = failed_label(&failure.failure)?;
    let property = failed_property(failure)?;
    let named = report.violated_natively();
    let location =
        dive_runtime::position(error, ir).unwrap_or_else(|| "an unknown position".to_owned());
    let message = error.message();
    if report
        .unevaluated()
        .iter()
        .any(|open| open.property == property)
    {
        return None;
    }
    Some(if named.iter().any(|name| name == property) {
        format!(
            "A part of the temporal property {property} cannot be evaluated, at {location}: {message}. The behavior violates {property} whatever the value of that part."
        )
    } else {
        format!(
            "The temporal property {property} cannot be evaluated in some state or step, at {location}: {message}"
        )
    })
}

/// The property whose predicate failed.
fn failed_property(failure: &PeriodicFailure) -> Option<&str> {
    let failure = &failure.failure;
    let state = failure.state_evaluation().map(StateEvaluation::property);
    state.or_else(|| failure.action_evaluation().map(ActionEvaluation::property))
}
