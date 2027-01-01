//! Bounded behavior-graph capture: the graph, evidence and admission types
//! every producer shares (ADR 0155).
//!
//! A complete graph is exploration evidence, not a temporal verdict. A
//! producer (the execution core, through [`GraphBuilder`] and [`CsrCapture`])
//! retains every
//! accepted generated edge, including duplicates, and adds explicit implicit
//! stutters.

use std::collections::BTreeMap;

use dive_eval::next::{StateVals, Successor};
use dive_model::{Model, UnsupportedKind};

use crate::admission as engine;
use crate::{CheckOptions, CheckResult, Collision, Stats, Verdict, Workers};

mod csr;
mod evidence;
mod targets;
pub use csr::{
    CsrActionBlocks, CsrActions, CsrCapture, CsrCaptureColumns, CsrCaptureInput, CsrComplete,
    CsrEdgeRows, CsrOrdinals, CsrPrefix, CsrStorage, CsrTargetStorage,
};
pub use evidence::{CompleteEvidence, PrefixEvidence};
pub use targets::{CsrTargets, PackedTargetPrefix, PackedTargets, TargetCapacityError};

/// Refuses an actual Next or action-candidate error whose TLC primary depends
/// on unproved later temporal demand. This is an admission guard, not evidence that fairness
/// failed, and never changes an error into GENERAL.
///
/// TLC's worker continues liveness-row processing after a Next exception.
/// A reached row error can clear `keepCallStack`, preserving the original
/// primary instead of the ordinary replay class. Neither a temporal clause nor
/// an unconfirmed Next word certifies that subsequent demand/replay. This
/// guard adds no authority to existing `EvalException` classifications; measured
/// division-by-zero Next controls retain their existing behavior.
///
/// Statistics, output, workers and elapsed time remain the actual producer's.
/// The old uncertified error-ending claim and TLC-class/reporting flag are
/// removed. Successful searches and safety-only errors are unchanged.
///
/// ```no_run
/// # fn stopped(model: &dive_model::Model, result: &mut dive_runtime::CheckResult) {
/// if dive_runtime::capture::refuse_unproved_temporal_next_error(model, result) {
///     assert!(!result.verdict.is_verdict());
///     assert!(result.verdict.tlc().is_none());
/// }
/// # }
/// ```
pub fn refuse_unproved_temporal_next_error(model: &Model, result: &mut CheckResult) -> bool {
    if model.implied_temporals.is_empty() {
        return false;
    }
    let Verdict::EvaluationError {
        site,
        cause,
        verified,
        ..
    } = &result.verdict
    else {
        return false;
    };
    // The check confirms the class of a step property's error by independent
    // replay, and refuses it otherwise.
    if *site == crate::ErrorSite::ImpliedAction && *verified {
        return false;
    }
    if !matches!(
        site,
        crate::ErrorSite::Next
            | crate::ErrorSite::ActionConstraint
            | crate::ErrorSite::ImpliedAction
    ) {
        return false;
    }
    if cause.is_eval_exception() {
        return false;
    }
    let observed = format!(
        "Evaluation error in the {} check: {}",
        site.name(),
        cause.message()
    );
    result.verdict = Verdict::Unsupported {
        feature: "post-Next temporal-demand primary error classification without a reached-row replay certificate".into(),
    };
    result.tlc_prints_stats = false;
    result.counterexample = None;
    result.notes.push(observed);
    true
}

/// Refuses an incomplete successor of a state after Init under a temporal
/// property. TLC's temporal work on the states before it may report another
/// error first, so the 2109 report is withheld. Core calls this under
/// `--compat=tlc` when it cannot prove that no other error comes first; the
/// default profile reports the validated word instead (D-053).
///
/// ```no_run
/// # fn stopped(model: &dive_model::Model, result: &mut dive_runtime::CheckResult) {
/// if dive_runtime::capture::refuse_later_incomplete_successor_under_temporal(model, result) {
///     assert!(!result.verdict.is_verdict());
/// }
/// # }
/// ```
pub fn refuse_later_incomplete_successor_under_temporal(
    model: &Model,
    result: &mut CheckResult,
) -> bool {
    if model.temporals.is_empty() && model.implied_temporals.is_empty() {
        return false;
    }
    let Verdict::NotCompletelySpecified {
        initial: false,
        message,
        ..
    } = &result.verdict
    else {
        return false;
    };
    let later = result
        .counterexample
        .as_ref()
        .is_some_and(|word| word.states.len() > 2);
    if !later {
        return false;
    }
    let observed = format!("Observed incomplete successor: {message}");
    result.verdict = Verdict::Unsupported {
        feature: "an incomplete successor of a state after Init under a temporal property (TLC's temporal work on earlier states may report another error first)".into(),
    };
    result.tlc_prints_stats = false;
    result.counterexample = None;
    result.notes.push(observed);
    true
}

/// Reports TLC's error in a temporal property's state predicate on an initial
/// state ahead of the check's own ending (#1716).
///
/// TLC enumerates Init, checking the invariants, and then evaluates the
/// tableau's state predicates on each queued initial state before it expands
/// any of them ([`Model::first_initial_temporal_error`]). An error there is
/// `GENERAL` or `TLC_INITIAL_STATE` (exit 255) with the Init counts and no
/// trace, ahead of a deadlock, a Next error, a later violation or a liveness verdict. A check
/// that ends on an initial state that violates an invariant is the caller's
/// ([`ends_initially_violated`]).
///
/// Returns the state and error when it reports one; the caller must confirm
/// it independently. Stops, budget and internal outcomes, refusals and
/// endings that TLC reaches while it enumerates Init are left alone.
///
/// `one_root_error` holds when the caller has found exactly one `<>S` part
/// that errs, on exactly one of its own initial states
/// ([`Model::initial_temporal_parts`]); then anything but that error is
/// refused by name, never left to the check's own ending.
///
/// # Errors
/// An interruption from `poll`.
pub fn report_initial_temporal_error(
    model: &Model,
    result: &mut CheckResult,
    one_root_error: bool,
    poll: &mut dyn FnMut() -> Result<(), dive_eval::EvalError>,
) -> Result<Option<std::sync::Arc<[Option<dive_value::Value>]>>, dive_eval::EvalError> {
    if model.temporals.is_empty() && model.implied_temporals.is_empty() {
        return Ok(None);
    }
    if !ends_after_init(result) {
        return Ok(None);
    }
    match model.first_initial_temporal_error(poll)? {
        dive_model::InitialTemporalOrder::Error(found) => {
            let text =
                crate::diagnostic::state_text(model, &found.state, model.evaluator.options().ctx);
            result.verdict = crate::class::initial_temporal_error(&found.error, &text);
            result.stats = Some(Stats {
                generated: found.generated,
                distinct: found.distinct,
                left_on_queue: found.distinct,
                depth: 1,
                initial_generated: found.generated,
            });
            result.tlc_prints_stats = true;
            result.counterexample = None;
            result.diagnostic_witness = None;
            result.collision = None;
            Ok(Some(found.state))
        }
        _ if one_root_error => {
            refuse_initial_temporal(result, INITIAL_TEMPORAL_UNORDERED);
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// Refused: a temporal property's error on an initial state that Core does
/// not place in TLC's Init enumeration.
pub const INITIAL_TEMPORAL_UNORDERED: &str = "a temporal property's error on an initial state that Core cannot place in TLC's enumeration of Init (a constraint or invariant that does not evaluate, or more initial states than it walks)";

/// Refused: a temporal property's error on an initial state at or before one
/// that violates an invariant, where Core does not know which comes first.
pub const INITIAL_TEMPORAL_BEHIND_VIOLATION: &str = "a temporal property's error on an initial state at or before one that violates an invariant, where Core does not know TLC's order of the initial states or of the property's predicates (Init may read strings, model values or records)";

/// Refused: errors on several initial states, or in several properties. TLC
/// reports the first it reaches (exit 75 or 255), which depends on its Init
/// enumeration.
pub const INITIAL_TEMPORAL_SEVERAL: &str =
    "temporal property errors on several initial states, or in several properties";

/// Refused: a temporal property's state predicate fails on an initial state
/// in a shape other than the `S` of a property `<>S`, or an `S` is not a
/// Boolean.
pub const INITIAL_TEMPORAL_SHAPE: &str = "a temporal property's state predicate that fails on an initial state outside a property `<>S` with a Boolean `S`";

/// Replaces the check's ending with the refusal `feature`.
pub fn refuse_initial_temporal(result: &mut CheckResult, feature: &str) {
    result.verdict = Verdict::Unsupported {
        feature: feature.into(),
    };
    result.tlc_prints_stats = false;
    result.counterexample = None;
    result.diagnostic_witness = None;
    result.collision = None;
}

/// Whether the check's ending comes after TLC's tableau has run on the
/// initial states: success, a deadlock, a Next-time error or a violation on
/// a later state.
#[must_use]
pub fn ends_after_init(result: &CheckResult) -> bool {
    let later = result
        .counterexample
        .as_ref()
        .is_some_and(|word| word.states.len() > 1);
    match &result.verdict {
        Verdict::Success
        | Verdict::Deadlock
        | Verdict::ActionPropertyViolated { .. }
        | Verdict::PostconditionFalse { .. }
        | Verdict::NotCompletelySpecified { initial: false, .. } => true,
        Verdict::InvariantViolated { initial, .. } => !initial,
        Verdict::EvaluationError { site, .. } => match site {
            crate::ErrorSite::Next
            | crate::ErrorSite::ActionConstraint
            | crate::ErrorSite::ImpliedAction
            | crate::ErrorSite::Postcondition => true,
            crate::ErrorSite::Constraint
            | crate::ErrorSite::View
            | crate::ErrorSite::Fingerprint
            | crate::ErrorSite::Invariant => later,
            _ => false,
        },
        _ => false,
    }
}

/// Whether the check ends on an initial state that violates an invariant or
/// implied initial predicate.
#[must_use]
pub fn ends_initially_violated(result: &CheckResult) -> bool {
    matches!(
        result.verdict,
        Verdict::InvariantViolated { initial: true, .. }
            | Verdict::PropertyViolatedInitially { .. }
    )
}

/// Refuses a Next error on an initial state, or an incomplete successor of
/// one, unless it is the first initial state and every state predicate of the
/// temporal properties is proved to evaluate on every initial state.
///
/// TLC evaluates the tableau's state predicates on an initial state before it
/// evaluates Next on any of them, so a failing predicate is its primary error
/// (GENERAL 1000, or 2102 for a non-Boolean value) and the Next error is never
/// reached. TLC also finishes an earlier initial state, temporal checks on its
/// row included, before a later one, so only the first is admitted. The
/// refusal holds at every worker count.
///
/// ```no_run
/// # fn stopped(model: &dive_model::Model, result: &mut dive_runtime::CheckResult) {
/// if dive_runtime::capture::refuse_next_error_behind_initial_tableau_error(model, result) {
///     assert!(!result.verdict.is_verdict());
/// }
/// # }
/// ```
pub fn refuse_next_error_behind_initial_tableau_error(
    model: &Model,
    result: &mut CheckResult,
) -> bool {
    let Some(observed) = next_error_behind_initial_tableau_error(model, result) else {
        return false;
    };
    result.verdict = Verdict::Unsupported {
        feature: "a Next error on an initial state that is not the first one, or where the state predicates of the temporal properties are not proved to evaluate on every initial state (TLC reports a temporal error first)".into(),
    };
    result.tlc_prints_stats = false;
    result.counterexample = None;
    result.notes.push(observed);
    true
}

/// The error on an initial state that
/// [`refuse_next_error_behind_initial_tableau_error`] refuses, as a note, or
/// `None` when TLC reports it first too. The default profile reports the
/// error once its word is confirmed (D-053).
///
/// ```no_run
/// # fn stopped(model: &dive_model::Model, result: &dive_runtime::CheckResult) {
/// if let Some(observed) =
///     dive_runtime::capture::next_error_behind_initial_tableau_error(model, result)
/// {
///     assert!(observed.starts_with("Observed"));
/// }
/// # }
/// ```
#[must_use]
pub fn next_error_behind_initial_tableau_error(
    model: &Model,
    result: &CheckResult,
) -> Option<String> {
    if model.temporals.is_empty() && model.implied_temporals.is_empty() {
        return None;
    }
    let states = result
        .counterexample
        .as_ref()
        .map(|word| word.states.as_slice());
    // The initial state whose Next expansion failed, and what was observed:
    // an evaluation error on the state itself, or a successor that leaves a
    // variable unassigned (#1700).
    let (first, observed) = match (&result.verdict, states) {
        (Verdict::EvaluationError { site, cause, .. }, Some([first]))
            if matches!(
                site,
                crate::ErrorSite::Next
                    | crate::ErrorSite::ActionConstraint
                    | crate::ErrorSite::ImpliedAction
            ) =>
        {
            (
                first,
                format!(
                    "Evaluation error in the {} check: {}",
                    site.name(),
                    cause.message()
                ),
            )
        }
        // The word of a failed check on a step ends with the step's candidate.
        (
            Verdict::EvaluationError {
                site,
                cause,
                verified: true,
                ..
            },
            Some([first, _]),
        ) if matches!(
            site,
            crate::ErrorSite::Constraint
                | crate::ErrorSite::ActionConstraint
                | crate::ErrorSite::ImpliedAction
        ) =>
        {
            (
                first,
                format!(
                    "Evaluation error in the {} check: {}",
                    site.name(),
                    cause.message()
                ),
            )
        }
        (
            Verdict::NotCompletelySpecified {
                initial: false,
                message,
                ..
            },
            Some([first, _]),
        ) => (first, format!("Observed incomplete successor: {message}")),
        _ => return None,
    };
    let state: std::sync::Arc<[Option<dive_value::Value>]> =
        first.values.iter().cloned().map(Some).collect();
    let complete = first.partial.is_none() && state.len() == result.var_names.len();
    if complete
        && matches!(
            model.first_initial_next_error_precedes_temporal_errors(&state, &mut || Ok(())),
            Ok(true)
        )
    {
        return None;
    }
    Some(observed)
}

/// Maximum concurrently expanded source units during parallel capture.
/// Fixed waves use this cap regardless of physical worker pool width.
pub const MAX_EXPANSION_UNITS: usize = 8;

/// Explicit entry-count bounds for retained graph data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum retained graph representatives. The ordinary engine may insert
    /// the deciding state before collector admission fails; stopping distinct
    /// counts can therefore exceed this bound by that state. This is not a
    /// complete seen-set or aggregate heap budget.
    pub states: usize,
    /// Maximum generated and implicit-stutter edges combined.
    pub edges: usize,
    /// Maximum generated states, including duplicates and out-of-model states.
    pub generated: u64,
    /// Maximum emitted successors of one expanded source. This separate scratch
    /// admission bound applies before successor checks in either engine. Parallel
    /// capture buffers at most eight sources at once, regardless of worker count.
    /// TLC setting: no such capture bound; exceeding it is a resource refusal,
    /// never a complete exploration or evidence of TLC agreement.
    pub successors_per_unit: u64,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            states: 1_000_000,
            edges: 8_000_000,
            generated: 32_000_000,
            successors_per_unit: 65_536,
        }
    }
}

/// A generated transition or an implicit full-state stutter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    /// Dense destination state id.
    pub to: usize,
    /// Original successor ordinal, or `None` for the implicit stutter.
    pub ordinal: Option<u64>,
    /// TLC's action label, absent for an implicit stutter.
    pub label: Option<String>,
}

/// An accepted generated successor, before stored representative replacement.
/// This excludes the engine-added stutter.
#[derive(Clone, Debug)]
pub struct ConcreteSuccessor {
    /// Original concrete IR-ordered values, including already seen states.
    pub state: StateVals,
    /// Original source-wide generation ordinal.
    pub ordinal: u64,
    /// Original action label.
    pub label: String,
}

/// Actual retained safety graph completion. Public graph fields, copied
/// statistics and a zero queue cannot construct this producer-owned receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphCompletion {
    states: usize,
    edges: usize,
    concrete_successors: usize,
    roots: usize,
    limits: Limits,
}
impl GraphCompletion {
    fn finalize(graph: &BehaviorGraph, counters: Stats, limits: Limits) -> Result<Self, Verdict> {
        let states = graph.states.len();
        Self::check_header(states, &graph.roots, counters, limits, None)?;
        if graph.edges.len() != states || graph.concrete.len() != states {
            return Err(bug("incomplete graph/statistics at successful EOF"));
        }
        let mut edges = 0usize;
        let mut concrete_successors = 0usize;
        // The already-admitted retention limits bound this structural scan.
        // No values are hashed, normalized, compared or evaluated here.
        for (source, (row, concrete)) in graph.edges.iter().zip(&graph.concrete).enumerate() {
            edges = edges
                .checked_add(row.len())
                .filter(|&n| n <= limits.edges)
                .ok_or_else(|| limit("completion edges"))?;
            concrete_successors = concrete_successors
                .checked_add(concrete.len())
                .ok_or_else(|| limit("completion concrete successors"))?;
            if row.len()
                != concrete
                    .len()
                    .checked_add(1)
                    .ok_or_else(|| limit("completion row"))?
                || row
                    .last()
                    .is_none_or(|e| e.to != source || e.ordinal.is_some() || e.label.is_some())
            {
                return Err(bug("missing completed source/stutter row"));
            }
            for (edge, original) in row.iter().zip(concrete) {
                if edge.to >= states
                    || edge.ordinal != Some(original.ordinal)
                    || edge.label.as_deref() != Some(original.label.as_str())
                {
                    return Err(bug("inconsistent completed concrete transition"));
                }
            }
        }
        Ok(Self {
            states,
            edges,
            concrete_successors,
            roots: graph.roots.len(),
            limits,
        })
    }

    // Both retained-value and CSR producers use the same completion header.
    // Successful safety EOF is necessary; the representation-specific checks
    // must additionally establish every expanded row and original successor.
    fn check_header(
        states: usize,
        roots: &[usize],
        counters: Stats,
        limits: Limits,
        control: Option<&crate::budget::EvaluationControl>,
    ) -> Result<(), Verdict> {
        if let Some(control) = control {
            csr::poll(control)?;
        }
        if states > limits.states || counters.generated > limits.generated {
            return Err(limit("completion entries"));
        }
        if counters.distinct != u64::try_from(states).map_err(|_| bug("state count range"))?
            || counters.left_on_queue != 0
            || (states != 0 && roots.is_empty())
        {
            return Err(bug("incomplete graph/statistics at successful EOF"));
        }
        let mut previous = None;
        for (index, &root) in roots.iter().enumerate() {
            if let Some(control) = control {
                csr::checkpoint(control, index)?;
            }
            if root >= states || previous.is_some_and(|p| p >= root) {
                return Err(bug("invalid completed initial roots"));
            }
            previous = Some(root);
        }
        Ok(())
    }
    /// Retained representatives, generated edges plus implicit stutters,
    /// original concrete successors, and distinct initial roots, respectively.
    #[must_use]
    pub fn entries(&self) -> (usize, usize, usize, usize) {
        (
            self.states,
            self.edges,
            self.concrete_successors,
            self.roots,
        )
    }
    /// Actual supplied capture entry limits; these are not aggregate byte bounds.
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.limits
    }
}

/// Receives committed initialization and completed BFS levels on the coordinator.
///
/// All methods are inert by default. Initial events follow successful Init;
/// edge events follow a fully committed level, in source and generator order.
/// A failed or partial level emits no edge or level event. Callback errors stop
/// exploration without a completed graph. These hooks establish no temporal verdict.
///
pub trait Observer: Send {
    /// Requests a prefix stop after a successful completed-level callback.
    /// Exhausted frontiers cannot stop as prefixes. The default preserves all existing observation behavior.
    fn stop_after_level(&self) -> bool {
        false
    }

    /// A distinct accepted initial state after every Init check succeeded.
    /// Counters describe the complete initialization, including excluded candidates.
    ///
    /// # Errors
    /// Return a diagnostic to stop exploration at the initialization boundary.
    fn init(&mut self, _id: usize, _state: &StateVals, _stats: Stats) -> Result<(), String> {
        Ok(())
    }

    /// An accepted transition or implicit stutter from a completed level.
    /// `successor` is the original concrete state, including seen-state occurrences.
    /// Counters include all generated candidates at the completed level.
    ///
    /// # Errors
    /// Return a diagnostic to stop exploration at this completed-level boundary.
    fn edge(
        &mut self,
        _from: usize,
        _edge: &Edge,
        _successor: &StateVals,
        _stats: Stats,
    ) -> Result<(), String> {
        Ok(())
    }

    /// A fully committed level and its borrowed graph, after frontier append.
    /// Unexpanded frontier states have empty outgoing rows. A prefix without a
    /// violation does not prove a temporal property; exhaustion is still required.
    ///
    /// # Errors
    /// Return a diagnostic to stop exploration at this completed-level boundary.
    fn level_done(
        &mut self,
        _level: u64,
        _graph: &BehaviorGraph,
        _stats: Stats,
    ) -> Result<(), String> {
        Ok(())
    }
}

/// A fully explored behavior graph in the engine's discovery order.
/// States use the bound model's IR variable order. Fingerprint-mode identity
/// has the same collision qualifications as the safety engine.
#[derive(Clone, Debug)]
pub struct BehaviorGraph {
    /// Concrete state representatives, including all variable assignments.
    pub states: Vec<StateVals>,
    /// Outgoing edges in generator order, then the implicit stutter.
    pub edges: Vec<Vec<Edge>>,
    /// Accepted original generated successors in source-wide generator order.
    /// Rows include duplicates and seen successors, and exclude implicit stutter.
    /// Their concrete values must not be reconstructed from `states[edge.to]`.
    pub concrete: Vec<Vec<ConcreteSuccessor>>,
    /// Distinct in-model initial states in discovery order.
    pub roots: Vec<usize>,
}

/// Evidence from a completed safety exploration. Standard capture does not
/// evaluate temporal predicates. An observed capture can evaluate caller-owned
/// predicates, but this evidence never certifies temporal acceptance.
#[derive(Clone, Debug)]
pub struct Complete {
    evidence: CompleteEvidence,
    /// Run settings, including the reported seed, profile and store mode.
    pub options: CheckOptions,
    /// The complete graph, including seen-state edges and implicit stutters.
    pub graph: BehaviorGraph,
    /// The shared engine's counters. Implicit stutters do not inflate them.
    pub stats: Stats,
    /// The safety engine's collision figures, absent for exact mode.
    pub collision: Option<Collision>,
    /// Requested and actual execution pool widths. Fixed waves contain at most
    /// eight source states; a smaller frontier can use fewer concurrent units.
    pub workers: Workers,
    /// Start-up, assumption and search output in order.
    pub output: Vec<String>,
    /// Binding warnings, retaining their TLC message codes.
    pub warnings: Vec<(u32, String)>,
}

impl Complete {
    /// Immutable producer completion fact, independent of later edits to the
    /// publicly inspectable graph or counters. Edited fields cannot recertify it.
    #[must_use]
    pub fn completion(&self) -> &GraphCompletion {
        self.evidence.completion()
    }
    /// Actual ordinary safety-engine outcome, retained without reconstructing
    /// counts, diagnostics, stopping facts or worker metadata from the graph.
    /// This receipt does not certify any temporal obligation.
    #[must_use]
    pub fn safety_result(&self) -> &CheckResult {
        self.evidence.safety_result()
    }

    /// Original graph-independent producer facts. Public capture-field edits do
    /// not recertify the completed graph or change these facts.
    #[must_use]
    pub fn evidence(&self) -> &CompleteEvidence {
        &self.evidence
    }

    /// Releases graph storage and retains only original producer facts.
    /// This operation performs no temporal check and creates no holding verdict.
    #[must_use]
    pub fn into_evidence(self) -> CompleteEvidence {
        self.evidence
    }

    fn from_producer(
        graph: BehaviorGraph,
        result: CheckResult,
        options: CheckOptions,
        stats: Stats,
        completion: GraphCompletion,
    ) -> Self {
        Self {
            collision: result.collision.clone(),
            workers: result.workers.clone(),
            output: result.output.clone(),
            warnings: result.warnings.clone(),
            evidence: CompleteEvidence::new(result, options.clone(), stats, completion),
            options,
            graph,
            stats,
        }
    }
}

/// Actual committed-level exploration prefix, explicitly not completion.
#[derive(Clone, Debug)]
pub struct Prefix {
    evidence: PrefixEvidence,
    /// Original run settings.
    pub options: CheckOptions,
    /// Retained graph; unexpanded rows remain empty.
    pub graph: BehaviorGraph,
    /// Actual counters at the committed boundary.
    pub stats: Stats,
    /// Fingerprint qualifications, absent for exact storage.
    pub collision: Option<Collision>,
    /// Actual requested and used workers after joined work.
    pub workers: Workers,
    /// Startup and exploration output in order.
    pub output: Vec<String>,
    /// Actual startup warnings.
    pub warnings: Vec<(u32, String)>,
}
impl Prefix {
    /// Last fully committed expansion level. No complete verdict is implied.
    #[must_use]
    pub const fn level(&self) -> u64 {
        self.evidence.level()
    }

    /// Original facts from the successful committed boundary, without completion.
    #[must_use]
    pub fn evidence(&self) -> &PrefixEvidence {
        &self.evidence
    }

    /// Releases the partial graph and retains the actual incomplete-prefix facts.
    /// It cannot promote a prefix to completed exploration.
    #[must_use]
    pub fn into_evidence(self) -> PrefixEvidence {
        self.evidence
    }

    fn from_producer(
        graph: BehaviorGraph,
        result: CheckResult,
        options: CheckOptions,
        stats: Stats,
        level: u64,
    ) -> Self {
        Self {
            collision: result.collision.clone(),
            workers: result.workers.clone(),
            output: result.output.clone(),
            warnings: result.warnings.clone(),
            evidence: PrefixEvidence::new(result, options.clone(), stats, level),
            options,
            graph,
            stats,
        }
    }
}

/// Controlled capture distinguishes a real prefix from completed exploration.
#[derive(Clone, Debug)]
pub enum ControlledExploration {
    /// Actual complete exploration, without a temporal verdict.
    Complete(Box<Complete>),
    /// Requested stop after a fully committed, unexhausted level.
    Prefix(Box<Prefix>),
    /// Safety, resource or unsupported stop.
    Stopped(Box<CheckResult>),
}
impl From<Exploration> for ControlledExploration {
    fn from(value: Exploration) -> Self {
        match value {
            Exploration::Complete(c) => Self::Complete(c),
            Exploration::Stopped(s) => Self::Stopped(s),
        }
    }
}

#[doc(hidden)]
pub fn elapsed(result: &mut Exploration, duration: std::time::Duration) {
    match result {
        Exploration::Stopped(stop) => stop.elapsed = duration,
        Exploration::Complete(complete) => complete.evidence.set_elapsed(duration),
    }
}

/// Graph capture cannot turn an incomplete or unsupported search into success.
#[derive(Clone, Debug)]
pub enum Exploration {
    /// Complete safety exploration; explicitly not a temporal verdict.
    Complete(Box<Complete>),
    /// A safety stop, unsupported feature, resource bound or internal failure.
    /// No partial graph is exposed as complete.
    Stopped(Box<CheckResult>),
}

#[derive(Debug)]
#[doc(hidden)]
pub struct Collector<K> {
    ids: BTreeMap<K, usize>,
    graph: BehaviorGraph,
    limits: Limits,
    count: usize,
}

impl<K: Ord> Collector<K> {
    #[doc(hidden)]
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self {
            ids: BTreeMap::new(),
            graph: BehaviorGraph {
                states: vec![],
                edges: vec![],
                concrete: vec![],
                roots: vec![],
            },
            limits,
            count: 0,
        }
    }

    #[doc(hidden)]
    #[must_use]
    pub fn graph(&self) -> &BehaviorGraph {
        &self.graph
    }

    #[doc(hidden)]
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.limits
    }

    #[doc(hidden)]
    pub fn allow_emitted(&self, n: u64, ordinal: Option<u64>) -> Result<(), Verdict> {
        self.allow_generated(n)?;
        if ordinal.is_some_and(|ordinal| ordinal >= self.limits.successors_per_unit) {
            Err(limit("successors per source (scratch admission)"))
        } else {
            Ok(())
        }
    }

    #[doc(hidden)]
    pub fn state(&mut self, key: K, vals: StateVals, id: Option<u64>) -> Result<usize, Verdict> {
        if let Some(id) = id {
            let id = usize::try_from(id).map_err(|_| bug("state id exceeds address space"))?;
            if id != self.graph.states.len() || self.ids.contains_key(&key) {
                return Err(bug("graph discovery ids differ from trace log"));
            }
            if id >= self.limits.states {
                return Err(limit("states"));
            }
            self.ids.insert(key, id);
            self.graph.states.push(vals);
            self.graph.edges.push(vec![]);
            self.graph.concrete.push(vec![]);
            Ok(id)
        } else {
            self.ids
                .get(&key)
                .copied()
                .ok_or_else(|| bug("seen graph state has no discovery id"))
        }
    }

    #[doc(hidden)]
    pub fn edge(&mut self, from: u64, edge: Edge) -> Result<(), Verdict> {
        if self.count >= self.limits.edges {
            return Err(limit("edges"));
        }
        let from = usize::try_from(from).map_err(|_| bug("edge source exceeds address space"))?;
        let row = self
            .graph
            .edges
            .get_mut(from)
            .ok_or_else(|| bug("edge source was not discovered"))?;
        row.push(edge);
        self.count += 1;
        Ok(())
    }

    /// Derive per-source speculative retention quotas independent of worker
    /// width. Reserve every implicit stutter before starting the worker pool.
    #[doc(hidden)]
    pub fn quotas(&self, sources: usize, generated: u64) -> Result<(usize, u64), Verdict> {
        let edges = self
            .limits
            .edges
            .checked_sub(self.count)
            .and_then(|n| n.checked_sub(sources))
            .ok_or_else(|| limit("implicit stutters"))?;
        let sources_u64 = u64::try_from(sources).map_err(|_| limit("source count"))?;
        let remaining = self
            .limits
            .generated
            .checked_sub(generated)
            .ok_or_else(|| limit("generated states"))?;
        Ok((edges / sources, remaining / sources_u64))
    }

    #[doc(hidden)]
    pub fn allow_generated(&self, n: u64) -> Result<(), Verdict> {
        if n > self.limits.generated {
            Err(limit("generated states"))
        } else {
            Ok(())
        }
    }

    #[doc(hidden)]
    pub fn record(
        &mut self,
        key: K,
        vals: StateVals,
        id: Option<u64>,
        parent: Option<u64>,
        succ: &Successor<'_>,
    ) -> Result<(), Verdict> {
        self.record_fields(key, vals, id, parent, succ.ordinal, succ.action.label())
    }

    #[doc(hidden)]
    pub fn record_fields(
        &mut self,
        key: K,
        vals: StateVals,
        id: Option<u64>,
        parent: Option<u64>,
        ordinal: u64,
        label: &str,
    ) -> Result<(), Verdict> {
        let concrete = vals.clone();
        let target = self.state(key, vals, id)?;
        if let Some(from) = parent {
            self.edge(
                from,
                Edge {
                    to: target,
                    ordinal: Some(ordinal),
                    label: Some(label.to_owned()),
                },
            )?;
            // edge() charges the retained-entry bound before this clone is
            // retained. The original source value survives identity deduplication.
            let from = usize::try_from(from).map_err(|_| bug("source exceeds address space"))?;
            let row = self
                .graph
                .concrete
                .get_mut(from)
                .ok_or_else(|| bug("concrete edge source was not discovered"))?;
            row.push(ConcreteSuccessor {
                state: concrete,
                ordinal,
                label: label.to_owned(),
            });
        } else {
            self.root(target);
        }
        Ok(())
    }

    #[doc(hidden)]
    pub fn stutter(&mut self, from: u64) -> Result<(), Verdict> {
        let to = usize::try_from(from).map_err(|_| bug("stutter id exceeds address space"))?;
        self.edge(
            from,
            Edge {
                to,
                ordinal: None,
                label: None,
            },
        )
    }

    #[doc(hidden)]
    pub fn root(&mut self, id: usize) {
        if let Err(at) = self.graph.roots.binary_search(&id) {
            self.graph.roots.insert(at, id);
        }
    }

    #[doc(hidden)]
    #[must_use]
    pub fn finish(self) -> BehaviorGraph {
        self.graph
    }
}

/// A behavior graph built by a producer outside this crate, such as the
/// execution core: the same collector, limits and messages as capture
/// through the shared safety engine, and the same completion checks.
///
/// The producer reports, in its commit order, each accepted state inside the
/// model ([`Self::record`]) and each fully expanded source
/// ([`Self::stutter`]), as the shared engine does. States are identified by
/// a caller key; equal keys are one vertex. Before the search, the producer
/// applies [`refusal`].
///
/// ```
/// use dive_runtime::capture::{GraphBuilder, Limits};
/// use dive_eval::next::StateVals;
/// let mut graph = GraphBuilder::new(Limits::default());
/// let s: StateVals = vec![Some(dive_value::Value::Bool(true))].into();
/// graph.record(7, s.clone(), Some(0), None, 0, "Init")?;
/// graph.record(7, s, None, Some(0), 0, "Next")?;
/// graph.stutter(0)?;
/// assert_eq!(graph.graph().edges[0].len(), 2);
/// assert_eq!(graph.graph().roots, [0]);
/// # Ok::<(), dive_runtime::Verdict>(())
/// ```
#[derive(Debug)]
pub struct GraphBuilder {
    collector: Collector<u64>,
}

impl GraphBuilder {
    /// An empty graph with the given entry limits.
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self {
            collector: Collector::new(limits),
        }
    }

    /// Admits the `generated`-th generated state, emitted at `ordinal` of its
    /// source (`None` for an initial state), before its checks.
    ///
    /// # Errors
    /// The capture's generated-state or per-source resource limit.
    pub fn allow_emitted(&self, generated: u64, ordinal: Option<u64>) -> Result<(), Verdict> {
        self.collector.allow_emitted(generated, ordinal)
    }

    /// Records an accepted state inside the model with key `key` and values
    /// `state`. `id` is its new discovery index when it is new, `None` when it
    /// was seen. `parent` is the expanded source (`None` for an initial
    /// state), `ordinal` its emission index there and `label` the action's
    /// label.
    ///
    /// # Errors
    /// A capture resource limit, or an id that is not the next discovery
    /// index (an internal error).
    pub fn record(
        &mut self,
        key: u64,
        state: StateVals,
        id: Option<u64>,
        parent: Option<u64>,
        ordinal: u64,
        label: &str,
    ) -> Result<(), Verdict> {
        self.collector
            .record_fields(key, state, id, parent, ordinal, label)
    }

    /// The implicit stutter of the fully expanded source `from`.
    ///
    /// # Errors
    /// The capture's edge limit.
    pub fn stutter(&mut self, from: u64) -> Result<(), Verdict> {
        self.collector.stutter(from)
    }

    /// The graph so far.
    #[must_use]
    pub fn graph(&self) -> &BehaviorGraph {
        self.collector.graph()
    }

    /// The completed exploration: `safety` is the producer's successful
    /// safety result, with its statistics.
    ///
    /// # Errors
    /// The original non-success safety verdict, missing statistics, or a graph whose shape disagrees with them
    /// (internal errors), or a capture entry limit.
    pub fn complete(self, safety: CheckResult, options: CheckOptions) -> Result<Complete, Verdict> {
        if safety.verdict != Verdict::Success {
            return Err(safety.verdict);
        }
        let limits = self.collector.limits();
        let graph = self.collector.finish();
        let Some(stats) = safety.stats else {
            return Err(bug("completed exploration did not return statistics"));
        };
        let completion = GraphCompletion::finalize(&graph, stats, limits)?;
        Ok(Complete::from_producer(
            graph, safety, options, stats, completion,
        ))
    }

    /// The exploration stopped after the fully committed `level`, whose
    /// frontier is not exhausted.
    ///
    /// # Errors
    /// The original non-success safety verdict, missing statistics or an
    /// exhausted frontier (internal errors). Successful unexhausted prefixes
    /// remain incomplete and cannot establish a holding temporal verdict.
    pub fn prefix(
        self,
        level: u64,
        safety: CheckResult,
        options: CheckOptions,
    ) -> Result<Prefix, Verdict> {
        if safety.verdict != Verdict::Success {
            return Err(safety.verdict);
        }
        let graph = self.collector.finish();
        let Some(stats) = safety.stats else {
            return Err(bug("prefix did not return statistics"));
        };
        if stats.left_on_queue == 0 {
            return Err(bug("prefix has exhausted frontier"));
        }
        Ok(Prefix::from_producer(graph, safety, options, stats, level))
    }
}

#[doc(hidden)]
#[must_use]
pub fn bug(s: &str) -> Verdict {
    Verdict::InternalError {
        message: format!("graph capture: {s}"),
    }
}
#[doc(hidden)]
#[must_use]
pub fn limit(s: &str) -> Verdict {
    Verdict::ResourceLimit {
        message: format!("behavior graph capture {s}"),
    }
}

/// Whether only runtime-name scheduling blocks a parallel producer.
///
/// This grants no producer or evaluation authority: a native caller must prove
/// its actual fixed name domains separately. Reference pool refusal is unchanged.
/// All source/configured/captured effects retain the conservative shared check.
#[must_use]
pub fn runtime_names_only(model: &Model) -> bool {
    !model.sequential.is_empty()
        && model.sequential_names_only
        && !crate::admission::effectful(model)
}

/// Whether `model`'s effects or runtime names keep its capture off the
/// concrete pool: a capture runs inline with one worker, in the order the
/// one-worker search evaluates, or [`refusal`] refuses the parallel one.
#[must_use]
pub fn pool_sequential(model: &Model) -> bool {
    !model.sequential.is_empty() || crate::admission::effectful(model)
}

/// Why graph capture refuses `model` under `opts` before any search, or
/// `None`: the admission checks of the shared capture entry points, in their
/// order, with their messages. `parallel` selects the concrete-pool checks.
/// A producer outside this crate ([`GraphBuilder`]) applies the same checks,
/// so that it refuses exactly what capture refuses.
#[must_use]
pub fn refusal(model: &Model, opts: &CheckOptions, parallel: bool) -> Option<String> {
    refusal_with(model, opts, parallel, false)
}

/// [`refusal`], admitting a `VIEW` when `certified_view`: the producer then
/// certifies the quotient itself before any temporal result
/// (`dive_liveness::view`).
#[must_use]
pub fn refusal_with(
    model: &Model,
    opts: &CheckOptions,
    parallel: bool,
    certified_view: bool,
) -> Option<String> {
    if opts.candidate_memory_bytes.is_some() || opts.candidate_directory.is_some() {
        return Some("candidate spill with behavior graph capture is not implemented".into());
    }
    if opts.frontier_memory_bytes.is_some() {
        return Some("frontier spill with behavior graph capture is not yet certified".into());
    }
    if opts.predecessor_memory_bytes.is_some() || opts.predecessor_directory.is_some() {
        return Some("predecessor spill with behavior graph capture is not implemented".into());
    }
    if parallel
        && model
            .evaluator
            .validate_model_context(&model.ir, &model.names)
            .is_err()
    {
        return Some("concrete pool capture foreign IR or name table".into());
    }
    if model.evaluator.options() != &opts.eval {
        return Some("graph capture evaluator profile mismatch".into());
    }
    if model.symmetry.is_some() && model.symmetry_liveness().requested() != opts.symmetry_liveness {
        return Some("graph capture symmetry-liveness policy mismatch".into());
    }
    if model.view.is_some() && !certified_view {
        return Some(
            "graph capture with VIEW requires quotient edge and closing-state evidence".into(),
        );
    }
    if model.symmetry_reduction.is_some()
        || (model.symmetry.is_some() && !model.unreduced_symmetry_liveness())
    {
        if !model.symmetry_liveness().genuine_temporal() {
            return Some(
                "graph capture with SYMMETRY needs a genuine temporal unreduced policy".into(),
            );
        }
        return Some(match opts.symmetry_liveness {
            dive_model::SymmetryLiveness::Refuse => {
                "SYMMETRY with liveness explicitly refused".into()
            }
            dive_model::SymmetryLiveness::Tlc => {
                "TLC quotient liveness with SYMMETRY is not implemented".into()
            }
            dive_model::SymmetryLiveness::Unreduced => {
                "graph capture with active or inconsistent SYMMETRY".into()
            }
        });
    }
    match engine::bound_configured_random(model) {
        Ok(true) => {
            return Some("graph capture with configured native random replacements".into());
        }
        Err(error) => return Some(format!("graph capture invalid native authority: {error}")),
        Ok(false) => {}
    }
    if engine::uses_random_after_startup(model) {
        return Some("graph capture with random operators".into());
    }
    if let Some(s) = model.stateful_checking() {
        return Some(format!("graph capture with stateful checking: {s}"));
    }
    if let Some(u) = model
        .unsupported
        .iter()
        .find(|u| u.kind != UnsupportedKind::TemporalProperty)
    {
        return Some(u.feature.clone());
    }
    if parallel && pool_sequential(model) {
        return Some("concrete pool capture with effects or runtime names".into());
    }
    None
}

#[cfg(test)]
#[allow(clippy::panic, reason = "controlled internal thread failure")]
mod evidence_controls {
    use super::{BehaviorGraph, Edge, GraphCompletion, Limits};
    use crate::Stats;
    #[test]
    fn completed_graph_requires_actual_rows_roots_stutters_and_statistics() {
        let graph = BehaviorGraph {
            states: vec![Vec::new().into()],
            edges: vec![vec![Edge {
                to: 0,
                ordinal: None,
                label: None,
            }]],
            concrete: vec![vec![]],
            roots: vec![0],
        };
        let stats = Stats {
            generated: 1,
            distinct: 1,
            initial_generated: 1,
            depth: 1,
            left_on_queue: 0,
        };
        let limits = Limits::default();
        assert!(GraphCompletion::finalize(&graph, stats, limits).is_ok());
        for edit in 0..7 {
            let mut bad = graph.clone();
            match edit {
                0 => bad.edges.clear(),
                1 => bad.edges[0].clear(),
                2 => bad.edges[0][0].to = 1,
                3 => bad.concrete.clear(),
                4 => bad.roots.clear(),
                5 => bad.roots.push(0),
                _ => bad.roots[0] = 1,
            }
            assert!(GraphCompletion::finalize(&bad, stats, limits).is_err());
        }
        for stats in [
            Stats {
                distinct: 2,
                ..stats
            },
            Stats {
                left_on_queue: 1,
                ..stats
            },
        ] {
            assert!(GraphCompletion::finalize(&graph, stats, limits).is_err());
        }
        assert!(GraphCompletion::finalize(&graph, stats, Limits { edges: 0, ..limits }).is_err());
        let empty = BehaviorGraph {
            states: vec![],
            edges: vec![],
            concrete: vec![],
            roots: vec![],
        };
        assert!(GraphCompletion::finalize(&empty, Stats::default(), limits).is_ok());
    }
}
