//! `dive-explore`: breadth-first exploration over a compiled
//! [`dive_core::Plan`]. With several
//! workers, each level is expanded in parallel and committed in order
//! (`parallel.rs`), so every result is the one-worker result.
//!
//! The loop follows TLC's `ModelChecker` with one worker:
//!
//! - every emitted state counts as generated, before any check;
//! - an initial state, or a successor, that is not completely specified is
//!   an error;
//! - constraints are evaluated before the seen check; a state outside the
//!   model is not inserted, but its invariants are still checked if it was
//!   not seen;
//! - invariants are checked only for new states;
//! - a state with no successors at all is a deadlock when deadlock is
//!   checked.
//!
//! Successors are probed against the seen set with an incremental hash
//! computed from the transient buffer, and only new states are interned.
//! Invariant and constraint conjuncts whose read set does not meet the
//! variables a step changed are skipped: the parent satisfied them.
//!
//! # Example
//!
//! The counts of a run are reported in [`Outcome::stats`]; see
//! `tests/golden.rs` for complete runs from TLA+ sources.
#![forbid(unsafe_code)]

mod candidate;
pub mod checkpoint;
pub mod distributed;
pub mod ending;
#[cfg(test)]
mod exact_identity_tests;
mod fingerprint_shard;
pub mod graph;
mod graph_schedule;
mod initial;
mod parallel;
mod reclaim;
mod resident;
pub mod sample;
pub mod storage;

/// Selection bounds and reported work for exact cold initial roots.
pub mod initial_roots;
mod storage_owned;
pub mod trace;

use std::sync::Arc;
use std::time::{Duration, Instant};

use dive_core::handle::{K_STATE, fin, state_term};
use dive_core::memo::{Memo, SiteStats};
use dive_core::plan::{Check, Code};
use dive_core::store::{StoreMemory, StoreStats};
use dive_core::{Error, ErrorKind, Handle, Machine, Opts, Plan, Sink, Store};
use dive_store::predecessor::PredecessorLog;
use dive_store::trace::StateId;

use fingerprint_shard::FingerprintShard;

pub use ending::{Failure, Replayed, Site};
pub use trace::TraceState;

/// How a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The state space was exhausted with no violation.
    Success,
    /// An invariant was violated.
    InvariantViolated {
        /// The invariant's name.
        property: String,
        /// Whether the violating state is initial.
        initial: bool,
    },
    /// A reachable state has no successors.
    Deadlock,
    /// Initial states were retained, but no next-state action was defined
    /// (TLC's `TLC_STATES_AND_NO_NEXT_ACTION`, rather than a deadlock).
    NoNextAction,
    /// An implied initial predicate of a `PROPERTY` is false on an initial
    /// state.
    PropertyViolatedInitially {
        /// The property's name.
        property: String,
    },
    /// An implied action `[A]_v` of a `PROPERTY` is false on a step.
    ActionPropertyViolated {
        /// The property's name.
        property: String,
    },
    /// An evaluation error, or a state that is not completely specified,
    /// ended the search: [`Outcome::failure`] says where.
    Failed,
    /// A construct, size or error Core does not handle.
    Unsupported {
        /// What it was.
        feature: String,
    },
    /// The caller's poll stopped the search.
    Budget,
    /// The caller's poll stopped counterexample reconstruction.
    TraceBudget,
    /// The next new state would exceed a state or depth limit.
    Admission {
        /// Which limit.
        limit: Limit,
        /// Its value.
        max: u64,
        /// The admission that was prevented: the distinct count or the depth
        /// the state would have had.
        observed: u64,
    },
    /// The graph sink ended the search ([`graph::GraphSink`]); it keeps the
    /// reason.
    GraphStop,
    /// The graph sink stopped the search after a completed level, whose
    /// frontier is not exhausted.
    PrefixStop {
        /// The completed level (the initial states are level 1).
        level: u64,
    },
    /// A requested completed-level pause; never a model verdict.
    CheckpointPaused {
        /// Next unexpanded source level.
        next_level: u64,
    },
    /// A checkpoint transaction failed without proving a model result.
    CheckpointError {
        /// The explicit structural, ownership or admission failure.
        message: String,
    },
    /// A bug in the core.
    Internal {
        /// What happened.
        message: String,
    },
}

impl Verdict {
    /// The kebab-case name of how the search ended, in the JSON report.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        match self {
            Self::Success => "success",
            Self::InvariantViolated { .. } => "invariant-violation",
            Self::Deadlock => "deadlock",
            Self::NoNextAction => "no-next-action",
            Self::PropertyViolatedInitially { .. } => "property-violation",
            Self::ActionPropertyViolated { .. } => "action-property-violation",
            Self::Failed => "evaluation-error",
            Self::Unsupported { .. } => "unsupported",
            Self::Budget | Self::TraceBudget => "stopped",
            Self::Admission { .. } => "resource-limit",
            Self::GraphStop => "graph-stop",
            Self::PrefixStop { .. } => "prefix-stop",
            Self::CheckpointPaused { .. } => "checkpoint-paused",
            Self::CheckpointError { .. } => "checkpoint-error",
            Self::Internal { .. } => "internal-error",
        }
    }

    /// The violated property, where there is one.
    #[must_use]
    pub fn property(&self) -> Option<&str> {
        match self {
            Self::InvariantViolated { property, .. }
            | Self::PropertyViolatedInitially { property }
            | Self::ActionPropertyViolated { property } => Some(property),
            _ => None,
        }
    }
}

/// How the search ended, in words.
impl std::fmt::Display for Verdict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Success => f.write_str("no error has been found"),
            Self::InvariantViolated { property, .. } => {
                write!(f, "invariant {property} is violated")
            }
            Self::Deadlock => f.write_str("deadlock reached"),
            Self::NoNextAction => f.write_str("there is no next-state action"),
            Self::PropertyViolatedInitially { property } => {
                write!(f, "property {property} is violated by an initial state")
            }
            Self::ActionPropertyViolated { property } => {
                write!(f, "action property {property} is violated")
            }
            Self::Failed => f.write_str("an evaluation error or an incomplete state"),
            Self::Unsupported { feature } => f.write_str(feature),
            Self::Budget => f.write_str("a run limit was reached"),
            Self::TraceBudget => {
                f.write_str("a run limit was reached while building the counterexample")
            }
            Self::Admission { max, .. } => write!(f, "the limit of {max} was reached"),
            Self::GraphStop => f.write_str("the behavior graph could not be kept"),
            Self::PrefixStop { level } => write!(f, "stopped after level {level}"),
            Self::CheckpointPaused { next_level } => write!(f, "paused before level {next_level}"),
            Self::CheckpointError { message } | Self::Internal { message } => f.write_str(message),
        }
    }
}

/// An admission limit (`--max-states`, `--max-depth`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// Distinct states inside the model.
    States,
    /// Breadth-first depth (initial states have depth one).
    Depth,
}

/// TLC's statistics.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// States generated (emitted), initial ones included.
    pub generated: u64,
    /// Distinct states found.
    pub distinct: u64,
    /// The number of BFS levels reached (initial states are level 1). At a
    /// stop it is the deepest level admitted before the stop, which depends on
    /// expansion order like the other counts; it is not the counterexample's
    /// length.
    pub depth: u64,
    /// States left on the queue when the run ended.
    pub left_on_queue: u64,
    /// Initial states generated.
    pub initial_generated: u64,
}

/// Counts collected while expanding the representatives of one exact safety search.
#[derive(Clone, Debug, Default)]
pub struct OrbitCensus {
    /// Number of expanded representatives by orbit size.
    pub sizes: std::collections::BTreeMap<u64, u64>,
    /// Orbit-weighted successor occurrences, excluding the initial generator.
    pub successors: u128,
}

/// Strategy metrics.
#[derive(Clone, Debug, Default)]
pub struct Metrics {
    /// Optional symmetry measurement, or why this search could not compute it.
    pub orbit_census: Option<Result<OrbitCensus, String>>,
    /// Worker width used for ordinary safety with ordered diagnostic replay.
    pub ordered_print_workers: Option<usize>,
    /// Worker count that established the ordered initial rows, or zero for normal Init.
    pub initial_workers: usize,
    /// Highest local expansion width available to a parallel wave.
    pub max_wave_workers: usize,
    /// Whether a local expansion wave had to run unstarted worker jobs inline.
    pub wave_thread_shortage: bool,
    /// Number of retained initial roots when a cheap temporal capture stayed inline.
    pub inline_graph_roots: Option<u64>,
    /// Selection and work by cold initial root, when diversification is requested.
    pub initial_roots: Option<initial_roots::Usage>,
    /// Authenticated remote work facts when distributed safety was requested.
    pub distributed: Option<distributed::Usage>,
    /// Actual opt-in native safety storage facts, not whole-process memory.
    pub storage: storage::Usage,
    /// Original split slots in complete logical source schedules.
    pub action_slots: u64,
    /// Slots remaining after source-guard selection, including fallback.
    pub action_candidates: u64,
    /// Indexed split slots and distinct source projections.
    pub action_index_shape: Option<(usize, usize)>,
    /// Successors discarded as seen before any interning.
    pub discarded_before_intern: u64,
    /// Successors probed against the seen set.
    pub probed: u64,
    /// Invariant and constraint conjunct evaluations needed.
    pub conjuncts_total: u64,
    /// Of those, skipped by the parent-delta rule.
    pub conjuncts_skipped: u64,
    /// Store intern statistics at the end.
    pub store: StoreStats,
    /// Known store storage before explorer workers are dropped; this is a
    /// lower-bound component snapshot, not process RSS or peak memory.
    pub store_memory: StoreMemory,
    /// Memo statistics per site, with the site names.
    pub memo: Vec<(String, SiteStats)>,
    /// The largest arena epoch: nodes, pool handles.
    pub arena_peak: (usize, usize),
    /// Thunks forced and thunk reads answered from cache.
    pub thunks: (u64, u64),
    /// Wall time spent exploring (after compilation).
    pub explore_time: Duration,
    /// With several workers: wall time in the parallel expand phase, and in
    /// the sequential commit phase (`parallel.rs`).
    pub expand_time: Duration,
    /// See [`Metrics::expand_time`].
    pub commit_time: Duration,
}

/// The result of a run.
#[derive(Clone, Debug)]
pub struct Outcome {
    /// How it ended.
    pub verdict: Verdict,
    /// TLC's statistics.
    pub stats: Stats,
    /// Strategy metrics.
    pub metrics: Metrics,
    /// Warnings 2143 (variable, `UNCHANGED` site as an `ExprId` index), once each, in the
    /// order raised.
    pub warnings: Vec<(u16, u32)>,
    /// The counterexample of a violation, deadlock or failure, initial
    /// state first, rebuilt by replay; `Err` when the replay failed (a core
    /// bug). After a failure in a check, the last state is the one checked.
    pub trace: Option<Result<Vec<TraceState>, String>>,
    /// What the random operators drew while the last state of a deadlock
    /// was expanded, one list per action of `Next` in call order: hints for
    /// the independent validator, as [`TraceState::draws`] are. Empty when
    /// nothing was drawn.
    pub ending_draws: Vec<Vec<Handle>>,
    /// Where the search failed ([`Verdict::Failed`]).
    pub failure: Option<Failure>,
    /// Which check failed, as its index in the plan's invariants, implied
    /// initial predicates or implied actions (the list the verdict is about).
    pub violated: Option<usize>,
    /// Whether the run stopped while generating the initial states.
    pub in_init: bool,
    /// Whether the run expanded a level after `Init`.
    pub expanded: bool,
    /// What TLC's call-stack replay changed after an invariant failed to
    /// evaluate on a new successor.
    pub replayed: Option<Replayed>,
    /// The sampled expanded states ([`Config::sample`]), as persistent
    /// handles and their actual source evaluation levels.
    pub sampled: Vec<sample::SampledState>,
    /// What `Print` and `PrintT` printed during the search, in TLC's order
    /// (ordinary parallel safety re-evaluates demanded prints in commit order).
    pub printed: Vec<String>,
}

/// Run settings.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Strategy switches.
    pub opts: Opts,
    /// At most this many distinct states (`--max-states`).
    pub max_states: Option<u64>,
    /// At most this depth (`--max-depth`).
    pub max_depth: Option<u64>,
    /// Worker threads. Every observable result is the one-worker result.
    pub workers: usize,
    /// TLC's warning switch (`-nowarning` turns it off): it also selects
    /// the all-assigned shortcut for successors (`05` §5).
    pub warn: bool,
    /// Keep a sample of the expanded states ([`Outcome::sampled`]).
    pub sample: Option<sample::Sample>,
}

/// A set of 64-bit state keys (open addressing, linear probing).
#[derive(Debug)]
pub struct Seen {
    /// Workers may evaluate an already committed disk key before the ordered lookup.
    speculative_disk: bool,
    shards: Vec<FingerprintShard>,
    len: usize,
    exact: Option<storage::Exact>,
    /// Test-only key override ([`storage::Storage::collide_keys`]).
    #[cfg(test)]
    collide_keys: Option<u64>,
}

impl Default for Seen {
    fn default() -> Self {
        Self {
            shards: (0..256).map(|_| FingerprintShard::new(256)).collect(),
            len: 0,
            speculative_disk: false,
            exact: None,
            #[cfg(test)]
            collide_keys: None,
        }
    }
}

impl Seen {
    fn with_detached_exact(exact: bool, detached: bool) -> Self {
        Self {
            exact: exact.then(|| {
                if detached {
                    storage::Exact::detached()
                } else {
                    storage::Exact::default()
                }
            }),
            ..Self::default()
        }
    }

    fn empty_like(&self) -> Self {
        Self {
            #[cfg(test)]
            collide_keys: self.collide_keys,
            ..Self::with_detached_exact(
                self.exact.is_some(),
                self.exact.as_ref().is_some_and(storage::Exact::is_detached),
            )
        }
    }

    /// The key a state identity is looked up under. Outside dive-explore's
    /// own tests this is `key` itself.
    #[cfg(test)]
    fn key(&self, key: u64) -> u64 {
        self.collide_keys.unwrap_or(key)
    }

    /// The key a state identity is looked up under. Outside dive-explore's
    /// own tests this is `key` itself.
    #[cfg(not(test))]
    #[inline]
    #[allow(clippy::unused_self, reason = "the test build reads a key override")]
    const fn key(&self, key: u64) -> u64 {
        key
    }

    fn contains_row(
        &self,
        key: u64,
        row: &[Handle],
        heap: &dive_core::Heap,
        poll: &(dyn Fn() -> bool + Sync),
    ) -> Result<bool, Error> {
        self.exact.as_ref().map_or_else(
            || Ok(self.contains(key)),
            |exact| exact.contains_controlled(key, row, heap, poll),
        )
    }

    /// Inserts a state; an exact set records `id` as its discovery id.
    fn insert_row(
        &mut self,
        key: u64,
        row: &[Handle],
        heap: &dive_core::Heap,
        id: u64,
        poll: &(dyn Fn() -> bool + Sync),
    ) -> Result<storage::Inserted, Error> {
        if let Some(exact) = &mut self.exact {
            exact.insert_controlled(key, row, heap, id, poll)
        } else if self.insert(key) {
            Ok(storage::Inserted::New)
        } else {
            Ok(storage::Inserted::Seen(None))
        }
    }

    fn fix(k: u64) -> u64 {
        if k == 0 { 1 } else { k }
    }

    /// Whether `k` is present.
    #[must_use]
    pub fn contains(&self, k: u64) -> bool {
        let k = Self::fix(k);
        self.shards[(k >> 56) as usize].contains(k)
    }

    /// Inserts `k`; returns whether it was new.
    pub fn insert(&mut self, k: u64) -> bool {
        let k = Self::fix(k);
        let inserted = self.shards[(k >> 56) as usize].insert(k);
        self.len += usize::from(inserted);
        inserted
    }

    /// The number of keys.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether no key is present.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// The state key of `m.s1`: with a `VIEW`, the key of its value; under
/// `SYMMETRY`, the key of its canonical image (`dive_core::symmetry`).
///
/// # Errors
/// The VIEW's evaluation error (kind `Eval`), or a VIEW value the core
/// cannot key (unsupported).
fn state_identity(
    m: &mut Machine,
    plan: &Plan,
    identity: Option<&mut Vec<Handle>>,
) -> Result<u64, Error> {
    if let Some(view) = &plan.view {
        return view_key(m, plan, view, identity);
    }
    let image;
    let state: &[Handle] = match &plan.symmetry {
        Some(sym) => {
            let mut out = Vec::with_capacity(m.s1.len());
            let s1 = m.s1.clone();
            // The current state is usually the successor's predecessor.
            sym.canonical_from(&mut m.heap, &s1, &m.s0, &mut out)?;
            image = out;
            &image
        }
        None => &m.s1,
    };
    let mut sum = 0u64;
    for (i, &h) in state.iter().enumerate() {
        sum = sum.wrapping_add(state_term(i, m.heap.hash(h)));
    }
    if let Some(identity) = identity {
        capture_reserve(identity, state.len())?;
        if m.heap.is_speculative() {
            identity.extend(m.heap.close_identity_row_local(state)?);
        } else {
            for &handle in state {
                identity.push(m.heap.intern(handle)?);
            }
        }
    }
    Ok(fin(K_STATE, state.len() as u64, sum))
}

/// The key of the `VIEW`'s value on `m.s1`. TLC normalizes the state's
/// variables before it evaluates the VIEW (`TLCStateMut.fingerPrint`); the
/// core interns them, and refuses a state holding an infinite set, whose
/// normalization it does not reproduce. The value is interned too and must
/// hold no infinite set, which TLC fails to fingerprint (refused here
/// rather than reported).
fn view_key(
    m: &mut Machine,
    plan: &Plan,
    view: &Check,
    identity: Option<&mut Vec<Handle>>,
) -> Result<u64, Error> {
    let Some(conj) = view.conjuncts.first() else {
        return Err(Error::internal("a VIEW without its expression"));
    };
    if !fingerprintable(m, true)? {
        return Err(Error::unsupported(
            "a VIEW over a state holding an infinite or lazily represented set (core)",
        ));
    }
    if let Some(symmetry) = &plan.symmetry {
        m.settle_view(&plan.code, view, symmetry)?;
    }
    // Under SYMMETRY, TLC evaluates the VIEW on the canonical image
    // (`TLCStateMut.fingerPrint`).
    let image = match &plan.symmetry {
        Some(sym) => {
            let mut out = Vec::with_capacity(m.s1.len());
            let s1 = m.s1.clone();
            // The current state is usually the successor's predecessor.
            sym.canonical_from(&mut m.heap, &s1, &m.s0, &mut out)?;
            Some(out)
        }
        None => None,
    };
    // The VIEW reads the image, or the state itself, as its current state.
    let saved = if let Some(image) = image {
        Some(std::mem::replace(&mut m.s0, image))
    } else {
        std::mem::swap(&mut m.s0, &mut m.s1);
        None
    };
    let old = m.enter(view.frame);
    let r = m.eval_norm(&plan.code, conj.p);
    m.leave(old);
    if let Some(s0) = saved {
        m.s0 = s0;
    } else {
        std::mem::swap(&mut m.s0, &mut m.s1);
    }
    let v = m.heap.state_identity(r?)?;
    if !closed_fingerprintable(&m.heap, v) {
        return Err(Error::unsupported(
            "a VIEW value holding an infinite or lazily represented set (core)",
        ));
    }
    if let Some(identity) = identity {
        capture_reserve(identity, 1)?;
        identity.push(v);
    }
    Ok(fin(K_STATE, 1, state_term(0, m.heap.hash(v))))
}

// Capture-only provisional/frontier buffers use checked, fallible growth.
// The ordinary safety route does not call this helper or retain extra rows.
pub(crate) fn capture_reserve<T>(values: &mut Vec<T>, additional: usize) -> Result<(), Error> {
    values
        .len()
        .checked_add(additional)
        .and_then(|n| n.checked_mul(std::mem::size_of::<T>()))
        .ok_or_else(|| Error::unsupported("capture buffer address space"))?;
    values
        .try_reserve(additional)
        .map_err(|_| Error::unsupported("capture buffer allocation"))
}

pub(crate) fn capture_copy(values: &[Handle]) -> Result<Vec<Handle>, Error> {
    let mut copy = Vec::new();
    capture_reserve(&mut copy, values.len())?;
    copy.extend_from_slice(values);
    Ok(copy)
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "initial phase, cut handoff, expansion and candidate admission are independent facts"
)]
struct Explorer<'p> {
    action_index: Option<dive_core::BoundActionIndex>,
    plan: &'p Plan,
    /// The behavior graph's sink, when a temporal check needs it.
    graph: Option<&'p mut dyn graph::GraphSink>,
    stats: Stats,
    metrics: Metrics,
    seen: Seen,
    disk: Option<storage::Disk>,
    checkpoint: Option<&'p mut checkpoint::Session>,
    distributed: Option<&'p distributed::Coordinator>,
    packed: Option<Vec<dive_core::packed_rows::Block>>,
    next: Vec<Handle>,
    /// Opt-in encoded current/next queues tied to this live Store.
    frontier: Option<storage::Frontiers>,
    candidates: Option<candidate::Account>,
    candidate_storage: storage::Storage,
    /// Capture-only first-discovered representations, parallel to `next`.
    /// Canonical frontier identities remain separate for logs and Step.new.
    next_originals: Vec<Handle>,
    emitted: u64,
    initial: bool,
    initial_cut: bool,
    initial_roots: Option<initial_roots::Selector>,
    /// Variables the current step changed (bit per variable); all ones for
    /// initial states.
    changed: u64,
    /// The BFS level of the states being emitted (initial states are 1).
    level: u64,
    /// Whether this run expanded a level after `Init`, the only phase that
    /// runs more than one worker.
    expanded: bool,
    opts: Opts,
    stop: Option<Verdict>,
    /// [`Outcome::violated`] of `stop`.
    violated: Option<usize>,
    /// The index of the action being run (`None` for initial predicates).
    action: Option<usize>,
    /// Actual Init action currently generating a candidate.
    init_action: Option<usize>,
    /// Parent pointers and ordinals of every enqueued state.
    log: PredecessorLog,
    /// The log ids of the states in `next`, in order.
    next_ids: Vec<StateId>,
    /// Ordinary resident admissions have contiguous predecessor IDs at each level.
    next_span: resident::IdSpan,
    /// The log id of the state being expanded.
    cur_id: Option<StateId>,
    /// The discovery id an in-memory exact seen set recorded for the last
    /// new state, until the state is logged with exactly that id.
    predicted: Option<StateId>,
    /// How the trace of a stop ends: the state to replay up to, and the
    /// last state when it is not a logged one.
    end: Option<End>,
    /// Whether the state being checked passed the constraints.
    in_model: bool,
    /// `emitted` when the current action started.
    action_start: u64,
    /// The failure that stopped the search.
    failure: Option<Failure>,
    /// Whether the budget has run out (polled once per expanded state and
    /// per initial state).
    poll: &'p (dyn Fn() -> bool + Sync),
    max_states: Option<u64>,
    max_depth: Option<u64>,
    /// Warnings in the order raised, when levels run in parallel (each
    /// worker's machine keeps its own).
    warnings: Vec<(u16, u32)>,
}

/// How an accepted state inside the model reaches the graph sink.
#[derive(Clone, Copy, Debug)]
enum Recorded {
    /// New: the last state enqueued.
    New,
    /// Already seen: its discovery id when the seen set retains ids.
    Seen(Option<StateId>),
}

/// The end of a counterexample, recorded at the stop.
struct End {
    /// The last logged state of the behavior (`None`: an initial state).
    upto: Option<StateId>,
    /// The final state, when it is not logged: the violating successor,
    /// with the action that emitted it.
    last: Option<(Option<usize>, Vec<Handle>)>,
    /// The canonical frontier identities of `upto`, not the original views
    /// used to evaluate a captured source; replay must reproduce them.
    expect: Vec<Handle>,
}

enum Probe {
    /// Already present: its discovery id when the seen set retains ids.
    Seen(Option<StateId>),
    New,
}

impl Explorer<'_> {
    fn seen_contains(
        &mut self,
        key: u64,
        row: &[Handle],
        heap: &dive_core::Heap,
        phase: (&'static str, Option<u64>),
    ) -> Result<bool, Error> {
        let exact = self.seen.exact.is_some();
        let position = (
            phase.0,
            self.stats.generated,
            self.cur_id,
            phase.1.unwrap_or_else(|| self.emitted.saturating_sub(1)),
        );
        self.disk.as_mut().map_or_else(
            || self.seen.contains_row(key, row, heap, self.poll),
            |disk| disk.operation(exact, key, row, heap, false, position, self.poll),
        )
    }

    /// Inserts a state. An in-memory exact set records the next discovery id
    /// (the predecessor log's length), which the state must then be logged
    /// with ([`Self::confirm_logged`]) before any other state is inserted.
    fn seen_insert(
        &mut self,
        key: u64,
        row: &[Handle],
        heap: &dive_core::Heap,
        phase: (&'static str, Option<u64>),
    ) -> Result<storage::Inserted, Error> {
        let exact = self.seen.exact.is_some();
        let position = (
            phase.0,
            self.stats.generated,
            self.cur_id,
            phase.1.unwrap_or_else(|| self.emitted.saturating_sub(1)),
        );
        if let Some(disk) = &mut self.disk {
            return disk
                .operation(exact, key, row, heap, true, position, self.poll)
                .map(|new| {
                    if new {
                        storage::Inserted::New
                    } else {
                        storage::Inserted::Seen(None)
                    }
                });
        }
        if !exact {
            return self.seen.insert_row(key, row, heap, 0, self.poll);
        }
        if self.predicted.is_some() {
            return Err(Error::internal(
                "an exact discovery id was recorded for a state that was never logged",
            ));
        }
        let predicted = self.log.len();
        let inserted = self.seen.insert_row(key, row, heap, predicted, self.poll)?;
        if inserted.is_new() {
            self.predicted = Some(predicted);
        }
        Ok(inserted)
    }

    /// Checks that the state just logged as `id` is the one the exact seen
    /// set recorded with that discovery id.
    fn confirm_logged(&mut self, id: StateId) -> Result<(), Error> {
        match self.predicted.take() {
            Some(predicted) if predicted != id => Err(Error::internal(format!(
                "the exact seen set recorded discovery id {predicted} for a state logged as {id}"
            ))),
            None if self.seen.exact.is_some() && self.disk.is_none() => Err(Error::internal(
                "a state was logged without its exact discovery id",
            )),
            _ => Ok(()),
        }
    }

    fn queued_states(&self) -> usize {
        if self.plan.vars.is_empty() {
            return 0;
        }
        self.frontier.as_ref().map_or_else(
            || resident::len(self.packed.as_deref(), &self.next, self.plan.vars.len()),
            storage::Frontiers::next_len,
        )
    }

    fn advance_frontier(&mut self) -> Result<(), Error> {
        let queued = self.queued_states();
        if let Some(frontier) = &mut self.frontier {
            match frontier.advance(self.poll) {
                Ok(true) => {}
                Ok(false) => {
                    self.stats.left_on_queue = queued as u64;
                    self.stop = Some(Verdict::Budget);
                    return Err(Error::stop());
                }
                Err(error) => {
                    self.stats.left_on_queue = queued as u64;
                    return Err(error);
                }
            }
        }
        Ok(())
    }

    /// Evaluates a check on the state in `m.s1`.
    fn check(&mut self, m: &mut Machine, code: &Code, c: &Check) -> Result<bool, Error> {
        let skip = self.opts.parent_skip && !self.initial;
        eval_check(m, code, c, skip.then_some(self.changed), &mut self.metrics)
    }

    /// Whether the state in `m.s1` satisfies the constraints, and the
    /// action constraints on the step to it; on an error, its site.
    fn in_model_of(&mut self, m: &mut Machine) -> Result<bool, (Site, Error)> {
        let skip = self.opts.parent_skip && !self.initial;
        in_model(
            m,
            self.plan,
            !self.initial,
            skip.then_some(self.changed),
            &mut self.metrics,
        )
    }

    fn probe(&mut self, m: &mut Machine) -> Result<(Probe, bool, u64), Error> {
        let in_model = match self.in_model_of(m) {
            Ok(b) => b,
            Err((site, e)) => {
                let e = self.fail_check(m, site, e);
                if self.failure.is_some() {
                    self.end_here(m)?;
                }
                return Err(e);
            }
        };
        self.in_model = in_model;
        if !self.opts.early_probe {
            for i in 0..m.s1.len() {
                m.s1[i] = m.heap.intern(m.s1[i])?;
            }
        }
        if !in_model
            && (self.plan.symmetry.is_some()
                || self.plan.view.is_some()
                || self.plan.effects.any
                || self.plan.effects.level)
        {
            // TLC checks a state outside the model without looking it up
            // (`isSeenState` is for states inside it). Without symmetry, a
            // VIEW or effects, a lookup only skips a state already checked
            // with the same result. With them, a seen image or view value
            // may hide a concrete state that is not, and a check that reads
            // `TLCGet("level")` or a register, or prints, can differ or act
            // again on the same state.
            return Ok((Probe::New, false, 0));
        }
        let mut identity = Vec::new();
        let key = match state_identity(
            m,
            self.plan,
            self.seen.exact.as_ref().map(|_| &mut identity),
        ) {
            Ok(k) => self.seen.key(k),
            Err(e) if e.kind() == ErrorKind::Eval && self.plan.view.is_some() => {
                self.failure = Some(self.failure_at(m, Site::View, e.message().to_owned())?);
                self.end_here(m)?;
                return Err(Error::stop());
            }
            Err(e) => return Err(e),
        };
        self.metrics.probed += 1;
        if in_model
            && (self.max_states.is_some() || self.max_depth.is_some())
            && !self.seen_contains(key, &identity, &m.heap, ("AdmissionMembership", None))?
        {
            self.admit_new()?;
        }
        let inserted = if in_model {
            self.seen_insert(key, &identity, &m.heap, ("Insertion", None))?
        } else if self.seen_contains(key, &identity, &m.heap, ("AdmissionMembership", None))? {
            storage::Inserted::Seen(None)
        } else {
            storage::Inserted::New
        };
        if let storage::Inserted::Seen(id) = inserted {
            self.metrics.discarded_before_intern +=
                u64::from(self.opts.early_probe && (!in_model || self.graph.is_none()));
            return Ok((Probe::Seen(id), in_model, key));
        }
        Ok((Probe::New, in_model, key))
    }

    fn accept(&mut self, m: &mut Machine, init_proven: bool) -> Result<(), Error> {
        let plan = self.plan;
        let code = &plan.code;
        // The -early-probe control can replace m.s1 with canonical identity
        // handles. Keep the emitted representation available to capture too.
        let original = (self.graph.is_some() || self.checkpoint.is_some())
            .then(|| capture_copy(&m.s1))
            .transpose()?;
        if m.assigned != m.s1.len() {
            let message = incomplete_message(plan, m);
            self.failure = Some(self.failure_at(m, Site::Incomplete, message)?);
            self.end_here(m)?;
            return Err(Error::stop());
        }
        if !self.initial {
            self.changed = changed_vars(m);
        }
        let (probe, in_model, key) = self.probe(m)?;
        if let Probe::Seen(seen) = probe {
            // TLC checks the implied actions on every step, to a seen state
            // too (`Search::successor`).
            if !self.initial {
                self.implied_actions(m)?;
            }
            return if in_model {
                self.record(m, key, Recorded::Seen(seen), original.as_deref())
            } else {
                Ok(())
            };
        }
        // With a VIEW, TLC fingerprints the view's value instead
        // (`view_key`).
        if in_model && self.plan.view.is_none() && !fingerprintable(m, self.initial)? {
            self.failure = Some(self.failure_at(m, Site::Fingerprint, FP_MESSAGE.into())?);
            self.end_here(m)?;
            return Err(Error::stop());
        }
        // TLC inserts a new state, counting it and its level, before it
        // checks the invariants.
        if in_model {
            self.stats.distinct += 1;
            self.stats.depth = self.stats.depth.max(self.level);
        }
        // TLC enqueues a new initial state before checking its invariants
        // (`DoInitFunctor.addElement`), and a successor only after
        // (`Worker.addElement`).
        let enqueue_first = self.initial && in_model;
        if enqueue_first {
            self.enqueue(m, original.as_deref())?;
        }
        // Only the ordered initial-product commit supplies this evidence.
        // It has already checked these same pure obligations on this row.
        if init_proven {
            return Ok(());
        }
        for (i, c) in plan.invariants.iter().enumerate() {
            let holds = match self.check(m, code, c) {
                Ok(b) => b,
                Err(e) => {
                    let e = self.fail_check(m, Site::Invariant(i), e);
                    if self.failure.is_some() {
                        self.end_here(m)?;
                    }
                    return Err(e);
                }
            };
            if !holds {
                self.violated = Some(i);
                self.stop = Some(Verdict::InvariantViolated {
                    property: c.name.clone(),
                    initial: self.initial,
                });
                self.end_here(m)?;
                return Err(Error::stop());
            }
        }
        if self.initial {
            for (i, c) in plan.implied_inits.iter().enumerate() {
                let holds = match self.check(m, code, c) {
                    Ok(b) => b,
                    Err(e) => {
                        let e = self.fail_check(m, Site::ImpliedInit(i), e);
                        if self.failure.is_some() {
                            self.end_here(m)?;
                        }
                        return Err(e);
                    }
                };
                if !holds {
                    self.violated = Some(i);
                    self.stop = Some(Verdict::PropertyViolatedInitially {
                        property: c.name.clone(),
                    });
                    self.end_here(m)?;
                    return Err(Error::stop());
                }
            }
        } else {
            self.implied_actions(m)?;
        }
        if in_model && !enqueue_first {
            self.enqueue(m, original.as_deref())?;
        }
        if in_model {
            self.record(m, key, Recorded::New, original.as_deref())?;
        }
        Ok(())
    }

    /// Reports the accepted state inside the model with key `key` to the
    /// graph sink; a `new` state is the last one enqueued.
    fn record(
        &mut self,
        m: &mut Machine,
        key: u64,
        recorded: Recorded,
        original: Option<&[Handle]>,
    ) -> Result<(), Error> {
        let (new, seen) = match recorded {
            Recorded::New => (true, None),
            Recorded::Seen(seen) => (false, seen),
        };
        if new && let Some(session) = &mut self.checkpoint {
            let values = m.s1.clone();
            let original = original.unwrap_or(&values);
            let ordinal = u32::try_from(self.emitted.saturating_sub(1))
                .map_err(|_| Error::unsupported("checkpoint successor ordinal bound"))?;
            if let Err(error) =
                session.record(&mut m.heap, &values, original, key, self.cur_id, ordinal)
            {
                self.stop = Some(Verdict::CheckpointError {
                    message: error.message().to_owned(),
                });
                return Err(Error::stop());
            }
        }
        let Some(sink) = self.graph.as_deref_mut() else {
            return Ok(());
        };
        let nvars = m.s1.len();
        // Capture preserves the original representation separately from the
        // canonical identity queued for BFS. No graph means no extra interning
        // or retained row, including on the duplicate fast path.
        let kept = if new {
            Vec::new()
        } else {
            let values = original.unwrap_or(&m.s1);
            let mut kept = Vec::new();
            capture_reserve(&mut kept, values.len())?;
            for &handle in values {
                kept.push(m.heap.intern_exact(handle)?);
            }
            kept
        };
        let original = if new {
            self.next_originals
                .get(self.next_originals.len().saturating_sub(nvars)..)
                .ok_or_else(|| Error::internal("a new state's original values were not retained"))?
        } else {
            &kept
        };
        let new = if new {
            let id = self
                .next_ids
                .last()
                .copied()
                .ok_or_else(|| Error::internal("a new state was not enqueued"))?;
            let values = self
                .next
                .get(self.next.len().saturating_sub(nvars)..)
                .ok_or_else(|| Error::internal("a new state's values were not enqueued"))?;
            Some((id, values))
        } else {
            None
        };
        let step = graph::Step {
            key,
            new,
            seen,
            original,
            parent: self.cur_id,
            ordinal: self.emitted.saturating_sub(1),
            action: self.action,
        };
        if sink.state(&mut m.heap, step).is_err() {
            self.stop = Some(Verdict::GraphStop);
            return Err(Error::stop());
        }
        Ok(())
    }

    /// Reports the `emitted`-th state of its source to the graph sink,
    /// before its checks.
    fn report_emitted(&mut self) -> Result<(), Error> {
        if self.checkpoint.is_some() && self.stats.generated > i64::MAX as u64 {
            self.stop = Some(Verdict::CheckpointError {
                message: "native recovery counter bound exceeded".into(),
            });
            return Err(Error::stop());
        }
        let ordinal = (!self.initial).then(|| self.emitted.saturating_sub(1));
        let generated = self.stats.generated;
        if let Some(sink) = self.graph.as_deref_mut()
            && sink.emitted(generated, ordinal).is_err()
        {
            self.stop = Some(Verdict::GraphStop);
            return Err(Error::stop());
        }
        Ok(())
    }

    /// The implied actions on the step from `m.s0` to `m.s1`: the first
    /// false one stops the search, its trace ending with the successor.
    fn implied_actions(&mut self, m: &mut Machine) -> Result<(), Error> {
        // An action check reads the expanded state's `TLCGet("level")`.
        m.level -= 1;
        let r = self.implied_actions_at(m);
        m.level += 1;
        r
    }

    fn implied_actions_at(&mut self, m: &mut Machine) -> Result<(), Error> {
        let plan = self.plan;
        for (i, c) in plan.implied_actions.iter().enumerate() {
            let holds = match check_step(m, &plan.code, c) {
                Ok(b) => b,
                Err(e) => {
                    let e = self.fail_check(m, Site::ImpliedAction(i), e);
                    if self.failure.is_some() {
                        self.end_here(m)?;
                    }
                    return Err(e);
                }
            };
            if !holds {
                self.violated = Some(i);
                self.stop = Some(Verdict::ActionPropertyViolated {
                    property: c.name.clone(),
                });
                self.end_here(m)?;
                return Err(Error::stop());
            }
        }
        Ok(())
    }

    /// Stops before a new state inside the model that would exceed
    /// `--max-states` or `--max-depth`; a state already seen is never
    /// refused.
    fn admit_new(&mut self) -> Result<(), Error> {
        let states = self.stats.distinct + 1;
        let stop = if let Some(max) = self.max_states
            && states > max
        {
            Some((Limit::States, max, states))
        } else if let Some(max) = self.max_depth
            && self.level > max
        {
            Some((Limit::Depth, max, self.level))
        } else {
            None
        };
        if let Some((limit, max, observed)) = stop {
            self.stop = Some(Verdict::Admission {
                limit,
                max,
                observed,
            });
            return Err(Error::stop());
        }
        Ok(())
    }

    /// Interns the successor in `m.s1`, queues it and logs its parent and
    /// ordinal.
    fn enqueue(&mut self, m: &mut Machine, original: Option<&[Handle]>) -> Result<(), Error> {
        if self.frontier.is_some() {
            let mut identity = Vec::new();
            let mut retained = Vec::new();
            capture_reserve(&mut identity, m.s1.len())?;
            capture_reserve(&mut retained, m.s1.len())?;
            for &value in &m.s1 {
                identity.push(m.heap.intern(value)?);
            }
            for &value in original.unwrap_or(&m.s1) {
                retained.push(m.heap.intern_exact(value)?);
            }
            let ordinal = u32::try_from(self.emitted.saturating_sub(1))
                .map_err(|_| Error::unsupported("more than 2^32 successors of one state"))?;
            let id = match self.cur_id {
                None => self.log.push_initial(ordinal),
                Some(parent) => self.log.push(parent, ordinal),
            }
            .map_err(|e| Error::internal(format!("predecessor log: {e}")))?;
            self.confirm_logged(id)?;
            return self
                .frontier
                .as_mut()
                .ok_or_else(|| Error::internal("the spilled frontier disappeared"))?
                .push(id, &identity, &retained);
        }
        if self.graph.is_some() || self.checkpoint.is_some() {
            capture_reserve(&mut self.next, m.s1.len())?;
            capture_reserve(&mut self.next_originals, m.s1.len())?;
            capture_reserve(&mut self.next_ids, 1)?;
        }
        for i in 0..m.s1.len() {
            let h = m.heap.intern(m.s1[i])?;
            self.next.push(h);
        }
        if self.graph.is_some() || self.checkpoint.is_some() {
            for &h in original.unwrap_or(&m.s1) {
                self.next_originals.push(m.heap.intern_exact(h)?);
            }
        }
        self.finish_resident_enqueue()
    }

    /// Log the newly queued row and seal a full resident block in discovery order.
    fn finish_resident_enqueue(&mut self) -> Result<(), Error> {
        let ordinal = u32::try_from(self.emitted.saturating_sub(1))
            .map_err(|_| Error::unsupported("more than 2^32 successors of one state"))?;
        let id = match self.cur_id {
            None => self.log.push_initial(ordinal),
            Some(parent) => self.log.push(parent, ordinal),
        }
        .map_err(|e| Error::internal(format!("predecessor log: {e}")))?;
        self.confirm_logged(id)?;
        if let Some(roots) = &mut self.initial_roots {
            roots.admitted(id, self.cur_id, self.stats.initial_generated)?;
        }
        if self.packed.is_some() {
            self.next_span.push(id)?;
        } else {
            self.next_ids.push(id);
        }
        if let Some(blocks) = &mut self.packed
            && self.next.len() == self.plan.vars.len() * dive_core::packed_rows::ROWS
        {
            blocks
                .try_reserve(1)
                .map_err(|_| Error::internal("resident frontier block index"))?;
            blocks.push(
                dive_core::packed_rows::Block::encode(&self.next, self.plan.vars.len())
                    .map_err(dive_core::packed_rows::BlockError::exploration_error)?,
            );
            self.next.clear();
        }
        Ok(())
    }

    /// Records the successor in `m.s1` as the last state of the trace.
    /// The deciding stop or failure is set before. If the state cannot be
    /// recorded, neither stands: a work-control stop (an expired budget)
    /// stops the search, and another error decides it, so that no verdict
    /// is reported without its word.
    fn end_here(&mut self, m: &mut Machine) -> Result<(), Error> {
        let recorded = self.record_end(m);
        if let Err(error) = &recorded {
            self.failure = None;
            self.stop = (error.kind() == ErrorKind::Stop).then_some(Verdict::Budget);
        }
        recorded
    }

    fn record_end(&mut self, m: &mut Machine) -> Result<(), Error> {
        let mut values = Vec::with_capacity(m.s1.len());
        for &h in &m.s1 {
            values.push(if h.is_empty() { h } else { m.heap.intern(h)? });
        }
        let expect = if self.cur_id.is_some() {
            if self.graph.is_some() || self.checkpoint.is_some() || self.distributed.is_some() {
                m.s0.iter()
                    .map(|&h| m.heap.intern(h))
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                m.s0.clone()
            }
        } else {
            Vec::new()
        };
        self.end = Some(End {
            upto: self.cur_id,
            last: Some((self.action, values)),
            expect,
        });
        Ok(())
    }
}

/// Whether every conjunct of `c` holds, strong-Kleene across them: the
/// computation a joint settlement of an open check repeats
/// ([`Machine::settle_jointly`]).
fn conjuncts_hold(m: &mut Machine, code: &Code, c: &Check) -> Result<bool, Error> {
    let mut open = dive_core::eval::Open::default();
    for conj in &c.conjuncts {
        match m.eval_conjunct(code, conj.p, &mut open) {
            Ok(Some(false)) => return Ok(false),
            Ok(_) => {}
            Err(e) => return Err(open.before_failure(&e).unwrap_or(e)),
        }
    }
    open.error().map_or(Ok(true), Err)
}

/// A Boolean as TLA+ writes it.
fn shown(b: bool) -> String {
    if b { "TRUE" } else { "FALSE" }.to_owned()
}

/// Evaluates a check on the state in `m.s1`. With `skip`, the variables the
/// step changed: a conjunct that reads none of them is skipped, since the
/// parent satisfied it.
pub(crate) fn eval_check(
    m: &mut Machine,
    code: &Code,
    c: &Check,
    skip: Option<u64>,
    metrics: &mut Metrics,
) -> Result<bool, Error> {
    std::mem::swap(&mut m.s0, &mut m.s1);
    let old = m.enter(c.frame);
    let mut r = Ok(true);
    let mut open = dive_core::eval::Open::default();
    for conj in &c.conjuncts {
        metrics.conjuncts_total += 1;
        if let Some(changed) = skip
            && conj.skippable
            && conj.reads & changed == 0
        {
            metrics.conjuncts_skipped += 1;
            continue;
        }
        match m.eval_conjunct(code, conj.p, &mut open) {
            Ok(Some(true) | None) => {}
            Ok(Some(false)) => {
                r = Ok(false);
                break;
            }
            Err(e) => {
                r = m.settle_failure(
                    &mut open,
                    e,
                    |m| conjuncts_hold(m, code, c),
                    |_, b| shown(b),
                );
                break;
            }
        }
    }
    if matches!(r, Ok(true))
        && let Some(e) = open.error()
    {
        r = m.settle_jointly(e, |m| conjuncts_hold(m, code, c), |_, b| shown(b));
    }
    m.leave(old);
    std::mem::swap(&mut m.s0, &mut m.s1);
    r
}

/// Evaluates every configured invariant in its normal order on an original
/// concrete row of this machine's Store. Returns the first false invariant.
/// The caller owns representation, phase, effect and resource admission.
/// No parent-skip assumption is used.
///
/// # Errors
///
/// Returns the original Core error if an invariant cannot be evaluated.
pub fn first_false_invariant(
    m: &mut Machine,
    plan: &Plan,
    row: &[Handle],
) -> Result<Option<usize>, Error> {
    if m.s1.len() != row.len() {
        return Err(Error::internal("invariant row width mismatch"));
    }
    m.heap.reset();
    m.s1.copy_from_slice(row);
    let mut metrics = Metrics::default();
    for (index, check) in plan.invariants.iter().enumerate() {
        if !eval_check(m, &plan.code, check, None, &mut metrics)? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

/// Whether the state in `m.s1` satisfies the constraints, and (`step`) the
/// action constraints on the step from `m.s0`; on an error, its site.
pub(crate) fn in_model(
    m: &mut Machine,
    plan: &Plan,
    step: bool,
    skip: Option<u64>,
    metrics: &mut Metrics,
) -> Result<bool, (Site, Error)> {
    let code = &plan.code;
    for (i, c) in plan.constraints.iter().enumerate() {
        if !eval_check(m, code, c, skip, metrics).map_err(|e| (Site::Constraint(i), e))? {
            return Ok(false);
        }
    }
    // `ACTION_CONSTRAINT`s, on the step from the parent (TLC's
    // `isInActions`, after `isInModel`); never on initial states.
    if step {
        // An action check reads the expanded state's `TLCGet("level")`.
        m.level -= 1;
        let r = (|| {
            for (i, c) in plan.action_constraints.iter().enumerate() {
                if !check_step(m, code, c).map_err(|e| (Site::ActionConstraint(i), e))? {
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        m.level += 1;
        return r;
    }
    Ok(true)
}

/// The core's message for a state in `m.s1` that leaves variables
/// unassigned.
pub(crate) fn incomplete_message(plan: &Plan, m: &Machine) -> String {
    let missing: Vec<&str> =
        m.s1.iter()
            .zip(&plan.vars)
            .filter(|(h, _)| h.is_empty())
            .map(|(_, n)| n.as_str())
            .collect();
    format!("not completely specified: {}", missing.join(", "))
}

/// The variables that differ between `m.s0` and `m.s1` (bit per variable).
pub(crate) fn changed_vars(m: &Machine) -> u64 {
    let mut changed = 0;
    for (i, (a, b)) in m.s0.iter().zip(&m.s1).enumerate() {
        if a != b {
            changed |= 1u64 << i;
        }
    }
    changed
}

/// The core's message for [`Site::Fingerprint`]; the caller reports TLC's.
const FP_MESSAGE: &str = "a state holds a set that cannot be fingerprinted";

/// Whether TLC can fingerprint the new state in `m.s1`, which it does before
/// inserting a state inside the model (`ErFpInfinite`). The variables are
/// interned in place first, which closes every finite set, so any set kind
/// left is an infinite one (`Nat`, `Int`, an infinite `Seq(S)` and the
/// like). Only the variables that differ from the parent's are read: the
/// parent was fingerprinted. A flagged state the reference fingerprinter
/// accepts is refused when the ending is reported, never reported as an
/// error.
///
/// # Errors
/// A value too large to intern.
pub(crate) fn fingerprintable(m: &mut Machine, initial: bool) -> Result<bool, Error> {
    fingerprintable_with_identity(m, initial, None)
}

/// Reuses only this emission's successful exact identity closure, when it is
/// the same unsymmetrized row. No cache survives an emission or Arena rollback.
pub(crate) fn fingerprintable_with_identity(
    m: &mut Machine,
    initial: bool,
    identity: Option<&[Handle]>,
) -> Result<bool, Error> {
    for i in 0..m.s1.len() {
        let h = m.s1[i];
        if h.is_empty() || !h.is_compound() || (!initial && m.s0.get(i) == Some(&h)) {
            continue;
        }
        let p = if let Some(identity) = identity {
            *identity
                .get(i)
                .ok_or_else(|| Error::internal("candidate identity row width"))?
        } else {
            m.heap.state_identity(h)?
        };
        m.s1[i] = p;
        if !closed_fingerprintable(&m.heap, p) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether an interned value holds no infinite set.
fn closed_fingerprintable(heap: &dive_core::Heap, h: Handle) -> bool {
    use dive_core::node::Kind;
    if !h.is_compound() {
        return true;
    }
    let v = heap.view(h);
    match v.kind {
        Kind::Set | Kind::IntFcn | Kind::Fcn => {
            v.data.iter().all(|&d| closed_fingerprintable(heap, d))
        }
        Kind::BigInt | Kind::Interval | Kind::BigRange => true,
        _ => false,
    }
}

/// Evaluates a step predicate on `(m.s0, m.s1)`.
fn check_step(m: &mut Machine, code: &Code, c: &Check) -> Result<bool, Error> {
    let old = m.enter(c.frame);
    let mut r = Ok(true);
    let mut open = dive_core::eval::Open::default();
    for conj in &c.conjuncts {
        match m.eval_conjunct(code, conj.p, &mut open) {
            Ok(Some(true) | None) => {}
            Ok(Some(false)) => {
                r = Ok(false);
                break;
            }
            Err(e) => {
                r = m.settle_failure(
                    &mut open,
                    e,
                    |m| conjuncts_hold(m, code, c),
                    |_, b| shown(b),
                );
                break;
            }
        }
    }
    if matches!(r, Ok(true))
        && let Some(e) = open.error()
    {
        r = m.settle_jointly(e, |m| conjuncts_hold(m, code, c), |_, b| shown(b));
    }
    m.leave(old);
    r
}

impl Sink for Explorer<'_> {
    fn exhaustive(&self) -> bool {
        !self.initial
    }

    fn emit(&mut self, m: &mut Machine, _code: &Code) -> Result<(), Error> {
        self.emit_with_init_proof(m, false)
    }
}

impl Explorer<'_> {
    fn emit_with_init_proof(&mut self, m: &mut Machine, init_proven: bool) -> Result<(), Error> {
        // One poll per initial state: the budget can stop a long `Init`
        // enumeration between its states.
        if self.initial && (self.poll)() {
            self.stop = Some(Verdict::Budget);
            return Err(Error::stop());
        }
        if self.graph.is_some() {
            self.stats.generated = self
                .stats
                .generated
                .checked_add(1)
                .ok_or_else(|| Error::unsupported("capture generated counter overflow"))?;
            self.emitted = self
                .emitted
                .checked_add(1)
                .ok_or_else(|| Error::unsupported("capture successor ordinal overflow"))?;
            if self.initial {
                self.stats.initial_generated = self
                    .stats
                    .initial_generated
                    .checked_add(1)
                    .ok_or_else(|| Error::unsupported("capture initial counter overflow"))?;
            }
        } else {
            self.stats.generated += 1;
            self.emitted += 1;
            if self.initial {
                self.stats.initial_generated += 1;
            }
        }
        self.report_emitted()?;
        if self.initial
            && let Some(roots) = &self.initial_roots
            && !roots.considers(self.stats.initial_generated)
        {
            if roots.reached_bound(self.stats.initial_generated) {
                self.initial_cut = true;
                return Err(Error::stop());
            }
            return Ok(());
        }
        if !self.initial && self.graph.is_some() && (self.poll)() {
            self.stop = Some(Verdict::Budget);
            return Err(Error::stop());
        }
        // The checks' transients are freed once the state is accepted:
        // an `Init` that enumerates many states, or a state with many
        // successors, would otherwise hold them all until the expansion
        // ends. Only when no thunk was forced to a transient
        // meanwhile, whose slot may hold a value built after the mark.
        // The state's own values predate
        // the mark, and the frontier holds them interned.
        let before = m.heap.mark();
        let forced = m.thunk_mark();
        let draws = m.draws;
        // State checks read the checked state's `TLCGet("level")`.
        let level = m.level;
        m.level = i64::try_from(self.level).unwrap_or(i64::MAX);
        let r = self.accept(m, init_proven);
        m.level = level;
        if m.draws != draws {
            // TLC's checks draw from the expansion's stream, which the
            // trace rebuild replays without them.
            return Err(Error::unsupported(
                "RandomElement or a Randomization operator in an invariant, constraint or implied action (M1 core)",
            ));
        }
        if r.is_ok() && m.thunks_released(forced) {
            m.heap.rollback(before);
        }
        if let Some(what) = m.heap.poison() {
            return Err(Error::internal(what));
        }
        if r.is_ok()
            && self.initial
            && ((self.in_model
                && self.candidate_storage.initial_states == storage::InitialStates::FirstAdmitted)
                || self
                    .initial_roots
                    .as_ref()
                    .is_some_and(|roots| roots.reached_bound(self.stats.initial_generated)))
        {
            self.initial_cut = true;
            return Err(Error::stop());
        }
        r
    }
}

/// A worker can visit thousands of split-action guards before its first
/// successor. Under pressure, keep room for the state invariants it checks.
fn prepare_invariant_tables(machine: &mut Machine, plan: &Plan, workers: usize) {
    if workers > 1 && machine.opts.memo && !plan.effects.any && plan.code.debugger.is_none() {
        machine.memo.prepare_sites(
            plan.invariants
                .iter()
                .flat_map(|check| check.conjuncts.iter().filter_map(|conjunct| conjunct.site)),
        );
    }
}

fn run_actions(
    m: &mut Machine,
    ex: &mut Explorer<'_>,
    actions: &[dive_core::plan::Action],
    code: &Code,
) -> Result<(), Error> {
    let selected = (!ex.initial)
        .then_some(ex.action_index.as_ref())
        .flatten()
        .and_then(|index| index.candidates(m));
    let count = selected.as_ref().map_or(actions.len(), Vec::len);
    if !ex.initial {
        ex.metrics.action_candidates += count as u64;
        ex.metrics.action_slots += actions.len() as u64;
    }
    for position in 0..count {
        let i = selected
            .as_ref()
            .map_or(position, |indices| indices[position]);
        let a = &actions[i];
        ex.action = (!ex.initial).then_some(i);
        ex.init_action = ex.initial.then_some(i);
        ex.action_start = ex.emitted;
        m.run_bound_action(code, a, ex)?;
    }
    Ok(())
}

/// Explores the plan's state space.
#[must_use]
pub fn explore(
    plan: &Plan,
    store: &Arc<Store>,
    config: Config,
    poll: &(dyn Fn() -> bool + Sync),
) -> Outcome {
    explore_with(plan, store, config, poll, None)
}

/// Explores the plan's state space, reporting its behavior graph to `graph`
/// ([`graph::GraphSink`]) in the one-worker order.
#[must_use]
#[allow(
    clippy::too_many_lines,
    reason = "ordered search setup and result assembly stay in one entrypoint"
)]
pub fn explore_with<'p>(
    plan: &'p Plan,
    store: &Arc<Store>,
    config: Config,
    poll: &'p (dyn Fn() -> bool + Sync),
    graph: Option<&'p mut dyn graph::GraphSink>,
) -> Outcome {
    explore_with_control(plan, store, config, poll, graph, None)
}

/// Explores with the caller's existing owned work checkpoint in addition to
/// state-boundary polls. Mathematical identity walks use this same owner.
#[must_use]
#[allow(
    clippy::too_many_lines,
    reason = "ordered search setup/result assembly"
)]
pub fn explore_with_control<'p>(
    plan: &'p Plan,
    store: &Arc<Store>,
    config: Config,
    poll: &'p (dyn Fn() -> bool + Sync),
    graph: Option<&'p mut dyn graph::GraphSink>,
    control: Option<&Arc<dyn dive_core::eval::WorkControl>>,
) -> Outcome {
    explore_with_storage(
        plan,
        store,
        config,
        poll,
        graph,
        control,
        &storage::Storage::default(),
    )
}

/// Explores with explicit native safety storage policies. Persistent values stay
/// owned by `store`; transient files are not restartable checkpoints.
#[must_use]
#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "search setup and storage policy"
)]
pub fn explore_with_storage<'p>(
    plan: &'p Plan,
    store: &Arc<Store>,
    config: Config,
    poll: &'p (dyn Fn() -> bool + Sync),
    graph: Option<&'p mut dyn graph::GraphSink>,
    control: Option<&Arc<dyn dive_core::eval::WorkControl>>,
    storage: &storage::Storage,
) -> Outcome {
    let mut owner = Arc::clone(store);
    explore_inner(
        plan, &mut owner, config, poll, graph, control, storage, None, None, false, None,
    )
}

/// Explores pure safety while allowing completed-level replacement of its Store.
///
/// `store` always names the owner of the returned trace/sample handles. A supplied
/// `permanent` must be captured from the same compiled startup before recovery;
/// omission captures the current startup. Caller-held clones of replaced Stores
/// naturally retain their contents, so callers should transfer their sole owner.
/// Checkpoint recovery may continue here; checkpoint pause, graph capture, effects
/// and sampling explicitly refuse reclamation. The byte policy is a trigger,
/// not a live-root or process-memory limit.
#[must_use]
#[allow(
    clippy::too_many_arguments,
    reason = "existing owned search, control and recovery owners"
)]
pub fn explore_owned<'p>(
    plan: &'p Plan,
    store: &mut Arc<Store>,
    config: Config,
    poll: &'p (dyn Fn() -> bool + Sync),
    control: Option<&Arc<dyn dive_core::eval::WorkControl>>,
    storage: &storage::Storage,
    session: Option<&'p mut checkpoint::Session>,
    permanent: Option<&dive_core::store::compact::Permanent>,
) -> Outcome {
    explore_inner(
        plan, store, config, poll, None, control, storage, session, permanent, true, None,
    )
}

/// Explores pure safety with authenticated remote phase-one evaluation.
/// The coordinator retains ordered commit, seen keys and concrete trace replay.
#[must_use]
#[allow(
    clippy::too_many_arguments,
    reason = "existing search owners and explicit authenticated coordinator"
)]
pub fn explore_distributed<'p>(
    plan: &'p Plan,
    store: &Arc<Store>,
    config: Config,
    poll: &'p (dyn Fn() -> bool + Sync),
    control: Option<&Arc<dyn dive_core::eval::WorkControl>>,
    storage: &storage::Storage,
    coordinator: &'p distributed::Coordinator,
) -> Outcome {
    let mut owner = Arc::clone(store);
    explore_inner(
        plan,
        &mut owner,
        config,
        poll,
        None,
        control,
        storage,
        None,
        None,
        false,
        Some(coordinator),
    )
}

#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "one existing search owner with an optional completed-level transaction"
)]
fn explore_inner<'p>(
    plan: &'p Plan,
    store: &mut Arc<Store>,
    config: Config,
    poll: &'p (dyn Fn() -> bool + Sync),
    graph: Option<&'p mut dyn graph::GraphSink>,
    control: Option<&Arc<dyn dive_core::eval::WorkControl>>,
    storage: &storage::Storage,
    checkpoint: Option<&'p mut checkpoint::Session>,
    permanent: Option<&dive_core::store::compact::Permanent>,
    owned: bool,
    distributed: Option<&'p distributed::Coordinator>,
) -> Outcome {
    let start = Instant::now();
    let trigger_bytes = storage.store_compact_bytes;
    let mut compact = trigger_bytes.is_some();
    let mut reclaim_refusal = if compact && distributed.is_some() {
        Some("Store reclamation with distributed workers is not implemented")
    } else if compact && !owned {
        Some("Store reclamation requires the owned exploration entrypoint")
    } else if compact && (graph.is_some() || plan.effects.any || config.sample.is_some()) {
        Some("Store reclamation with temporal capture, runtime effects or sampling")
    } else if compact && checkpoint.as_ref().is_some_and(|s| s.pause_after.is_some()) {
        Some("Store reclamation with checkpoint pause (discovery residency is unsupported)")
    } else {
        None
    };
    // A default trigger never turns an admitted search into a refusal: when
    // reclamation cannot run, the search keeps its resident Store and says why.
    let mut default_skip = None;
    if storage.store_compact_default
        && let Some(feature) = reclaim_refusal.take()
    {
        compact = false;
        default_skip = Some(feature.to_owned());
    }
    let captured_permanent = if compact && permanent.is_none() && reclaim_refusal.is_none() {
        Some(dive_core::store::compact::Permanent::capture(
            store,
            &|| !poll(),
        ))
    } else {
        None
    };
    let (captured_permanent, mut permanent_error) = match captured_permanent.transpose() {
        Ok(permanent) => (permanent, None),
        Err(error) => (None, Some(error)),
    };
    if storage.store_compact_default
        && let Some(error) = permanent_error.take_if(|error| reclaim::skippable(error))
    {
        compact = false;
        default_skip = Some(error.message().to_owned());
    }
    let storage_owned;
    let storage = if storage.store_compact_default && !compact {
        storage_owned = storage::Storage {
            store_compact_bytes: None,
            ..storage.clone()
        };
        &storage_owned
    } else {
        storage
    };
    let permanent = permanent.or(captured_permanent.as_ref());
    let sorted = storage
        .seen_disk
        .as_ref()
        .is_some_and(|set| set.partitioned);
    let config = if storage.seen_disk.is_some() && !sorted {
        Config {
            workers: 1,
            ..config
        }
    } else {
        config
    };
    let unsupported_storage = graph.is_some()
        && (storage.seen_disk.is_some()
            || storage.predecessor_memory_bytes.is_some()
            || storage.predecessor_directory.is_some()
            || storage.frontier_memory_bytes.is_some()
            || storage.frontier_directory.is_some()
            || storage.candidate_memory_bytes.is_some()
            || storage.candidate_directory.is_some());
    let nvars = plan.vars.len();
    let (frontier, storage_setup_error) = match storage
        .frontier_memory_bytes
        .map(|_| storage::Frontiers::new(store, nvars, storage))
        .transpose()
    {
        Ok(frontier) => (frontier, None),
        Err(error) => (None, Some(error)),
    };
    let orbit_census = config.opts.orbit_census.then(|| {
        if storage.exact && plan.view.is_none() && graph.is_none() && checkpoint.is_none()
            && distributed.is_none() && plan.symmetry.as_ref().is_some_and(|sym| sym.len() < 64)
        {
            Ok(OrbitCensus::default())
        } else {
            Err("requires local exact safety with SYMMETRY of order at most 64 and no VIEW or checkpoint".into())
        }
    });
    let mut initial_metrics = Metrics {
        orbit_census,
        ..Metrics::default()
    };
    initial_metrics.storage.reclamation.between_waves = storage.independent_frontier;
    initial_metrics.storage.reclamation.trigger_bytes = trigger_bytes;
    initial_metrics.storage.reclamation.default_trigger = storage.store_compact_default;
    initial_metrics.storage.reclamation.skipped = default_skip;
    let (disk, disk_setup_error) = match storage
        .seen_disk
        .as_ref()
        .map(|options| storage::Disk::new(storage.exact, options))
        .transpose()
    {
        Ok(disk) => (disk, None),
        Err(error) => {
            initial_metrics.storage.seen = Some(storage::DiskUsage {
                audited_fingerprint_gap: None,
                limits: storage
                    .seen_disk
                    .as_ref()
                    .map_or_else(dive_store::seen::Limits::default, |options| options.limits),
                admitted_keys: 0,
                before_cleanup: None,
                after_cleanup: None,
                first_failure: Some(storage::DiskFailure {
                    phase: "Creation",
                    error: error.clone(),
                    generated: 0,
                    predecessor: None,
                    successor_ordinal: 0,
                }),
                deciding_event_before_failure: None,
                audit_completed: false,
            });
            (None, Some(Error::internal(error.to_string())))
        }
    };
    let mut seen = Seen::with_detached_exact(storage.exact, compact);
    seen.speculative_disk = sorted;
    #[cfg(test)]
    {
        seen.collide_keys = storage.collide_keys;
    }
    if storage.seen_disk.is_some() {
        seen.shards = Vec::new();
    }
    let keys: Vec<usize> = plan
        .code
        .sites
        .iter()
        .map(dive_core::plan::MemoSite::key_len)
        .collect();
    let ordered_print_workers = plan.effects.prints
        && !plan.effects.draws
        && !plan.effects.registers
        && !plan.effects.level
        && plan.code.debugger.is_none()
        && graph.is_none()
        && checkpoint.is_none()
        && distributed.is_none()
        && config.sample.is_none()
        && storage.seen_disk.is_none()
        && storage.frontier_memory_bytes.is_none()
        && storage.candidate_memory_bytes.is_none()
        && storage.predecessor_memory_bytes.is_none();
    initial_metrics.ordered_print_workers = ordered_print_workers.then_some(1);
    let local_workers = if distributed.is_some() || (plan.effects.any && !ordered_print_workers) {
        1
    } else {
        config.workers.max(1)
    };
    let mut machines: Vec<Machine> = (0..local_workers)
        .map(|_| {
            let mut m = Machine::new(Arc::clone(store), nvars, config.opts, Memo::new(&keys));
            prepare_invariant_tables(&mut m, plan, local_workers);
            m.warn = config.warn;
            m.set_work_control(control.cloned());
            m.set_debugger(plan.code.debugger.clone());
            m
        })
        .collect();
    let packed = (nvars != 0
        && nvars <= 256
        && graph.is_none()
        && checkpoint.is_none()
        && distributed.is_none()
        && frontier.is_none()
        && storage.candidate_memory_bytes.is_none())
    .then(Vec::new);
    let action_index = (config.opts.action_index && config.opts.memo && !plan.effects.any)
        .then(|| dive_core::BoundActionIndex::build(&plan.code, &plan.next))
        .flatten();
    initial_metrics.action_index_shape = action_index
        .as_ref()
        .map(dive_core::BoundActionIndex::shape);
    let mut ex = Explorer {
        action_index,
        packed,
        plan,
        graph,
        stats: Stats::default(),
        metrics: initial_metrics,
        seen,
        disk,
        checkpoint,
        distributed,
        next: Vec::new(),
        frontier,
        candidates: storage.candidate_memory_bytes.map(|bytes| {
            Arc::new(std::sync::Mutex::new(storage::CandidateUsage {
                memory_bytes_per_worker: Some(bytes),
                ..storage::CandidateUsage::default()
            }))
        }),
        candidate_storage: storage.clone(),
        next_originals: Vec::new(),
        emitted: 0,
        initial: true,
        initial_cut: false,
        initial_roots: match storage.initial_states {
            storage::InitialStates::Diversified(selection) => {
                Some(initial_roots::Selector::new(selection))
            }
            _ => None,
        },
        changed: u64::MAX,
        level: 1,
        expanded: false,
        opts: config.opts,
        stop: None,
        violated: None,
        action: None,
        init_action: None,
        log: PredecessorLog::new(
            storage.predecessor_memory_bytes,
            storage.predecessor_directory.as_deref(),
        ),
        next_ids: Vec::new(),
        next_span: resident::IdSpan::default(),
        cur_id: None,
        predicted: None,
        end: None,
        in_model: true,
        action_start: 0,
        failure: None,
        poll,
        max_states: config.max_states,
        max_depth: config.max_depth,
        warnings: Vec::new(),
    };
    let mut replayed = None;
    let mut reservoir = config.sample.map(sample::Reservoir::new);
    let result = if storage.initial_states != storage::InitialStates::All
        && (!storage.exact
            || ex.graph.is_none()
            || ex.checkpoint.is_some()
            || ex.distributed.is_some()
            || ex.frontier.is_some()
            || plan.effects.any
            || plan.view.is_some()
            || plan.symmetry.is_some())
    {
        Err(Error::unsupported(
            "cold Init root selection requires exact pure temporal capture",
        ))
    } else if sorted
        && (ex.checkpoint.is_some()
            || ex.distributed.is_some()
            || storage.exact
            || storage.candidate_memory_bytes.is_some()
            || storage.candidate_directory.is_some())
    {
        Err(Error::unsupported(
            "partitioned membership requires local fingerprint safety with resident candidates and no checkpoint",
        ))
    } else if storage.independent_frontier
        && (storage.frontier_memory_bytes != Some(0)
            || !compact
            || storage.exact
            || ex.checkpoint.is_some()
            || storage.seen_disk.is_some()
            || storage.candidate_memory_bytes.is_some())
    {
        Err(Error::unsupported(
            "independent frontier requires ordinary compacting fingerprint safety with immediate disk spill",
        ))
    } else if let Some(feature) = reclaim_refusal {
        Err(Error::unsupported(feature))
    } else if let Some(error) = permanent_error.or(disk_setup_error).or(storage_setup_error) {
        if error.kind() == ErrorKind::Stop {
            ex.stop = Some(Verdict::Budget);
        }
        Err(error)
    } else if distributed.is_some()
        && (ex.graph.is_some()
            || config.sample.is_some()
            || plan.effects.any
            || plan.view.is_some()
            || plan.symmetry.is_some()
            || storage.seen_disk.is_some()
            || storage.candidate_memory_bytes.is_some())
    {
        Err(Error::unsupported(
            "distributed effects, VIEW, symmetry, sampling, disk seen or candidate spill",
        ))
    } else if unsupported_storage {
        Err(Error::unsupported(
            "spilled native temporal storage (disk seen set, predecessor, frontier or candidate spill)",
        ))
    } else if storage.candidate_directory.is_some() && storage.candidate_memory_bytes.is_none() {
        Err(Error::unsupported(
            "a candidate directory without a candidate memory budget",
        ))
    } else if storage.candidate_memory_bytes.is_some() && plan.effects.any {
        Err(Error::unsupported("candidate spill with runtime effects"))
    } else if storage.predecessor_directory.is_some() && storage.predecessor_memory_bytes.is_none()
    {
        Err(Error::unsupported(
            "a predecessor directory without a predecessor memory budget",
        ))
    } else if storage.frontier_directory.is_some() && storage.frontier_memory_bytes.is_none() {
        Err(Error::unsupported(
            "a frontier directory without a frontier memory budget",
        ))
    } else {
        run(
            &mut machines,
            &mut ex,
            plan,
            &mut replayed,
            reservoir.as_mut(),
            store,
            permanent,
            control,
        )
    };
    let parallel = machines.len() > 1 || ex.candidates.is_some() || ex.distributed.is_some();
    if let (Some(coordinator), Err(error)) = (distributed, &result) {
        coordinator.record_failure(error);
    }
    let mut m = machines.swap_remove(0);
    if let Err(error) = &result
        && error.message().starts_with("DIVE-S0203:")
    {
        ex.metrics
            .storage
            .reclamation
            .failures
            .push(error.message().to_owned());
    }
    let membership_interrupted = ex.disk.as_ref().is_some_and(|disk| disk.interrupted);
    let replay = trace::Replay {
        plan,
        store,
        opts: config.opts,
        warn: config.warn,
        cancel: poll,
        control,
    };
    let trace = ex
        .end
        .take()
        .filter(|_| !membership_interrupted)
        .map(|end| reconstruct(&replay, &ex.log, end));
    // A drawing deadlock also records the last expansion's draws.
    let mut ending_draws = Vec::new();
    let mut trace_canceled = false;
    let mut trace = trace.and_then(|result| {
        let checked = result.and_then(|states| {
            if ex.stop == Some(Verdict::Deadlock) {
                ending_draws = replay.expansion_draws(&states)?;
            }
            Ok(states)
        });
        match checked {
            Err(error) if error.kind() == ErrorKind::Stop => {
                trace_canceled = true;
                None
            }
            other => Some(other.map_err(|error| error.message().to_owned())),
        }
    });
    let mut verdict = match result {
        Ok(()) => Verdict::Success,
        Err(e) => match e.into_parts() {
            (ErrorKind::Stop, _) if membership_interrupted => Verdict::Budget,
            (ErrorKind::Stop, _) if ex.failure.is_some() => Verdict::Failed,
            (ErrorKind::Stop, _) => match ex.stop.take() {
                Some(stop) => stop,
                None if (poll)() || m.heap.work_interrupted() => Verdict::Budget,
                None => Verdict::Success,
            },
            (ErrorKind::Unsupported, message) => Verdict::Unsupported { feature: message },
            (ErrorKind::Eval, message) => Verdict::Unsupported {
                feature: format!("evaluation error classification (M0 core): {message}"),
            },
            (ErrorKind::Internal, message) => Verdict::Internal { message },
        },
    };
    if trace_canceled {
        verdict = Verdict::TraceBudget;
    }
    if let Some(account) = &ex.candidates {
        ex.metrics.storage.candidates = account
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone();
        if !ex.metrics.storage.candidates.failures.is_empty() {
            ex.metrics.storage.candidates.deciding_event_before_failure =
                Some(verdict.name().to_owned());
            ex.metrics
                .storage
                .candidates
                .deciding_property_before_failure = verdict.property().map(str::to_owned);
            verdict = Verdict::Internal {
                message: ex.metrics.storage.candidates.failures.join("; "),
            };
            trace = None;
        }
    }
    ex.metrics.storage.exact_states = ex.seen.exact.as_ref().map_or(0, storage::Exact::len);
    if let Some(disk) = &mut ex.disk {
        let validate = !matches!(
            verdict,
            Verdict::Budget
                | Verdict::TraceBudget
                | Verdict::Admission { .. }
                | Verdict::Unsupported { .. }
                | Verdict::Internal { .. }
        );
        let complete = disk.finish(validate, poll, verdict.clone());
        if storage.exact {
            ex.metrics.storage.exact_states =
                usize::try_from(disk.usage.admitted_keys).unwrap_or(usize::MAX);
        }
        ex.metrics.storage.seen = Some(disk.usage.clone());
        if let Some(failure) = &disk.usage.first_failure {
            verdict = Verdict::Internal {
                message: failure.error.to_string(),
            };
            trace = None;
        } else if !complete {
            verdict = Verdict::Budget;
            trace = None;
        }
    }
    ex.metrics.storage.predecessor = ex.log.usage();
    if let Some(error) = ex.log.failure() {
        ex.metrics
            .storage
            .predecessor_failures
            .push(error.to_string());
    }
    match ex.log.close() {
        Ok(()) => ex.metrics.storage.predecessor_cleanup_completed = true,
        Err(error) => ex
            .metrics
            .storage
            .predecessor_failures
            .push(error.to_string()),
    }
    if !ex.metrics.storage.predecessor_failures.is_empty() {
        ex.metrics.storage.predecessor_deciding_event = Some(verdict.name().to_owned());
        ex.metrics.storage.predecessor_deciding_property = verdict.property().map(str::to_owned);
        verdict = Verdict::Internal {
            message: ex.metrics.storage.predecessor_failures.join("; "),
        };
        trace = None;
    }
    if let Some(frontier) = &mut ex.frontier {
        let validate = !matches!(
            verdict,
            Verdict::Budget
                | Verdict::TraceBudget
                | Verdict::Admission { .. }
                | Verdict::Unsupported { .. }
                | Verdict::Internal { .. }
        );
        let completed = frontier.finish(validate, poll);
        ex.metrics.storage.frontier = frontier.usage.clone();
        if !ex.metrics.storage.frontier.failures.is_empty() {
            ex.metrics.storage.frontier.deciding_event_before_failure =
                Some(verdict.name().to_owned());
            ex.metrics.storage.frontier.deciding_property_before_failure =
                verdict.property().map(str::to_owned);
            verdict = Verdict::Internal {
                message: ex.metrics.storage.frontier.failures.join("; "),
            };
            trace = None;
        } else if !completed {
            verdict = Verdict::Budget;
            trace = None;
        }
    }
    let mut metrics = ex.metrics;
    metrics.initial_roots = ex
        .initial_roots
        .take()
        .map(|roots| roots.finish(ex.stats.initial_generated, ex.initial_cut));
    metrics.distributed = distributed.map(distributed::Coordinator::usage);
    metrics.store = store.stats();
    metrics.store_memory = store.memory_usage();
    metrics.memo = plan
        .code
        .sites
        .iter()
        .map(|s| s.name.clone())
        .zip(m.memo.stats())
        .collect();
    let (nodes, handles) = m.heap.arena().peak();
    metrics.arena_peak.0 = metrics.arena_peak.0.max(nodes);
    metrics.arena_peak.1 = metrics.arena_peak.1.max(handles);
    for worker in &machines {
        let (nodes, handles) = worker.heap.arena().peak();
        metrics.arena_peak.0 = metrics.arena_peak.0.max(nodes);
        metrics.arena_peak.1 = metrics.arena_peak.1.max(handles);
    }
    metrics.thunks = (m.stats.forced, m.stats.cached);
    metrics.explore_time = start.elapsed();
    let warnings = if !config.warn {
        Vec::new()
    } else if parallel && !ex.initial {
        std::mem::take(&mut ex.warnings)
    } else {
        std::mem::take(&mut m.warnings)
    };
    Outcome {
        verdict,
        stats: ex.stats,
        metrics,
        warnings,
        trace,
        ending_draws,
        failure: ex.failure,
        violated: ex.violated,
        in_init: ex.initial,
        expanded: ex.expanded,
        replayed,
        sampled: reservoir.map(|r| r.states).unwrap_or_default(),
        printed: std::mem::take(&mut m.printed),
    }
}

/// Rebuilds the behavior that ends at `end`.
fn reconstruct(
    replay: &trace::Replay<'_>,
    log: &PredecessorLog,
    end: End,
) -> Result<Vec<TraceState>, Error> {
    replay.checkpoint()?;
    let mut states = match end.upto {
        None => Vec::new(),
        Some(id) => {
            let path = log
                .path_controlled(id, replay.cancel)
                .map_err(|error| Error::internal(format!("predecessor log: {error}")))?
                .ok_or_else(Error::stop)?;
            let states = replay.replay(&path)?;
            replay.checkpoint()?;
            if !states
                .last()
                .is_some_and(|s| replay_values_match(replay.store, &s.values, &end.expect))
            {
                return Err(Error::internal(
                    "trace replay produced a different state than the search",
                ));
            }
            states
        }
    };
    if let Some((action, values)) = end.last {
        let draws = replay.last_draws(&states, action, &values)?;
        states.push(TraceState {
            action,
            values,
            draws,
        });
    }
    Ok(states)
}

/// Replay allocates fresh persistent compounds when hash-consing is disabled.
/// Their values must still match; unequal handles alone are not a mismatch.
fn replay_values_match(store: &Arc<Store>, actual: &[Handle], expected: &[Handle]) -> bool {
    if actual == expected {
        return true;
    }
    if store.hashcons() || actual.len() != expected.len() {
        return false;
    }
    let heap = dive_core::Heap::new(Arc::clone(store), false, false);
    actual.iter().zip(expected).all(|(&a, &b)| heap.eq(a, b))
}

/// Turns an evaluation error raised by the generator itself (not by a
/// check in the sink, which records its own failure) into a failure.
/// `identity` is the canonical frontier row, distinct from capture's original
/// source in `m.s0`; the initial generator has no logged parent.
fn generator_error(m: &Machine, ex: &mut Explorer<'_>, identity: &[Handle], e: Error) -> Error {
    if e.kind() != ErrorKind::Eval || ex.failure.is_some() {
        return e;
    }
    ex.failure = Some(ex.generator_failure(m, e.message().to_owned()));
    if let Some(id) = ex.cur_id {
        ex.end = Some(End {
            upto: Some(id),
            last: None,
            expect: identity.to_vec(),
        });
    }
    Error::stop()
}

fn source_row(
    machine: &mut Machine,
    explorer: &mut Explorer<'_>,
    identity: &[Handle],
    left: u64,
    terminal: bool,
) -> Result<(), Error> {
    let Some(source) = explorer.cur_id else {
        return Ok(());
    };
    let error = terminal.then_some(explorer.failure.as_ref()).flatten();
    let Some(sink) = explorer.graph.as_deref_mut() else {
        return Ok(());
    };
    let row = graph::SourceRow {
        source,
        original: &machine.s0,
        emitted: explorer.emitted,
        next_error: error,
        stats: Stats {
            left_on_queue: left,
            ..explorer.stats
        },
    };
    if sink.source_row(&mut machine.heap, row).is_err() {
        explorer.stats.left_on_queue = left;
        explorer.stop = Some(Verdict::GraphStop);
        explorer.end = Some(End {
            upto: Some(source),
            last: None,
            expect: identity.to_vec(),
        });
        return Err(Error::stop());
    }
    Ok(())
}

/// Starts the random stream draws come from: the startup stream for
/// `Init`, or the stream of expanding `state`.
pub(crate) fn start_stream(
    m: &mut Machine,
    plan: &Plan,
    state: Option<&[Handle]>,
) -> Result<(), Error> {
    if !plan.effects.draws {
        return Ok(());
    }
    let Some(draws) = m.heap.store().draws().cloned() else {
        return Err(Error::unsupported(
            "RandomElement without the run's random streams (M1 core)",
        ));
    };
    m.draw = Some(match state {
        None => draws.startup(),
        Some(vars) => draws.state(&mut m.heap, vars)?,
    });
    Ok(())
}

/// Reports the completed level to the graph sink, which may stop the
/// search after it.
fn level_done(ex: &mut Explorer<'_>, _nvars: usize) -> Result<(), Error> {
    let left_on_queue = ex.queued_states() as u64;
    let Some(sink) = ex.graph.as_deref_mut() else {
        return Ok(());
    };
    let counts = Stats {
        left_on_queue,
        ..ex.stats
    };
    let level = ex.level - 1;
    let stop = sink.level_done(level, counts);
    if stop == Ok(false) {
        return Ok(());
    }
    ex.stats.left_on_queue = counts.left_on_queue;
    ex.stop = Some(match stop {
        Ok(_) if counts.left_on_queue > 0 => Verdict::PrefixStop { level },
        Ok(_) => Verdict::Internal {
            message: "a prefix stop with an exhausted frontier".into(),
        },
        Err(graph::Stopped) => Verdict::GraphStop,
    });
    Err(Error::stop())
}

/// The states of a parallel level each worker expands per chunk.
const CHUNK_PER_WORKER: usize = 128;
/// Projected successor occurrences in one ordinary parallel safety wave.
/// A high-fanout source can exceed this on its own.
const TARGET_WAVE_SUCCESSORS: usize = 65_536;

/// Whether a level of `states` states on `workers` machines is expanded on
/// the calling thread instead of the worker pool: when it has fewer states
/// than workers (#1916). Candidate storage and distributed workers expand
/// through their own schedulers and are never narrow.
fn narrow_level(states: usize, workers: usize, candidates: bool, distributed: bool) -> bool {
    !candidates && !distributed && states < workers
}

fn safety_wave(workers: usize, previous_sources: usize, previous_generated: usize) -> usize {
    if workers == 1 || previous_sources == 0 {
        return workers * CHUNK_PER_WORKER;
    }
    let fanout = previous_generated.div_ceil(previous_sources).max(1);
    (workers * CHUNK_PER_WORKER).min((TARGET_WAVE_SUCCESSORS / fanout).max(workers))
}

/// The optional encoded path decodes at most this many state pairs at once.
const FRONTIER_CHUNK_STATES: usize = 1024;

#[allow(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "TLC's ordered level loop: expansion, stops, replay and deadlock"
)]
fn run(
    machines: &mut Vec<Machine>,
    ex: &mut Explorer<'_>,
    plan: &Plan,
    replayed: &mut Option<Replayed>,
    mut reservoir: Option<&mut sample::Reservoir>,
    store: &mut Arc<Store>,
    permanent: Option<&dive_core::store::compact::Permanent>,
    control: Option<&Arc<dyn dive_core::eval::WorkControl>>,
) -> Result<(), Error> {
    let code = &plan.code;
    let nvars = plan.vars.len();
    let Some(m) = machines.first_mut() else {
        return Err(Error::internal("no core machine"));
    };
    let recovered = checkpoint::restore(ex, m)?;
    if !recovered {
        let started = ex.initial_roots.as_ref().map(|_| Instant::now());
        start_stream(m, plan, None)?;
        // `TLCGet("level")` is 0 in `Init` (TLC's `INIT_LEVEL - 1`).
        m.level = 0;
        let accelerated = if ex.candidate_storage.initial_states == storage::InitialStates::All {
            initial::parallel(machines, ex)
        } else {
            None
        };
        let Some(m) = machines.first_mut() else {
            return Err(Error::internal("no core machine"));
        };
        let result = accelerated.unwrap_or_else(|| run_actions(m, ex, &plan.init, code));
        if let (Some(roots), Some(started)) = (&mut ex.initial_roots, started) {
            roots.elapsed = started.elapsed();
        }
        if let Err(e) = result
            && !(ex.initial_cut && e.kind() == ErrorKind::Stop)
        {
            ex.stats.left_on_queue = ex.queued_states() as u64;
            return Err(generator_error(m, ex, &[], e));
        }
        // TLC reports depth one after Init emits a state, even when the
        // constraints exclude every candidate from the retained graph.
        ex.stats.depth = ex
            .stats
            .depth
            .max(u64::from(ex.stats.initial_generated > 0));
        // ModelChecker checks this after Init, before starting any workers.
        // An empty initial frontier succeeds; defining a disabled action instead
        // reaches the ordinary deadlock check, if enabled.
        if plan.next.is_empty() && ex.queued_states() > 0 {
            ex.stats.left_on_queue = ex.queued_states() as u64;
            ex.stop = Some(Verdict::NoNextAction);
            return Err(Error::stop());
        }
        m.heap.reset();
        ex.initial = false;
        ex.warnings.clone_from(&m.warnings);
        if let Some(control) = control {
            control.initial_states_done();
        }
    }
    if machines.len() > 1
        && ex.graph.is_some()
        && ex.candidates.is_none()
        && ex.distributed.is_none()
        && ex.checkpoint.is_none()
        && graph_schedule::inline_initial_frontier(plan, ex.stats.distinct)
    {
        machines.truncate(1);
        ex.metrics.inline_graph_roots = Some(ex.stats.distinct);
    }
    let parallel = machines.len() > 1 || ex.candidates.is_some() || ex.distributed.is_some();
    checkpoint::boundary(ex)?;
    reclaim::boundary(machines, ex, store, permanent, control)?;
    let mut blocks = ex.packed.as_mut().map(std::mem::take);
    let mut cur = std::mem::take(&mut ex.next);
    let mut cur_originals = std::mem::take(&mut ex.next_originals);
    let mut cur_ids = std::mem::take(&mut ex.next_ids);
    let mut cur_span = std::mem::take(&mut ex.next_span);
    ex.advance_frontier()?;
    let mut wave_workers = parallel::WaveWorkers::default();
    let mut generated_before = 0;
    let mut previous_sources = 0;
    if nvars == 0 {
        return Ok(());
    }
    loop {
        let states = ex.frontier.as_ref().map_or_else(
            || resident::len(blocks.as_deref(), &cur, nvars),
            storage::Frontiers::current_len,
        );
        if states == 0 {
            break;
        }
        if (ex.graph.is_some() || ex.checkpoint.is_some())
            && ex.frontier.is_none()
            && cur_originals.len() != cur.len()
        {
            return Err(Error::internal(
                "capture frontier original/identity row mismatch",
            ));
        }
        ex.level += 1;
        ex.expanded = true;
        // Claims are sized from the previous level's successors.
        let estimate = usize::try_from(ex.stats.generated - generated_before).unwrap_or(1 << 20);
        generated_before = ex.stats.generated;
        let level_started = Instant::now();
        let mut expand_time = std::time::Duration::ZERO;
        // The parallel level is expanded and committed a chunk of states at
        // a time, so that phase 1 buffers one chunk's successors, not the
        // level's. A chunk's commit fills the seen set before the
        // next chunk is expanded, which reads it as an earlier level's.
        let chunk = ex.graph.as_deref().map_or_else(
            || safety_wave(machines.len(), previous_sources, estimate),
            |sink| sink.max_expansion_units().max(1),
        );
        if ex.checkpoint.is_none() && ex.distributed.is_none() {
            previous_sources = states;
        }
        let chunk = if ex.candidates.is_some() {
            machines.len().max(1)
        } else {
            chunk
        };
        let chunk = ex
            .distributed
            .map_or(chunk, |coordinator| chunk.min(coordinator.width()));
        let chunk = if ex.frontier.is_some() {
            chunk.min(FRONTIER_CHUNK_STATES)
        } else {
            chunk
        };
        let mut expanded: Option<Vec<Option<parallel::Expanded>>> = None;
        let mut received: Option<Vec<Option<distributed::Received>>> = None;
        let mut decoded = storage::Chunk::default();
        let mut base = 0;
        for k in 0..states {
            if k % chunk == 0 {
                // All workers have joined and committed. Independent chunks
                // on disk carry the complete DAGs of the unread sources.
                if k != 0
                    && ex.candidate_storage.independent_frontier
                    && let Err(error) = reclaim::boundary(machines, ex, store, permanent, control)
                {
                    ex.stats.left_on_queue = (states - k + ex.queued_states()) as u64;
                    ex.stop = Some(Verdict::Budget);
                    return Err(error);
                }
                let queued = ex.queued_states();
                if let Some(sealed) = blocks.as_ref().filter(|sealed| !sealed.is_empty())
                    && let Err(error) = resident::read(
                        sealed,
                        &cur,
                        nvars,
                        k..(k + chunk).min(states),
                        &mut decoded.identity,
                    )
                {
                    ex.stats.left_on_queue = (states - k + queued) as u64;
                    return Err(error);
                }
                if let Some(frontier) = &mut ex.frontier {
                    decoded = match frontier.chunk(k, (k + chunk).min(states), ex.poll) {
                        Ok(Some(decoded)) => decoded,
                        Ok(None) => {
                            ex.stats.left_on_queue = (states - k + queued) as u64;
                            ex.stop = Some(Verdict::Budget);
                            return Err(Error::stop());
                        }
                        Err(error) => {
                            ex.stats.left_on_queue = (states - k + queued) as u64;
                            return Err(error);
                        }
                    };
                }
            }
            let local = k % chunk;
            let compressed = blocks.as_ref().is_some_and(|b| !b.is_empty());
            let state = if ex.frontier.is_some() || compressed {
                &decoded.identity[local * nvars..(local + 1) * nvars]
            } else {
                &cur[k * nvars..(k + 1) * nvars]
            };
            // A one-source level has no parallelism to exploit. Evaluate it directly
            // so a demanded diagnostic is visible even if that source hits a budget.
            // A level with fewer states than workers cannot occupy the pool either,
            // and on a deep, narrow graph waking the workers for it costs more than
            // its expansion (#1916), so it is evaluated directly too, in position
            // order, as a one-worker search evaluates every level.
            let inline = parallel
                && ((ex.metrics.ordered_print_workers.is_some() && states == 1)
                    || narrow_level(
                        states,
                        machines.len(),
                        ex.candidates.is_some(),
                        ex.distributed.is_some(),
                    ));
            if parallel && !inline && k % chunk == 0 {
                let started = Instant::now();
                let end = (k + chunk).min(states);
                let mut metrics = Metrics::default();
                let r = if let Some(coordinator) = ex.distributed {
                    coordinator
                        .expand(
                            plan,
                            machines[0].heap.store(),
                            if ex.frontier.is_some() {
                                &decoded.original
                            } else {
                                &cur[k * nvars..end * nvars]
                            },
                            &ex.seen,
                            ex.level - 1,
                            ex.poll,
                        )
                        .map(|work| {
                            received = Some(work);
                            Vec::new()
                        })
                } else {
                    parallel::expand_level(
                        plan,
                        machines,
                        if ex.frontier.is_some() {
                            &decoded.original
                        } else if compressed {
                            &decoded.identity
                        } else if ex.graph.is_some() || ex.checkpoint.is_some() {
                            &cur_originals[k * nvars..end * nvars]
                        } else {
                            &cur[k * nvars..end * nvars]
                        },
                        nvars,
                        &ex.seen,
                        ex.opts,
                        ex.action_index.as_ref(),
                        ex.checkpoint.is_some(),
                        ex.graph
                            .as_deref()
                            .map(graph::GraphSink::max_successors_per_unit),
                        ex.candidates
                            .as_ref()
                            .map(|account| (&ex.candidate_storage, account)),
                        ex.poll,
                        &mut wave_workers,
                        estimate.saturating_mul(end - k) / states.max(1),
                        &mut metrics,
                    )
                };
                ex.metrics.wave_thread_shortage |= metrics.wave_thread_shortage;
                ex.metrics.max_wave_workers =
                    ex.metrics.max_wave_workers.max(metrics.max_wave_workers);
                if let Some(width) = &mut ex.metrics.ordered_print_workers {
                    *width = (*width).max(metrics.max_wave_workers);
                }
                let r = match r {
                    Ok(r) => r,
                    Err(error) => {
                        ex.stats.left_on_queue = (states - k + ex.queued_states()) as u64;
                        return Err(error);
                    }
                };
                ex.metrics.action_slots += metrics.action_slots;
                ex.metrics.action_candidates += metrics.action_candidates;
                ex.metrics.conjuncts_total += metrics.conjuncts_total;
                ex.metrics.conjuncts_skipped += metrics.conjuncts_skipped;
                ex.metrics.discarded_before_intern += metrics.discarded_before_intern;
                expand_time += started.elapsed();
                if let Some(disk) = &mut ex.disk
                    && !disk.prefetch(
                        r.iter()
                            .flatten()
                            .flat_map(|source| source.occs.iter())
                            .filter_map(|(_, occ)| match occ {
                                parallel::Occ::Old { key, .. }
                                | parallel::Occ::Cand { key, .. } => Some(*key),
                                _ => None,
                            }),
                        ex.poll,
                    )
                {
                    ex.stats.left_on_queue = (states - k + ex.queued_states()) as u64;
                    ex.stop = Some(Verdict::Budget);
                    return Err(Error::stop());
                }
                expanded = if received.is_some() { None } else { Some(r) };
                base = k;
            }
            let Some(m) = machines.first_mut() else {
                return Err(Error::internal("no core machine"));
            };
            let have_expansion = expanded.is_some() || received.is_some();
            let mut remote_expansion = if let Some(work) = received
                .as_mut()
                .and_then(|work| work.get_mut(k - base))
                .and_then(Option::take)
            {
                let Some(coordinator) = ex.distributed else {
                    return Err(Error::internal("remote result without its coordinator"));
                };
                let started = Instant::now();
                let mut metrics = Metrics::default();
                let imported = coordinator.import(work, plan, &mut m.heap, ex.poll, &mut metrics);
                let imported = match imported {
                    Ok(imported) => imported,
                    Err(error) => {
                        ex.stats.left_on_queue = (states - k + ex.queued_states()) as u64;
                        return Err(error);
                    }
                };
                ex.metrics.action_slots += metrics.action_slots;
                ex.metrics.action_candidates += metrics.action_candidates;
                ex.metrics.conjuncts_total += metrics.conjuncts_total;
                ex.metrics.conjuncts_skipped += metrics.conjuncts_skipped;
                ex.metrics.discarded_before_intern += metrics.discarded_before_intern;
                expand_time += started.elapsed();
                Some(imported)
            } else {
                None
            };
            let res = remote_expansion.as_mut().or_else(|| {
                expanded
                    .as_mut()
                    .and_then(|all| all.get_mut(k - base).and_then(Option::as_mut))
            });
            // Phase 1 polled the budget before each state it expanded, and
            // stopped before this one if it ran out.
            let exhausted = if have_expansion {
                res.is_none()
            } else {
                (ex.poll)()
            };
            if exhausted {
                ex.stats.left_on_queue = (states - k + ex.queued_states()) as u64;
                ex.stop = Some(Verdict::Budget);
                return Err(Error::stop());
            }
            // An exact VIEW collision or unread disk key may make a speculative
            // invariant check unnecessary. Only ordered evaluation can publish its
            // prints, warnings or faults. Discard the whole source before commit.
            let ordered_effects = ex.disk.is_some() || ex.metrics.ordered_print_workers.is_some();
            let res = res.filter(|result| {
                !(result.deferred_print || (ordered_effects && result.needs_ordered_evaluation()))
            });
            let reexecute = inline || (have_expansion && res.is_none());
            if reexecute {
                m.warnings.clone_from(&ex.warnings);
            }
            let source = if ex.frontier.is_some() {
                &decoded.original[local * nvars..(local + 1) * nvars]
            } else if ex.graph.is_some() || ex.checkpoint.is_some() {
                cur_originals
                    .get(k * nvars..(k + 1) * nvars)
                    .ok_or_else(|| Error::internal("capture source original row missing"))?
            } else {
                state
            };
            let orbit_size = if let (Some(Ok(census)), Some(symmetry)) =
                (&mut ex.metrics.orbit_census, &plan.symmetry)
            {
                match symmetry.orbit_size(&mut m.heap, source) {
                    Ok(size) => {
                        *census.sizes.entry(size).or_default() += 1;
                        Some(size)
                    }
                    Err(error) => {
                        ex.metrics.orbit_census = Some(Err(error.message().to_owned()));
                        None
                    }
                }
            } else {
                None
            };
            m.s0.copy_from_slice(source);
            let level = i64::try_from(ex.level - 1).unwrap_or(i64::MAX);
            if res.is_none() {
                start_stream(m, plan, Some(source))?;
                m.level = level;
            }
            if let Some(r) = reservoir.as_deref_mut() {
                r.offer(source, level);
            }
            ex.cur_id = if ex.frontier.is_some() {
                decoded.ids.get(local).copied()
            } else if blocks.is_some() {
                Some(cur_span.get(k)?)
            } else {
                cur_ids.get(k).copied()
            };
            ex.emitted = 0;
            let r = match res {
                Some(res) => ex.commit(m, res),
                None => run_actions(m, ex, &plan.next, code),
            }
            .map_err(|e| generator_error(m, ex, state, e));
            if let (Some(roots), Some(id)) = (&mut ex.initial_roots, ex.cur_id) {
                roots.expanded(id, ex.emitted, r.is_ok())?;
            }
            if reexecute {
                ex.warnings.clone_from(&m.warnings);
            }
            if r.is_err()
                && ex
                    .failure
                    .as_ref()
                    .is_some_and(|failure| matches!(failure.site, Site::Next(_)))
            {
                let row_left = (states - k - 1 + ex.queued_states()) as u64;
                source_row(m, ex, state, row_left, true)?;
            }
            if r.is_err()
                && let Some(f) = &ex.failure
                && f.site_resumes()
            {
                // TLC's call-stack replay (`ending.rs`).
                if plan.effects.draws {
                    return Err(Error::unsupported(
                        "TLC's replay after a failing check, in a specification that draws (RandomElement) (M1 core)",
                    ));
                }
                if plan.effects.level {
                    return Err(Error::unsupported(
                        "TLC's replay after a failing check, in a specification that uses TLCGet(\"level\") (M1 core)",
                    ));
                }
                // The search ends here; the graph has no part in the replay.
                ex.graph = None;
                let ordinal = ex.emitted - 1;
                let saved = std::mem::take(&mut m.warnings);
                // The search has printed these lines already (D-090).
                let printed = m.printed.len();
                let replay = ending::replay_after(m, ex, ordinal);
                m.printed.truncate(printed);
                for w in std::mem::replace(&mut m.warnings, saved) {
                    if parallel && !ex.warnings.contains(&w) {
                        ex.warnings.push(w);
                    } else if !parallel && !m.warnings.contains(&w) {
                        m.warnings.push(w);
                    }
                }
                *replayed = Some(replay.inspect_err(|_| {
                    ex.stats.left_on_queue = (states - k - 1 + ex.queued_states()) as u64;
                })?);
            }
            if let (Some(size), Some(Ok(census))) = (orbit_size, &mut ex.metrics.orbit_census) {
                census.successors += u128::from(size) * u128::from(ex.emitted);
            }
            if let Some(all) = &mut expanded {
                all[k - base] = None;
            }
            m.heap.reset();
            let left = (states - k - 1 + ex.queued_states()) as u64;
            if let Err(e) = r {
                ex.stats.left_on_queue = left;
                return Err(e);
            }
            if ex.emitted == 0 && plan.check_deadlock {
                ex.stats.left_on_queue = left;
                ex.stop = Some(Verdict::Deadlock);
                ex.end = Some(End {
                    upto: ex.cur_id,
                    last: None,
                    expect: state.to_vec(),
                });
                return Err(Error::stop());
            }
            if let Some(id) = ex.cur_id
                && let Some(sink) = ex.graph.as_deref_mut()
                && sink.stutter(id).is_err()
            {
                ex.stats.left_on_queue = left;
                ex.stop = Some(Verdict::GraphStop);
                return Err(Error::stop());
            }
            source_row(m, ex, state, left, false)?;
        }
        level_done(ex, nvars)?;
        if !parallel {
            ex.warnings.clone_from(&machines[0].warnings);
        }
        checkpoint::boundary(ex)?;
        if parallel {
            ex.metrics.expand_time += expand_time;
            ex.metrics.commit_time += level_started.elapsed().saturating_sub(expand_time);
        }
        if let Some(b) = &mut blocks {
            b.clear();
        }
        cur.clear();
        cur_originals.clear();
        cur_ids.clear();
        // Every source-level owner is now dead. Only the next frontier and
        // permanent compiled roots may cross the Store replacement boundary.
        drop(expanded);
        drop(decoded);
        reclaim::boundary(machines, ex, store, permanent, control)?;
        std::mem::swap(&mut blocks, &mut ex.packed);
        std::mem::swap(&mut cur, &mut ex.next);
        std::mem::swap(&mut cur_originals, &mut ex.next_originals);
        std::mem::swap(&mut cur_ids, &mut ex.next_ids);
        cur_span = std::mem::take(&mut ex.next_span);
        ex.advance_frontier()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independently_growing_shards_preserve_probe_chains() {
        let mut seen = Seen::default();
        for i in 0..400_u64 {
            for tag in [0, 17, 255] {
                let k = tag << 56 | (i << 8) | 5;
                assert!(!seen.contains(k));
                assert!(seen.insert(k));
            }
        }
        for i in (0..400_u64).rev() {
            for tag in [0, 17, 255] {
                let k = tag << 56 | (i << 8) | 5;
                assert!(seen.contains(k));
                assert!(!seen.insert(k));
            }
        }
        assert_eq!(seen.len(), 1200);
        // Zero used the same reserved-slot spelling before sharding.
        assert!(seen.insert(0));
        assert!(seen.contains(1));
        assert!(!seen.insert(1));
        assert_eq!(seen.len(), 1201);
    }

    pub(super) fn frontier_plan(store: &Arc<Store>, false_invariant: bool) -> Result<Plan, Error> {
        use dive_core::plan::{Action, CompileStats, Conjunct, Effects, GNode, Node};

        let mut heap = dive_core::Heap::new(Arc::clone(store), true, false);
        let domain = heap.interval(0, 127);
        let domain = heap.intern_const(domain)?;
        let action = |name: &str, g| Action {
            name: name.into(),
            g,
            frame: 0,
            preset: Vec::new(),
        };
        Ok(Plan {
            code: Code {
                nodes: vec![
                    Node::Const(domain),
                    Node::Var(0),
                    Node::Const(Handle::FALSE),
                ],
                gnodes: vec![
                    GNode::AssignIn { var: 0, set: 0 },
                    GNode::Assign { var: 0, rhs: 1 },
                ],
                ..Code::default()
            },
            vars: vec!["x".into()],
            init: vec![action("Init", 0)],
            next: vec![action("Next", 1)],
            invariants: if false_invariant {
                vec![Check {
                    name: "Inv".into(),
                    frame: 0,
                    conjuncts: vec![Conjunct {
                        p: 2,
                        reads: 1,
                        skippable: false,
                        site: None,
                    }],
                }]
            } else {
                Vec::new()
            },
            constraints: Vec::new(),
            action_constraints: Vec::new(),
            implied_inits: Vec::new(),
            implied_actions: Vec::new(),
            check_deadlock: true,
            symmetry: None,
            effects: Effects::default(),
            view: None,
            stats: CompileStats::default(),
            bound_preset: Vec::new(),
            startup_assumptions: Vec::new(),
            startup_assumption_false: None,
            startup_searched: None,
        })
    }

    #[test]
    fn one_shot_cancellation_during_disk_insert_cannot_complete_a_partial_search()
    -> Result<(), Error> {
        use dive_core::plan::Node;
        use std::sync::atomic::{AtomicUsize, Ordering};

        let store = Arc::new(Store::new(true));
        let mut plan = frontier_plan(&store, false)?;
        let mut heap = dive_core::Heap::new(Arc::clone(&store), true, false);
        let hot_limit = 262_144;
        let domain = heap.interval(0, hot_limit + 1);
        plan.code.nodes[0] = Node::Const(heap.intern_const(domain)?);
        let calls = AtomicUsize::new(0);
        // Each Init state polls once. The next poll follows a full hot set
        // and occurs inside flush, before the first replacement is published.
        let poll = || calls.fetch_add(1, Ordering::Relaxed) == 262_145;
        let out = explore_with_storage(
            &plan,
            &store,
            Config {
                opts: Opts::default(),
                workers: 1,
                warn: true,
                max_states: None,
                max_depth: None,
                sample: None,
            },
            &poll,
            None,
            None,
            &storage::Storage {
                seen_disk: Some(storage::DiskOptions {
                    partitioned: true,
                    ..Default::default()
                }),
                ..Default::default()
            },
        );
        assert_eq!(out.verdict, Verdict::Budget);
        assert_eq!(
            (
                out.stats.generated,
                out.stats.distinct,
                out.stats.left_on_queue
            ),
            (262_145, 262_144, 262_144)
        );
        assert!(out.trace.is_none());
        assert!(
            out.metrics
                .storage
                .seen
                .is_some_and(|facts| !facts.audit_completed
                    && facts.after_cleanup.is_some_and(|s| s.cleanup_completed))
        );
        Ok(())
    }

    #[test]
    fn zero_width_frontier_agrees_with_the_resident_search() -> Result<(), Error> {
        use dive_core::plan::{GNode, Node};
        let mut store = Arc::new(Store::new(true));
        let mut plan = frontier_plan(&store, false)?;
        plan.vars.clear();
        plan.code.nodes = vec![Node::Const(Handle::TRUE), Node::Const(Handle::FALSE)];
        plan.code.gnodes = vec![GNode::Guard(0), GNode::Guard(1)];
        let mut reference = None;
        for workers in [1, 4] {
            for frontier_memory_bytes in [None, Some(0)] {
                let out = explore_owned(
                    &plan,
                    &mut store,
                    Config {
                        opts: dive_core::Opts::default(),
                        max_states: None,
                        max_depth: None,
                        workers,
                        warn: true,
                        sample: None,
                    },
                    &|| false,
                    None,
                    &storage::Storage {
                        frontier_memory_bytes,
                        ..storage::Storage::default()
                    },
                    None,
                    None,
                );
                assert_eq!(out.verdict, Verdict::Success);
                assert_eq!(out.stats.generated, 1);
                assert_eq!(out.stats.distinct, 1);
                assert_eq!(*reference.get_or_insert(out.stats), out.stats);
            }
        }
        Ok(())
    }

    #[derive(Clone, Copy, Debug)]
    enum FrontierFault {
        Corrupt,
        Missing,
        Cleanup,
    }

    #[allow(
        clippy::unwrap_used,
        clippy::too_many_lines,
        reason = "fault mutation and real explorer outcome remain in one deterministic control"
    )]
    fn frontier_fault(
        tlc: bool,
        exact: bool,
        workers: usize,
        initial_violation: bool,
        fault: FrontierFault,
    ) {
        use std::fs;
        use std::io::{Seek, SeekFrom, Write};
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let directory = std::env::temp_dir().join(format!(
            "dive-frontier-explorer-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        let store = Arc::new(Store::with_semantics(
            true,
            if tlc {
                dive_core::Semantics::tlc()
            } else {
                dive_core::Semantics::default()
            },
        ));
        let plan = frontier_plan(&store, initial_violation).unwrap();
        let calls = AtomicUsize::new(0);
        let injected = AtomicBool::new(false);
        let trigger = if initial_violation { 1 } else { 129 };
        let poll = || {
            if calls.fetch_add(1, Ordering::Relaxed) == trigger {
                let owned = fs::read_dir(&directory)
                    .unwrap()
                    .next()
                    .unwrap()
                    .unwrap()
                    .path();
                match fault {
                    FrontierFault::Corrupt => {
                        let mut file = fs::OpenOptions::new()
                            .write(true)
                            .open(owned.join("states"))
                            .unwrap();
                        file.seek(SeekFrom::End(-1)).unwrap();
                        file.write_all(&[255]).unwrap();
                    }
                    FrontierFault::Missing => fs::remove_file(owned.join("states")).unwrap(),
                    FrontierFault::Cleanup => {
                        fs::rename(&owned, directory.join("moved")).unwrap();
                        fs::write(owned, b"blocks directory cleanup").unwrap();
                    }
                }
                injected.store(true, Ordering::Relaxed);
            }
            false
        };
        let out = explore_with_storage(
            &plan,
            &store,
            Config {
                opts: Opts::default(),
                max_states: None,
                max_depth: None,
                workers,
                warn: true,
                sample: None,
            },
            &poll,
            None,
            None,
            &storage::Storage {
                exact,
                frontier_memory_bytes: Some(0),
                frontier_directory: Some(directory.clone()),
                ..storage::Storage::default()
            },
        );
        assert!(injected.load(Ordering::Relaxed), "{fault:?}");
        assert!(
            matches!(out.verdict, Verdict::Internal { .. }),
            "{fault:?}: {:?}",
            out.verdict
        );
        assert!(
            out.trace.is_none(),
            "corrupt storage must clear a deciding word"
        );
        let failures = &out.metrics.storage.frontier.failures;
        assert_ne!(failures.as_slice(), [] as [String; 0]);
        let expected = match fault {
            FrontierFault::Corrupt => "checksum",
            FrontierFault::Missing => "open record",
            FrontierFault::Cleanup => "cleanup",
        };
        assert!(
            failures.iter().any(|message| message.contains(expected)),
            "{failures:?}"
        );
        if initial_violation {
            let usage = &out.metrics.storage.frontier;
            assert_eq!(
                usage.deciding_event_before_failure.as_deref(),
                Some("invariant-violation")
            );
            assert_eq!(
                usage.deciding_property_before_failure.as_deref(),
                Some("Inv")
            );
        }
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn corrupt_read_and_cleanup_failures_prevent_success_and_counterexample_certification() {
        for tlc in [false, true] {
            for exact in [false, true] {
                for workers in [1, 4, 8] {
                    for initial in [false, true] {
                        for fault in [
                            FrontierFault::Corrupt,
                            FrontierFault::Missing,
                            FrontierFault::Cleanup,
                        ] {
                            frontier_fault(tlc, exact, workers, initial, fault);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn cancellation_during_trace_leaves_no_word_or_storage_error() -> Result<(), Error> {
        use std::sync::atomic::{AtomicUsize, Ordering};

        let store = Arc::new(Store::new(true));
        let plan = frontier_plan(&store, true)?;
        let calls = AtomicUsize::new(0);
        // The deciding Init emission is the first poll. Stop at the first
        // reconstruction checkpoint, after the candidate is known.
        let poll = || calls.fetch_add(1, Ordering::Relaxed) == 1;
        let out = explore(
            &plan,
            &store,
            Config {
                opts: Opts::default(),
                max_states: None,
                max_depth: None,
                workers: 1,
                warn: true,
                sample: None,
            },
            &poll,
        );
        assert_eq!(out.verdict, Verdict::TraceBudget);
        assert_eq!(out.stats.generated, 1);
        assert!(out.trace.is_none());
        assert_eq!(out.metrics.storage.predecessor_failures, [] as [String; 0]);
        assert_eq!(calls.load(Ordering::Relaxed), 2);
        Ok(())
    }

    #[test]
    #[allow(
        clippy::unwrap_used,
        reason = "owned cancellation during final frontier validation"
    )]
    fn validation_cancellation_is_a_budget_stop_without_storage_failure_or_word() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        for initial_violation in [false, true] {
            for workers in [1, 4, 8] {
                let store = Arc::new(Store::new(true));
                let plan = frontier_plan(&store, initial_violation).unwrap();
                // One Init and one trace checkpoint precede final validation
                // for a deciding initial word. Otherwise there are 128 Init,
                // one decoded chunk and 128 expansions before validation.
                let trigger = if initial_violation { 2 } else { 257 };
                let calls = AtomicUsize::new(0);
                let poll = || calls.fetch_add(1, Ordering::Relaxed) >= trigger;
                let out = explore_with_storage(
                    &plan,
                    &store,
                    Config {
                        opts: Opts::default(),
                        max_states: None,
                        max_depth: None,
                        workers,
                        warn: true,
                        sample: None,
                    },
                    &poll,
                    None,
                    None,
                    &storage::Storage {
                        frontier_memory_bytes: Some(0),
                        ..storage::Storage::default()
                    },
                );
                assert_eq!(out.verdict, Verdict::Budget);
                assert!(out.trace.is_none());
                assert_eq!(out.metrics.storage.frontier.failures, [] as [String; 0]);
                assert_eq!(calls.load(Ordering::Relaxed), trigger + 1);
                assert_eq!(out.metrics.storage.frontier.retained_bytes, 0);
            }
        }
    }

    #[test]
    #[allow(
        clippy::unwrap_used,
        reason = "deterministic owned budget and spilled-frontier control"
    )]
    fn budget_stop_closes_an_unread_spilled_frontier_without_validation_polls() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        for tlc in [false, true] {
            for exact in [false, true] {
                for workers in [1, 4, 8] {
                    let store = Arc::new(Store::with_semantics(
                        true,
                        if tlc {
                            dive_core::Semantics::tlc()
                        } else {
                            dive_core::Semantics::default()
                        },
                    ));
                    let plan = frontier_plan(&store, false).unwrap();
                    let calls = AtomicUsize::new(0);
                    let poll = || calls.fetch_add(1, Ordering::Relaxed) >= 128;
                    let out = explore_with_storage(
                        &plan,
                        &store,
                        Config {
                            opts: Opts::default(),
                            max_states: None,
                            max_depth: None,
                            workers,
                            warn: true,
                            sample: None,
                        },
                        &poll,
                        None,
                        None,
                        &storage::Storage {
                            exact,
                            frontier_memory_bytes: Some(0),
                            ..storage::Storage::default()
                        },
                    );
                    assert_eq!(out.verdict, Verdict::Budget);
                    assert_eq!(
                        out.stats,
                        Stats {
                            generated: 128,
                            distinct: 128,
                            depth: 1,
                            left_on_queue: 128,
                            initial_generated: 128
                        }
                    );
                    assert!(out.trace.is_none());
                    assert_eq!(
                        calls.load(Ordering::Relaxed),
                        129,
                        "cleanup must not scan/poll the unread queue"
                    );
                    assert!(out.metrics.storage.frontier.spilled_bytes > 0);
                    assert_eq!(out.metrics.storage.frontier.retained_bytes, 0);
                    assert_eq!(out.metrics.storage.frontier.failures, [] as [String; 0]);
                }
            }
        }
    }

    #[test]
    fn impossible_capture_growth_is_fallible_without_modifying_retained_payload() {
        let mut values = vec![Handle::EMPTY];
        let capacity = values.capacity();
        assert!(capture_reserve(&mut values, usize::MAX).is_err());
        assert_eq!(values, [Handle::EMPTY]);
        assert_eq!(values.capacity(), capacity);
    }

    /// An invariant whose own frame forces a thunk to a transient (a
    /// definition built per checked state, as `Corpus` in
    /// `LeastCircularSubstring`) still frees the check's transients once each
    /// initial state is accepted: the thunk's slot leaves the frame with the
    /// check. Before, every initial state's copy was held until `Init` ended.
    #[test]
    #[allow(clippy::unwrap_used, reason = "deterministic explorer control")]
    fn invariant_frame_thunks_do_not_hold_initial_transients() {
        use dive_core::plan::{Action, CompileStats, Conjunct, Effects, GNode, Node};

        const WIDTH: usize = 64;
        const STATES: u64 = 128;
        let store = Arc::new(Store::new(false));
        let mut heap = dive_core::Heap::new(Arc::clone(&store), false, false);
        let domain = heap.interval(0, 127);
        let domain = heap.intern_const(domain).unwrap();
        let action = |name: &str, g| Action {
            name: name.into(),
            g,
            // A live action frame below the check's.
            frame: 1,
            preset: Vec::new(),
        };
        let plan = Plan {
            code: Code {
                nodes: vec![
                    Node::Const(domain),
                    Node::Var(0),
                    // A tuple built from the checked state: always transient.
                    Node::Tuple(vec![1; WIDTH].into_boxed_slice()),
                    Node::Lazy { slot: 0, body: 2 },
                    // Two reads of the slot: `Eq(3, 3)` would evaluate the
                    // one plan once (by Leibniz), leaving no read to hit.
                    Node::Eq(3, 5),
                    Node::Lazy { slot: 0, body: 2 },
                ],
                gnodes: vec![
                    GNode::AssignIn { var: 0, set: 0 },
                    GNode::Assign { var: 0, rhs: 1 },
                ],
                ..Code::default()
            },
            vars: vec!["x".into()],
            init: vec![action("Init", 0)],
            next: vec![action("Next", 1)],
            invariants: vec![Check {
                name: "Inv".into(),
                frame: 1,
                conjuncts: vec![Conjunct {
                    p: 4,
                    reads: 1,
                    skippable: false,
                    site: None,
                }],
            }],
            constraints: Vec::new(),
            action_constraints: Vec::new(),
            implied_inits: Vec::new(),
            implied_actions: Vec::new(),
            check_deadlock: true,
            symmetry: None,
            effects: Effects::default(),
            view: None,
            stats: CompileStats::default(),
            bound_preset: Vec::new(),
            startup_assumptions: Vec::new(),
            startup_assumption_false: None,
            startup_searched: None,
        };
        let out = explore(
            &plan,
            &store,
            Config {
                opts: Opts::default(),
                max_states: None,
                max_depth: None,
                workers: 1,
                warn: true,
                sample: None,
            },
            &|| false,
        );
        assert_eq!(out.verdict, Verdict::Success);
        assert_eq!(out.stats.distinct, STATES);
        assert_eq!(out.metrics.thunks, (STATES, STATES));
        // One state's tuple at a time, not one per initial state.
        let (_, handles) = out.metrics.arena_peak;
        assert!(
            handles < 4 * WIDTH,
            "arena peak of {handles} handles holds the initial states' check transients"
        );
    }

    #[test]
    fn replay_checks_compound_values_without_hashconsing() -> Result<(), Error> {
        let store = Arc::new(Store::new(false));
        let mut heap = dive_core::Heap::new(Arc::clone(&store), false, false);
        let one = heap.int_from_i64(1);
        let two = heap.int_from_i64(2);
        let a = heap.tuple(&[one]);
        let a = heap.intern(a)?;
        let equal = heap.tuple(&[one]);
        let equal = heap.intern(equal)?;
        let different = heap.tuple(&[two]);
        let different = heap.intern(different)?;
        assert_ne!(a, equal, "the control must allocate distinct handles");
        assert!(replay_values_match(&store, &[a], &[equal]));
        assert!(!replay_values_match(&store, &[a], &[different]));
        assert!(!replay_values_match(&store, &[a], &[equal, equal]));
        assert!(!replay_values_match(&store, &[], &[equal]));
        let nested_a = heap.tuple(&[a]);
        let nested_a = heap.intern(nested_a)?;
        let nested_equal = heap.tuple(&[equal]);
        let nested_equal = heap.intern(nested_equal)?;
        let nested_different = heap.tuple(&[different]);
        let nested_different = heap.intern(nested_different)?;
        assert!(replay_values_match(&store, &[nested_a], &[nested_equal]));
        assert!(!replay_values_match(
            &store,
            &[nested_a],
            &[nested_different]
        ));
        Ok(())
    }

    #[test]
    fn seen_set_inserts_and_grows() {
        let mut s = Seen::default();
        for k in 0..200_000u64 {
            assert!(s.insert(k.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
        }
        assert_eq!(s.len(), 200_000);
        assert!(!s.insert(0));
        assert!(s.contains(5u64.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
        assert!(!s.contains(7));
    }

    #[test]
    fn safety_waves_use_completed_sources_and_keep_the_requested_workers() {
        assert_eq!(super::safety_wave(8, 0, 100_000), 1024);
        assert_eq!(super::safety_wave(1, 1, 100_000), 128);
        assert_eq!(super::safety_wave(8, 1000, 4000), 1024);
        assert_eq!(super::safety_wave(8, 2, 4097), 31);
        assert_eq!(super::safety_wave(8, 2, usize::MAX), 8);
    }
}
