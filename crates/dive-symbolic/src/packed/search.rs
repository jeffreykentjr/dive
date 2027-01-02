//! Exact breadth-first search of a packed program on a dense bitset.
//!
//! The Python engine compiles the program into a worker binary and runs it
//! (`packed_worker.rs.in`, `search`); this module is that search, in
//! process and without a toolchain (#1411). [`search`] gives the worker's
//! report as a typed [`Outcome`]; [`Outcome::row`] writes it as the worker's
//! JSON object, which is what `compiled.py` reads.
//!
//! # The search
//!
//! A program of more than 32 bits without two symmetric lanes has no dense
//! index ([`Program::membership_bits`] is 0): its membership is a hash set of
//! rows, bounded by the caller's row limit ([`search_within`]).
//!
//! Otherwise the membership bitset has one bit per orbit index
//! ([`super::rank::identity`]): [`Program::membership_bits`] bits, allocated with
//! `try_reserve_exact`, so a bitset the machine cannot hold stops the run
//! ([`BITSET_EXHAUSTED`]) instead of aborting it. Each layer expands the
//! canonical rows of the previous one. A layer of more than [`PARALLEL_ROWS`]
//! rows is cut into `workers` contiguous chunks expanded on scoped threads
//! that share the bitset; the first chunk runs on the calling thread. The
//! set of rows a layer admits does not depend on the chunking, so the counts
//! and findings are the same at every worker count; only the order of the
//! next layer and [`Counts::workers_used`] are not.
//!
//! A whole layer is always expanded before a finding is reported, so that
//! two different invariants failing on the same layer are seen as
//! [`Failed::Several`] at every worker count. A successor without an orbit
//! rank is checked against the invariants: if it violates one it is that
//! finding, and if it satisfies all of them the run ends with
//! [`RANK_MISSING`].
//!
//! The cancel hook of the [`Limits`] is polled every [`CHUNK`] expanded rows
//! on every thread.
//!
//! Ported from `search`, `Search` and `found` of
//! `scripts/symbolic/packed_worker.rs.in`.

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, PoisonError};
use std::thread;

use super::checked::{self, CheckedProgram, Failure};
use super::graph::{Layer, Reached};
use super::lower::WeightedProgram;
use super::mask;
use super::permutation;
use super::program::{Action, Program, Property};
use super::rank::RANK_MISSING;
use super::word::Packed;
use crate::bdd::{Bdd, Manager};
use crate::error::{Error, LayoutExit, StopReason};
use crate::limits::Limits;
use crate::model::Cx;
use crate::path;
use crate::pyjson::Json;
use crate::report::Row;

/// A layer of more rows than this is expanded on `workers` threads.
pub const PARALLEL_ROWS: usize = 4096;

/// Rows expanded between two polls of the cancel hook.
pub const CHUNK: usize = 1024;

/// The stop reason when the membership bitset cannot be allocated (the
/// worker's exit 4, which `compiled.py` raises as `Stopped`).
pub const BITSET_EXHAUSTED: &str = "compiled state bitset exceeds available memory";

/// The stop reason when a layer or a witness path cannot grow.
pub const MEMORY_EXHAUSTED: &str = "memory exhausted";

/// The highest worker count `compiled.py` passes to the worker.
pub const MAX_WORKERS: u8 = 8;

/// Which invariants failed on the finding layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Failed {
    /// Every violating state of the layer fails this invariant first, by
    /// its index in the model's `properties`.
    One(usize),
    /// States of the layer fail different invariants first: the worker's
    /// `"property_index": null` beside a nonzero `invariant_depth`.
    Several,
}

impl Failed {
    /// The worker's `found`: the invariants of two parts of one layer.
    fn merge(left: Option<Self>, right: Option<Self>) -> Option<Self> {
        match (left, right) {
            (Some(a), Some(b)) if a != b => Some(Self::Several),
            _ => left.or(right),
        }
    }

    /// The invariant's index, when it is one.
    #[must_use]
    pub const fn index(self) -> Option<usize> {
        match self {
            Self::One(index) => Some(index),
            Self::Several => None,
        }
    }
}

/// An invariant violation found by the search.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Violation {
    /// The number of states on a shortest path to a violating state: 1 for
    /// an initial state.
    pub depth: u64,
    /// The invariant or invariants that fail there.
    pub failed: Failed,
}

/// The counts of a search that found nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Counts {
    /// Successor rows generated, including the enabled `Init` witnesses.
    pub generated: u64,
    /// Distinct orbits reached.
    pub distinct: u64,
    /// The number of layers expanded.
    pub depth: u64,
    /// Enabled `Init` witnesses ([`Program::initial_generated`]).
    pub initial_generated: u64,
    /// The largest number of threads one layer used.
    pub workers_used: u64,
}

/// What the search found.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Outcome {
    /// No reachable state violates an invariant or deadlocks.
    Success(Counts),
    /// The first layer with a violation or a deadlock (the worker's exit 5).
    /// Both can be present: the deadlock is a state of the layer expanded,
    /// the violation a state of the next.
    Finding {
        /// The invariant violation, if any.
        invariant: Option<Violation>,
        /// The depth of a deadlocked state, if any.
        deadlock: Option<u64>,
    },
    /// The first layer with a finding, when an implied initial predicate or
    /// action property is among them.
    Property(PropertyFinding),
}

/// The findings of a layer that breaks a configured property.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PropertyFinding {
    /// The implied initial predicates an initial state breaks, by their
    /// position in the model's `init_properties`. Its depth is 1.
    pub initial: Option<Failed>,
    /// The action properties a step breaks, by their position in the
    /// document's `step_properties`, and the depth of the step's target.
    pub step: Option<Violation>,
    /// The invariant violation of the same layer, if any.
    pub invariant: Option<Violation>,
    /// The depth of a deadlocked state, if any.
    pub deadlock: Option<u64>,
}

impl Outcome {
    /// The worker's JSON object, with its keys in its order:
    /// `generated, distinct, depth, initial_generated, workers_used` on
    /// success, else `invariant_depth, deadlock_depth, property_index`, with
    /// 0 for an absent depth and `null` for no single invariant.
    ///
    /// ```
    /// use dive_symbolic::packed::search::{Failed, Outcome, Violation};
    ///
    /// let finding = Outcome::Finding {
    ///     invariant: Some(Violation { depth: 2, failed: Failed::Several }),
    ///     deadlock: None,
    /// };
    /// assert_eq!(
    ///     finding.row().dumps()?,
    ///     r#"{"invariant_depth": 2, "deadlock_depth": 0, "property_index": null}"#
    /// );
    /// # Ok::<(), dive_symbolic::Error>(())
    /// ```
    #[must_use]
    pub fn row(&self) -> Row {
        let mut row = Row::new();
        match *self {
            Self::Success(counts) => {
                row.insert("generated", counts.generated)
                    .insert("distinct", counts.distinct)
                    .insert("depth", counts.depth)
                    .insert("initial_generated", counts.initial_generated)
                    .insert("workers_used", counts.workers_used);
            }
            Self::Finding {
                invariant,
                deadlock,
            } => {
                let property = invariant
                    .and_then(|violation| violation.failed.index())
                    .map_or(Json::Null, |index| {
                        Json::from(u64::try_from(index).unwrap_or(u64::MAX))
                    });
                row.insert(
                    "invariant_depth",
                    invariant.map_or(0, |violation| violation.depth),
                )
                .insert("deadlock_depth", deadlock.unwrap_or(0))
                .insert("property_index", property);
            }
            Self::Property(found) => {
                row.insert("initial_depth", u64::from(found.initial.is_some()))
                    .insert("step_depth", found.step.map_or(0, |step| step.depth))
                    .insert(
                        "invariant_depth",
                        found.invariant.map_or(0, |violation| violation.depth),
                    )
                    .insert("deadlock_depth", found.deadlock.unwrap_or(0));
            }
        }
        row
    }
}

/// The bytes of the membership bitset of `program`, which [`search`]
/// allocates before its first state.
///
/// ```
/// use dive_symbolic::packed::program::Program;
/// use dive_symbolic::packed::search::bitset_bytes;
///
/// # let program: Program = Program {
/// #     bits: Vec::new(), word: 32, fixed: 0, roles: 0, lane: 0, check_deadlock: true, constraint: None, escape: Vec::new(),
/// #     initial_generated: 1, initials: vec![0], actions: Vec::new(),
/// #     properties: Vec::new(), ranks: None, membership_bits: 65, decision_nodes: 0,
/// # };
/// assert_eq!(bitset_bytes(&program), 16);
/// ```
#[must_use]
pub fn bitset_bytes<W>(program: &Program<W>) -> u64 {
    program.membership_bits.div_ceil(64).saturating_mul(8)
}

/// The membership bitset's words.
fn words<W>(program: &Program<W>) -> Result<usize, Error> {
    usize::try_from(program.membership_bits.div_ceil(64)).map_err(|_| exhausted())
}

fn exhausted() -> Error {
    Error::Stopped(StopReason::Budget(BITSET_EXHAUSTED.to_owned()))
}

/// The stop of a layer or a path that cannot grow.
pub(super) fn out_of_memory() -> Error {
    Error::Stopped(StopReason::Budget(MEMORY_EXHAUSTED.to_owned()))
}

/// The worker's error for a reached state with an index outside the
/// bitset, which consistent rank tables rule out.
pub(super) fn outside() -> Error {
    Error::Bug("compiled orbit rank exceeds the membership bitset".to_owned())
}

/// The error a reached state without an orbit rank ends the run with, as
/// `compiled.py` words the worker's exit 6.
pub(super) fn rank_missing() -> Error {
    Error::Bug(format!("RuntimeError: {RANK_MISSING}"))
}

/// Pushes `item`, stopping instead of aborting when `items` cannot grow.
pub(super) fn push<T>(items: &mut Vec<T>, item: T) -> Result<(), Error> {
    if items.len() == items.capacity() {
        items.try_reserve(1).map_err(|_| out_of_memory())?;
    }
    items.push(item);
    Ok(())
}

/// The shards of a sparse membership set.
const SHARDS: usize = 64;

/// The rows reached so far, shared between the threads of a layer.
pub(super) enum Seen<W = u64> {
    /// One bit per orbit index.
    Dense(Vec<AtomicU64>),
    /// The rows themselves, at most `limit` of them.
    Sparse {
        shards: Vec<Mutex<HashSet<W>>>,
        rows: AtomicU64,
        limit: u64,
    },
}

impl<W: Packed> Seen<W> {
    /// The empty membership of `program`; `limit` bounds a sparse one.
    pub(super) fn new(program: &Program<W>, limit: u64) -> Result<Self, Error> {
        if program.membership_bits == 0 {
            return Ok(Self::Sparse {
                shards: (0..SHARDS).map(|_| Mutex::default()).collect(),
                rows: AtomicU64::new(0),
                limit,
            });
        }
        let words = words(program)?;
        let mut bits = Vec::new();
        bits.try_reserve_exact(words).map_err(|_| exhausted())?;
        bits.resize_with(words, || AtomicU64::new(0));
        Ok(Self::Dense(bits))
    }

    /// Adds the orbit index `rank`: whether it was absent (the worker's
    /// `mark`).
    pub(super) fn mark(&self, rank: W) -> Result<bool, Error> {
        match self {
            Self::Dense(bits) => {
                let rank = rank.low();
                let word = usize::try_from(rank / 64)
                    .ok()
                    .and_then(|index| bits.get(index))
                    .ok_or_else(outside)?;
                let mask = 1_u64 << (rank % 64);
                Ok(word.load(Relaxed) & mask == 0 && word.fetch_or(mask, Relaxed) & mask == 0)
            }
            Self::Sparse {
                shards,
                rows,
                limit,
            } => {
                let shard = usize::try_from(rank.mixed() >> 58)
                    .ok()
                    .and_then(|index| shards.get(index))
                    .ok_or_else(outside)?;
                let mut shard = shard.lock().unwrap_or_else(PoisonError::into_inner);
                if shard.contains(&rank) {
                    return Ok(false);
                }
                if rows.fetch_add(1, Relaxed) >= *limit {
                    return Err(exhausted());
                }
                shard.try_reserve(1).map_err(|_| out_of_memory())?;
                shard.insert(rank);
                Ok(true)
            }
        }
    }
}

/// Why a part of a layer ended early.
enum Halt {
    /// The cancel hook fired, here or on another thread.
    Canceled,
    /// An error to report.
    Error(Error),
}

/// Extra data of a lowered program, empty for a flat search.
struct RowChecks<'a, W> {
    /// Source layer, or zero for the initial emissions. Every worker
    /// gets the same depth even when it takes only part of a layer.
    depth: u64,
    weights: &'a [u64],
    steps: &'a [mask::Step<'a, W>],
    permutations: &'a [Action<W>],
    invariant: &'a [Failure],
    action: &'a [Failure],
    /// Implied initial predicates.
    initial: &'a [Property],
    /// Per action property, that no step from the row breaks it.
    unbroken: &'a [Property],
    /// Steps an `ACTION_CONSTRAINT` rejects.
    excluded: &'a [Action<W>],
}

impl<W> Clone for RowChecks<'_, W> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<W> Copy for RowChecks<'_, W> {}

impl<W> Default for RowChecks<'_, W> {
    fn default() -> Self {
        Self {
            depth: 0,
            weights: &[],
            steps: &[],
            permutations: &[],
            invariant: &[],
            action: &[],
            initial: &[],
            unbroken: &[],
            excluded: &[],
        }
    }
}

/// The positions of the `properties` that `row` fails.
fn failing<W: Packed>(properties: &[Property], row: W) -> impl Iterator<Item = usize> {
    properties
        .iter()
        .filter(move |property| !property.dag.holds(property.holds, row))
        .map(|property| property.index)
}

/// One part of a layer: the worker's `Search`.
struct Wave<'a, W> {
    program: &'a Program<W>,
    checks: RowChecks<'a, W>,
    seen: &'a Seen<W>,
    next: Vec<W>,
    // At most 2^64 rows, each enabling at most u64::MAX witnesses.
    // Narrow only when reporting counts, after errors and findings.
    generated: u128,
    invariant: Option<Failed>,
    initial: Option<Failed>,
    broken: Option<Failed>,
    deadlock: bool,
    rank_error: bool,
    /// Whether an expanded row leaves the layout.
    left: bool,
}

impl<'a, W: Packed> Wave<'a, W> {
    fn new(
        program: &'a Program<W>,
        checks: RowChecks<'a, W>,
        seen: &'a Seen<W>,
        next: Vec<W>,
    ) -> Self {
        Self {
            program,
            checks,
            seen,
            next,
            generated: 0,
            invariant: None,
            initial: None,
            broken: None,
            deadlock: false,
            rank_error: false,
            left: false,
        }
    }

    /// Refuses a generated row on which TLC cannot evaluate an invariant.
    fn check(&self, row: W) -> Result<(), Error> {
        let properties = &self.program.properties;
        checked::check(
            self.checks.invariant,
            properties,
            row,
            self.checks.depth + 1,
        )
    }

    fn emit(&mut self, row: W, weight: u64) -> Result<(), Error> {
        // Invariants and constraints run on a generated row even when
        // it is subsequently excluded by the constraint.
        self.check(row)?;
        self.generated += u128::from(weight);
        if self.checks.depth == 0 {
            // TLC reads these on every initial state, excluded or not.
            let failed = failing(self.checks.initial, row).next();
            self.initial = Failed::merge(self.initial, failed.map(Failed::One));
        }
        if !self.program.admits(row) {
            // As TLC: the invariants are checked, and nothing else is done.
            let failure = self.program.failed_property(row);
            self.invariant = Failed::merge(self.invariant, failure.map(Failed::One));
            return Ok(());
        }
        let Some((key, rank)) = permutation::identity(self.program, self.checks.permutations, row)
        else {
            // Projections cover every state satisfying all configured
            // invariants. A missing rank can still be a real finding.
            let failure = self.program.failed_property(row);
            self.invariant = Failed::merge(self.invariant, failure.map(Failed::One));
            self.rank_error |= failure.is_none();
            return Ok(());
        };
        if !self.seen.mark(rank)? {
            return Ok(());
        }
        if let Some(property) = self.program.failed_property(row) {
            self.invariant = Failed::merge(self.invariant, Some(Failed::One(property)));
        }
        push(&mut self.next, key)
    }

    fn expand(&mut self, row: W) -> Result<(), Error> {
        checked::check(self.checks.action, &[], row, self.checks.depth)?;
        if self.program.leaves(row) {
            self.left = true;
            return Ok(());
        }
        for property in failing(self.checks.unbroken, row) {
            self.broken = Failed::merge(self.broken, Some(Failed::One(property)));
        }
        let before = self.generated;
        if self.checks.steps.is_empty() {
            let weights = self
                .checks
                .weights
                .iter()
                .copied()
                .chain(std::iter::repeat(1));
            for (action, weight) in self.program.actions.iter().zip(weights) {
                if let Some(next) = action.successor(row, self.program.word) {
                    self.emit(next, weight)?;
                }
            }
        } else {
            for step in self.checks.steps {
                if let Some(next) = step.successor(row, self.program.word) {
                    self.emit(next, step.weight)?;
                }
            }
        }
        for action in self.checks.excluded {
            if let Some(next) = action.successor(row, self.program.word) {
                self.check(next)?;
                self.generated += 1;
                let failure = self.program.failed_property(next);
                self.invariant = Failed::merge(self.invariant, failure.map(Failed::One));
            }
        }
        self.deadlock |= self.program.check_deadlock && self.generated == before;
        Ok(())
    }

    /// Expands `rows`, polling `limits` every [`CHUNK`] rows and stopping
    /// when another thread has stopped.
    fn expand_all(&mut self, rows: &[W], limits: &Limits, stop: &AtomicBool) -> Result<(), Halt> {
        for chunk in rows.chunks(CHUNK) {
            if stop.load(Relaxed) {
                return Err(Halt::Canceled);
            }
            if limits.canceled() {
                stop.store(true, Relaxed);
                return Err(Halt::Canceled);
            }
            for &row in chunk {
                if let Err(error) = self.expand(row) {
                    stop.store(true, Relaxed);
                    return Err(Halt::Error(error));
                }
            }
        }
        Ok(())
    }

    fn absorb(&mut self, mut other: Self) -> Result<(), Error> {
        self.generated += other.generated;
        self.invariant = Failed::merge(self.invariant, other.invariant);
        self.broken = Failed::merge(self.broken, other.broken);
        self.deadlock |= other.deadlock;
        self.rank_error |= other.rank_error;
        self.left |= other.left;
        if self.next.is_empty() {
            self.next = other.next;
        } else {
            self.next
                .try_reserve(other.next.len())
                .map_err(|_| out_of_memory())?;
            self.next.append(&mut other.next);
        }
        Ok(())
    }
}

/// The error of a layer whose parts halted: an error over a cancellation,
/// and the first part's error over a later one.
fn halted(halts: impl IntoIterator<Item = Halt>) -> Error {
    let mut canceled = false;
    for halt in halts {
        match halt {
            Halt::Error(error) => return error,
            Halt::Canceled => canceled = true,
        }
    }
    if canceled {
        Error::Stopped(StopReason::Canceled)
    } else {
        Error::Bug("a packed search layer halted without a reason".to_owned())
    }
}

/// Expands one layer of more than [`PARALLEL_ROWS`] rows on up to `workers`
/// threads; the number of threads used and the combined wave.
fn parallel<'a, W: Packed>(
    program: &'a Program<W>,
    checks: RowChecks<'a, W>,
    seen: &'a Seen<W>,
    current: &[W],
    spare: Vec<W>,
    workers: usize,
    limits: &Limits,
) -> Result<(usize, Wave<'a, W>), Error> {
    let size = current.len().div_ceil(workers.max(1));
    let mut chunks = current.chunks(size.max(1));
    let used = chunks.len();
    let first = chunks.next().unwrap_or(&[]);
    let stop = AtomicBool::new(false);
    let stop = &stop;
    thread::scope(|scope| {
        let mut handles = Vec::new();
        let mut spawned = Ok(());
        for chunk in chunks {
            let worker = thread::Builder::new().spawn_scoped(scope, move || {
                let mut wave = Wave::new(program, checks, seen, Vec::new());
                wave.expand_all(chunk, limits, stop).map(|()| wave)
            });
            if let Ok(handle) = worker {
                handles.push(handle);
            } else {
                stop.store(true, Relaxed);
                spawned = Err(Error::from(dive_bdd::BddError::ThreadUnavailable));
                break;
            }
        }
        let mut combined = Wave::new(program, checks, seen, spare);
        let mut halts = Vec::new();
        if spawned.is_ok()
            && let Err(halt) = combined.expand_all(first, limits, stop)
        {
            halts.push(halt);
        }
        let mut waves = Vec::new();
        for handle in handles {
            match handle.join() {
                Ok(Ok(wave)) => waves.push(wave),
                Ok(Err(halt)) => halts.push(halt),
                Err(_) => halts.push(Halt::Error(Error::Bug(
                    "a packed search thread panicked".to_owned(),
                ))),
            }
        }
        spawned?;
        if !halts.is_empty() {
            return Err(halted(halts));
        }
        for wave in waves {
            combined.absorb(wave)?;
        }
        Ok((used, combined))
    })
}

/// Searches `program` breadth first with up to `workers` threads (1 to
/// [`MAX_WORKERS`]; other values are clamped into that range, as
/// `compiled.py` admits only those).
///
/// ```
/// use dive_symbolic::Limits;
/// use dive_symbolic::packed::program::Program;
/// use dive_symbolic::packed::search::{Counts, Outcome, search};
///
/// // One state, no actions: a deadlock at depth 1 unless deadlock is off.
/// let mut program = Program {
///     bits: Vec::new(), word: 32, fixed: 0, roles: 0, lane: 0, check_deadlock: true, constraint: None, escape: Vec::new(),
///     initial_generated: 1, initials: vec![0], actions: Vec::new(),
///     properties: Vec::new(), ranks: None, membership_bits: 1, decision_nodes: 0,
/// };
/// let finding = search(&program, 1, &Limits::default())?;
/// assert_eq!(finding, Outcome::Finding { invariant: None, deadlock: Some(1) });
/// program.check_deadlock = false;
/// let Outcome::Success(counts) = search(&program, 8, &Limits::default())? else {
///     unreachable!()
/// };
/// assert_eq!((counts.generated, counts.distinct, counts.depth), (1, 1, 1));
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// - [`Error::Stopped`] with [`BITSET_EXHAUSTED`] when the bitset cannot be
///   allocated, with [`MEMORY_EXHAUSTED`] when a layer cannot grow, with
///   [`StopReason::Canceled`] when the cancel hook fires, and with the
///   thread refusal of [`dive_bdd::BddError::ThreadUnavailable`] when a
///   worker thread cannot start.
/// - [`Error::Bug`] with `RuntimeError: ` and [`RANK_MISSING`] (the row
///   `compiled.py` writes for the worker's exit 6) when a reached state
///   satisfies every invariant and has no orbit rank.
/// - [`Error::LeavesLayout`] when an expanded row takes an assignment
///   outside the layout ([`Program::leaves`]).
pub fn search(program: &Program, workers: u8, limits: &Limits) -> Result<Outcome, Error> {
    search_within(program, workers, u64::MAX, limits)
}

/// [`search`], stopping with [`BITSET_EXHAUSTED`] when a sparse membership
/// set would hold more than `rows` rows. A dense bitset is sized before the
/// search and ignores the limit.
///
/// ```
/// use dive_symbolic::Limits;
/// use dive_symbolic::packed::program::Program;
/// use dive_symbolic::packed::search::search_within;
///
/// let program = Program {
///     bits: Vec::new(), word: 64, fixed: 0, roles: 0, lane: 0, check_deadlock: false,
///     constraint: None, escape: Vec::new(), initial_generated: 2, initials: vec![0, 1],
///     actions: Vec::new(), properties: Vec::new(), ranks: None, membership_bits: 0,
///     decision_nodes: 0,
/// };
/// assert!(search_within(&program, 1, 1, &Limits::default()).is_err());
/// assert!(search_within(&program, 1, 2, &Limits::default()).is_ok());
/// ```
///
/// # Errors
///
/// As [`search`].
pub fn search_within(
    program: &Program,
    workers: u8,
    rows: u64,
    limits: &Limits,
) -> Result<Outcome, Error> {
    let (found, _) = search_inner(program, RowChecks::default(), workers, rows, limits)
        .map_err(|stop| stop.error)?;
    Ok(found)
}

impl<W: Packed> WeightedProgram<W> {
    /// [`search_within`] with every enabled action counted at its full
    /// multiplicity, including successors excluded by state constraints.
    ///
    /// # Errors
    ///
    /// As [`search`]. A successful search whose generated count would
    /// exceed 64 bits stops instead.
    pub fn search_within(&self, workers: u8, rows: u64, limits: &Limits) -> Result<Outcome, Error> {
        let checks = RowChecks {
            weights: &self.weights,
            ..RowChecks::default()
        };
        let (found, _) = search_inner(&self.program, checks, workers, rows, limits)
            .map_err(|stop| stop.error)?;
        Ok(found)
    }
}

impl<W: Packed> CheckedProgram<W> {
    /// Searches with exact action multiplicities and checks partial
    /// operators on generated or expanded rows as appropriate.
    ///
    /// # Errors
    /// As [`WeightedProgram::search_within`], also refusing a reached
    /// partial operator with its evaluation error.
    pub fn search_within(&self, workers: u8, rows: u64, limits: &Limits) -> Result<Outcome, Error> {
        let (found, _) = self.search_graph(workers, rows, limits)?;
        Ok(found)
    }

    /// [`Self::search_within`], keeping the states of a search that found
    /// nothing for the temporal properties
    /// ([`Explicit`](crate::temporal::Explicit)).
    ///
    /// # Errors
    /// As [`Self::search_within`].
    ///
    /// ```
    /// # use dive_symbolic::{Error, model::Cx, packed::checked::CheckedProgram};
    /// # fn run(cx: &mut Cx<'_>) -> Result<(), Error> {
    /// let program = CheckedProgram::lower(cx)?;
    /// let (outcome, reached) = program.search_graph(1, 100_000, cx.limits)?;
    /// # Ok(())
    /// # }
    /// ```
    pub fn search_graph(
        &self,
        workers: u8,
        rows: u64,
        limits: &Limits,
    ) -> Result<(Outcome, Option<Reached<W>>), Error> {
        search_inner(
            &self.weighted.program,
            self.row_checks(),
            workers,
            rows,
            limits,
        )
        .map_err(|stop| stop.error)
    }

    fn row_checks(&self) -> RowChecks<'_, W> {
        RowChecks {
            depth: 0,
            weights: &self.weighted.weights,
            permutations: &self.checks.permutations,
            invariant: &self.checks.invariant,
            action: &self.checks.action,
            initial: &self.checks.initial,
            unbroken: &self.checks.unbroken,
            excluded: &self.checks.excluded,
            ..RowChecks::default()
        }
    }

    /// [`Self::search_graph`] of the program lowered from `cx`. When a layer
    /// leaves a layout that grows by what the reached states need
    /// ([`over_reached_packed_layouts`](crate::over_reached_packed_layouts)),
    /// this also records those values, including the ones of steps whose
    /// destination a constraint excludes.
    ///
    /// # Errors
    /// As [`Self::search_graph`].
    pub fn search_growing(
        &self,
        cx: &mut Cx<'_>,
        workers: u8,
        rows: u64,
    ) -> Result<(Outcome, Option<Reached<W>>), Error> {
        let program = &self.weighted.program;
        let searched = search_inner(program, self.row_checks(), workers, rows, cx.limits);
        searched.or_else(|mut stop| {
            let actions = program.actions.len() + self.checks.excluded.len();
            cx.limits.left_after(stop.expanded, actions);
            if matches!(stop.error, Error::LeavesLayout(_)) && path::grows_by_reached(cx) {
                let mut order: Vec<_> = (0_u32..).zip(program.bits.iter().copied()).collect();
                order.sort_unstable_by_key(|&(_, bit)| bit);
                let tests = order
                    .into_iter()
                    .map(|(at, bit)| Ok((at, cx.manager.current(bit)?)))
                    .collect::<Result<Vec<_>, Error>>()?;
                let layer = states(cx.manager, &tests, &mut stop.leaving)?;
                path::leaves_layout(cx, &layer)?;
            }
            Err(stop.error)
        })
    }
}

/// The states of `rows`, which are distinct, over the row position and the
/// bit of each of `tests`, in the order of the variables. Splitting the rows
/// bit by bit builds each node once; a union of one cube a row takes far
/// longer for the millions of rows a layer can hold.
fn states<W: Packed>(
    manager: &mut Manager,
    tests: &[(u32, Bdd)],
    rows: &mut [W],
) -> Result<Bdd, Error> {
    let Some(((at, bit), tests)) = tests.split_first() else {
        return Ok(manager.constant(!rows.is_empty()));
    };
    if rows.is_empty() {
        return Ok(manager.constant(false));
    }
    let mut set = 0;
    for next in 0..rows.len() {
        if rows[next].has(*at) {
            rows.swap(set, next);
            set += 1;
        }
    }
    let (set, clear) = rows.split_at_mut(set);
    let then = states(manager, tests, set)?;
    let otherwise = states(manager, tests, clear)?;
    manager.ite(bit, &then, &otherwise)
}

/// Why a search ended without an answer.
struct Stop<W> {
    error: Error,
    /// The rows of the layer that leave the layout, for
    /// [`Error::LeavesLayout`].
    leaving: Vec<W>,
    /// The states expanded by then, for the same error.
    expanded: u64,
}

impl<W> From<Error> for Stop<W> {
    fn from(error: Error) -> Self {
        Self {
            error,
            leaving: Vec::new(),
            expanded: 0,
        }
    }
}

fn search_inner<W: Packed>(
    program: &Program<W>,
    checks: RowChecks<'_, W>,
    workers: u8,
    rows: u64,
    limits: &Limits,
) -> Result<(Outcome, Option<Reached<W>>), Stop<W>> {
    let workers = usize::from(workers.clamp(1, MAX_WORKERS));
    let seen = Seen::new(program, rows)?;
    limits.check()?;

    let steps = mask::prepare(&program.actions, checks.weights);
    let checks = RowChecks {
        steps: &steps,
        ..checks
    };
    let mut wave = Wave::new(program, checks, &seen, Vec::new());
    for rows in program.initials.chunks(1 << 16) {
        limits.check()?;
        for &row in rows {
            wave.emit(row, 1)?;
        }
    }
    if wave.rank_error {
        return Err(rank_missing().into());
    }
    let invariant = wave.invariant.map(|failed| Violation { depth: 1, failed });
    if let Some(found) = finding(wave.initial, None, invariant, None) {
        return Ok((found, None));
    }
    let mut current = wave.next;
    let mut generated = u128::from(program.initial_generated);
    let mut distinct = count(current.len());
    let mut layers = vec![Layer {
        distinct,
        generated,
    }];
    let mut spare = Vec::new();
    let mut depth = 0_u64;
    let mut used = 1_usize;
    // Rows are kept by orbit.
    let unit = (program.roles > 1 || !checks.permutations.is_empty())
        .then_some(crate::search::Unit::Classes);
    let stop = AtomicBool::new(false);
    while !current.is_empty() {
        depth += 1;
        if let Some(progress) = &limits.search_progress {
            progress.packed_layer(depth, distinct, unit);
        }
        let checks = RowChecks { depth, ..checks };
        wave = if current.len() > PARALLEL_ROWS && workers > 1 {
            let (width, wave) = parallel(program, checks, &seen, &current, spare, workers, limits)?;
            used = used.max(width);
            wave
        } else {
            let mut wave = Wave::new(program, checks, &seen, spare);
            wave.expand_all(&current, limits, &stop)
                .map_err(|halt| halted([halt]))?;
            wave
        };
        // A row that leaves the layout has successors this layer lacks, so
        // nothing found after it is taken.
        if wave.left {
            current.retain(|&row| program.leaves(row));
            return Err(Stop {
                error: Error::LeavesLayout(LayoutExit::Reached),
                leaving: current,
                expanded: distinct,
            });
        }
        if wave.rank_error {
            return Err(rank_missing().into());
        }
        let next = |failed| Violation {
            depth: depth + 1,
            failed,
        };
        if let Some(found) = finding(
            None,
            wave.broken.map(next),
            wave.invariant.map(next),
            wave.deadlock.then_some(depth),
        ) {
            return Ok((found, None));
        }
        generated += wave.generated;
        distinct += count(wave.next.len());
        push(
            &mut layers,
            Layer {
                distinct: count(wave.next.len()),
                generated: wave.generated,
            },
        )?;
        current.clear();
        spare = current;
        current = wave.next;
    }
    let counts = Counts {
        generated: u64::try_from(generated).map_err(|_| {
            Error::Stopped(StopReason::Budget(
                "compiled generated count exceeds 64 bits".to_owned(),
            ))
        })?,
        distinct,
        // TLC reports depth 1 when the constraints exclude every initial state.
        depth: depth.max(u64::from(!program.initials.is_empty())),
        initial_generated: program.initial_generated,
        workers_used: count(used),
    };
    Ok((Outcome::Success(counts), Some(Reached { seen, layers })))
}

/// The outcome of a layer with these findings, if there are any.
fn finding(
    initial: Option<Failed>,
    step: Option<Violation>,
    invariant: Option<Violation>,
    deadlock: Option<u64>,
) -> Option<Outcome> {
    if initial.is_some() || step.is_some() {
        return Some(Outcome::Property(PropertyFinding {
            initial,
            step,
            invariant,
            deadlock,
        }));
    }
    (invariant.is_some() || deadlock.is_some()).then_some(Outcome::Finding {
        invariant,
        deadlock,
    })
}

fn count(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}

#[cfg(test)]
mod tests {
    use super::states;
    use crate::bdd::{Bdd, Bit, Manager};
    use crate::error::Error;
    use crate::limits::Limits;

    /// Rows are read by position, whatever bit each position holds.
    #[test]
    fn a_set_of_rows_is_the_union_of_their_cubes() -> Result<(), Error> {
        let bits = [Bit(3), Bit(0), Bit(4), Bit(1)];
        let mut manager = Manager::with_bits(["b0", "b1", "b2", "b3", "b4"], &Limits::default())?;
        let mut tests = Vec::new();
        for (at, bit) in [(1, Bit(0)), (3, Bit(1)), (0, Bit(3)), (2, Bit(4))] {
            tests.push((at, manager.current(bit)?));
        }
        for chosen in [
            0_u32,
            1,
            0b1000_0000_0000_0000,
            0b0110_1001_1100_0011,
            0xffff,
        ] {
            let mut rows: Vec<u64> = (0..16).filter(|row| (chosen >> row) & 1 == 1).collect();
            let mut cubes: Vec<Bdd> = Vec::new();
            for row in &rows {
                let point: Vec<_> = bits
                    .iter()
                    .enumerate()
                    .map(|(at, &bit)| (bit, (row >> at) & 1 == 1))
                    .collect();
                cubes.push(manager.cube(&point)?);
            }
            let expected = manager.any(cubes.iter())?;
            assert_eq!(
                states(&mut manager, &tests, &mut rows)?,
                expected,
                "{chosen:b}"
            );
        }
        Ok(())
    }
}
