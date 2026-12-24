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
//! The membership bitset has one bit per orbit index
//! ([`rank::identity`]): [`Program::membership_bits`] bits, allocated with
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

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::thread;

use super::program::Program;
use super::rank::{self, RANK_MISSING};
use crate::error::{Error, LayoutExit, StopReason};
use crate::limits::Limits;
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
/// # let program = Program {
/// #     bits: Vec::new(), word: 32, fixed: 0, roles: 0, lane: 0, check_deadlock: true, constraint: None, escape: None,
/// #     initial_generated: 1, initials: vec![0], actions: Vec::new(),
/// #     properties: Vec::new(), ranks: None, membership_bits: 65, decision_nodes: 0,
/// # };
/// assert_eq!(bitset_bytes(&program), 16);
/// ```
#[must_use]
pub fn bitset_bytes(program: &Program) -> u64 {
    program.membership_bits.div_ceil(64).saturating_mul(8)
}

/// The membership bitset's words.
fn words(program: &Program) -> Result<usize, Error> {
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

/// Sets the bit of `rank`: whether it was clear (the worker's `mark`).
fn mark(seen: &[AtomicU64], rank: u64) -> Result<bool, Error> {
    let word = usize::try_from(rank / 64)
        .ok()
        .and_then(|index| seen.get(index))
        .ok_or_else(outside)?;
    let mask = 1_u64 << (rank % 64);
    Ok(word.load(Relaxed) & mask == 0 && word.fetch_or(mask, Relaxed) & mask == 0)
}

/// Why a part of a layer ended early.
enum Halt {
    /// The cancel hook fired, here or on another thread.
    Canceled,
    /// An error to report.
    Error(Error),
}

/// One part of a layer: the worker's `Search`.
struct Wave<'a> {
    program: &'a Program,
    seen: &'a [AtomicU64],
    next: Vec<u64>,
    generated: u64,
    invariant: Option<Failed>,
    deadlock: bool,
    rank_error: bool,
    /// Whether an expanded row leaves the layout.
    left: bool,
}

impl<'a> Wave<'a> {
    fn new(program: &'a Program, seen: &'a [AtomicU64], next: Vec<u64>) -> Self {
        Self {
            program,
            seen,
            next,
            generated: 0,
            invariant: None,
            deadlock: false,
            rank_error: false,
            left: false,
        }
    }

    fn emit(&mut self, row: u64) -> Result<(), Error> {
        self.generated += 1;
        if !self.program.admits(row) {
            // As TLC: the invariants are checked, and nothing else is done.
            let failure = self.program.failed_property(row);
            self.invariant = Failed::merge(self.invariant, failure.map(Failed::One));
            return Ok(());
        }
        let Some((key, rank)) = rank::identity(self.program, row) else {
            // Projections cover every state satisfying all configured
            // invariants. A missing rank can still be a real finding.
            let failure = self.program.failed_property(row);
            self.invariant = Failed::merge(self.invariant, failure.map(Failed::One));
            self.rank_error |= failure.is_none();
            return Ok(());
        };
        if !mark(self.seen, rank)? {
            return Ok(());
        }
        if let Some(property) = self.program.failed_property(row) {
            self.invariant = Failed::merge(self.invariant, Some(Failed::One(property)));
        }
        push(&mut self.next, key)
    }

    fn expand(&mut self, row: u64) -> Result<(), Error> {
        if self.program.leaves(row) {
            self.left = true;
            return Ok(());
        }
        let before = self.generated;
        let mut failure = Ok(());
        self.program.successors(row, |next| {
            if failure.is_ok() {
                failure = self.emit(next);
            }
        });
        failure?;
        self.deadlock |= self.program.check_deadlock && self.generated == before;
        Ok(())
    }

    /// Expands `rows`, polling `limits` every [`CHUNK`] rows and stopping
    /// when another thread has stopped.
    fn expand_all(&mut self, rows: &[u64], limits: &Limits, stop: &AtomicBool) -> Result<(), Halt> {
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
fn parallel<'a>(
    program: &'a Program,
    seen: &'a [AtomicU64],
    current: &[u64],
    spare: Vec<u64>,
    workers: usize,
    limits: &Limits,
) -> Result<(usize, Wave<'a>), Error> {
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
                let mut wave = Wave::new(program, seen, Vec::new());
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
        let mut combined = Wave::new(program, seen, spare);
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
///     bits: Vec::new(), word: 32, fixed: 0, roles: 0, lane: 0, check_deadlock: true, constraint: None, escape: None,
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
    let workers = usize::from(workers.clamp(1, MAX_WORKERS));
    let words = words(program)?;
    let mut seen: Vec<AtomicU64> = Vec::new();
    seen.try_reserve_exact(words).map_err(|_| exhausted())?;
    seen.resize_with(words, || AtomicU64::new(0));
    limits.check()?;

    let mut wave = Wave::new(program, &seen, Vec::new());
    for &row in &program.initials {
        wave.emit(row)?;
    }
    if wave.rank_error {
        return Err(rank_missing());
    }
    if let Some(failed) = wave.invariant {
        return Ok(Outcome::Finding {
            invariant: Some(Violation { depth: 1, failed }),
            deadlock: None,
        });
    }
    let mut current = wave.next;
    let mut generated = program.initial_generated;
    let mut distinct = count(current.len());
    let mut spare = Vec::new();
    let mut depth = 0_u64;
    let mut used = 1_usize;
    let stop = AtomicBool::new(false);
    while !current.is_empty() {
        depth += 1;
        wave = if current.len() > PARALLEL_ROWS && workers > 1 {
            let (width, wave) = parallel(program, &seen, &current, spare, workers, limits)?;
            used = used.max(width);
            wave
        } else {
            let mut wave = Wave::new(program, &seen, spare);
            wave.expand_all(&current, limits, &stop)
                .map_err(|halt| halted([halt]))?;
            wave
        };
        // A row that leaves the layout has successors this layer lacks, so
        // nothing found after it is taken.
        if wave.left {
            return Err(Error::LeavesLayout(LayoutExit::Reached));
        }
        if wave.rank_error {
            return Err(rank_missing());
        }
        if wave.invariant.is_some() || wave.deadlock {
            return Ok(Outcome::Finding {
                invariant: wave.invariant.map(|failed| Violation {
                    depth: depth + 1,
                    failed,
                }),
                deadlock: wave.deadlock.then_some(depth),
            });
        }
        generated += wave.generated;
        distinct += count(wave.next.len());
        current.clear();
        spare = current;
        current = wave.next;
    }
    Ok(Outcome::Success(Counts {
        generated,
        distinct,
        // TLC reports depth 1 when the constraints exclude every initial state.
        depth: depth.max(u64::from(!program.initials.is_empty())),
        initial_generated: program.initial_generated,
        workers_used: count(used),
    }))
}

fn count(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}
