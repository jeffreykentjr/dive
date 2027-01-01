//! Run budgets: a wall-clock limit and a whole-process
//! resident-memory ceiling, the runaway guards that replace fixed counts.
//!
//! A [`Budget`] says how long a run may take and how much resident memory the
//! process may hold. [`Budget::start`] arms it: a watchdog thread measures
//! elapsed time and the resident set size, and trips a shared flag once
//! either is exceeded. Engines read the flag at points they already pass
//! (each expanded state, each claimed block, each analysis unit). A caller
//! may also request a stop via an atomic flag it sets. A
//! tripped budget stops the run with [`crate::Verdict::Stopped`]: never a
//! verdict about the model, always naming the resource, its limit, what was
//! observed and the phase the run was in.
//!
//! TLC has no such counts. It is bounded by its JVM heap (out of memory is
//! `SYSTEM_OUT_OF_MEMORY`, exit 1 or 255) and has no wall-clock limit except
//! the developer property `-Dtlc2.TLC.stopAfter`. Under `--compat=tlc` the
//! time limit is therefore unset; the memory ceiling stands for TLC's heap.
//!
//! Memory is sampled when a finite-memory budget is armed, periodically,
//! and before its owner publishes a result. Linux includes resident and
//! swapped pages from `/proc/self/status`; macOS uses a safe native Mach
//! resident-memory query. Sampling is not an allocation-time hard
//! cap and cannot observe every transient peak. Unavailable observations
//! fail closed with [`MeasurementError`], never zero bytes or a fake stop.
//! Nested entry points reuse the armed signal; only the watchdog owner calls
//! [`Watchdog::finish`]. Physical RAM lookup for the default ceiling is cached
//! per process, and an unavailable default is an error in the file API.
//!
//! ```
//! use std::time::Duration;
//! use dive_runtime::budget::Budget;
//! let budget = Budget::new(Some(Duration::from_secs(3600)), None);
//! let watchdog = budget.start().expect("watchdog thread starts").expect("a limited budget starts a watchdog");
//! assert!(watchdog.budget().poll().expect("measurement").is_none());
//! assert!(Budget::unlimited().start().expect("unlimited").is_none());
//! ```

use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

/// Stable code for failure to start a requested budget's watchdog.
pub const START_FAILURE_CODE: &str = "DIVE-R0001";

/// Stable code for an unavailable memory-budget measurement.
pub const MEASUREMENT_FAILURE_CODE: &str = "DIVE-R0002";

/// The boundary at which a process-memory observation was requested.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SamplePoint {
    /// Before checking starts.
    Initial,
    /// A periodic watchdog observation.
    Periodic,
    /// Before the owning entry point publishes a result.
    Final,
}
impl SamplePoint {
    /// Stable report spelling.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Initial => "initial",
            Self::Periodic => "periodic",
            Self::Final => "final",
        }
    }
    const fn flag(self) -> u8 {
        match self {
            Self::Initial => 1,
            Self::Periodic => 2,
            Self::Final => 3,
        }
    }
    fn from_flag(flag: u8) -> Self {
        match flag {
            1 => Self::Initial,
            3 => Self::Final,
            _ => Self::Periodic,
        }
    }
}

/// A requested memory observation is unavailable, not an exhausted resource.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeasurementError {
    /// Where observation failed.
    pub point: SamplePoint,
    /// The failed measurement, without inventing an observed byte count.
    pub kind: MeasurementKind,
}
/// The unavailable information needed to enforce memory policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum MeasurementKind {
    /// Current whole-process resident memory.
    Process,
    /// Physical RAM needed to resolve the default ceiling.
    DefaultCeiling,
}
impl MeasurementKind {
    /// Stable report spelling.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Process => "process-memory",
            Self::DefaultCeiling => "default-ceiling",
        }
    }
}

impl MeasurementError {
    /// An unavailable default ceiling because physical RAM could not be read.
    #[must_use]
    pub const fn default_ceiling_unavailable() -> Self {
        Self {
            point: SamplePoint::Initial,
            kind: MeasurementKind::DefaultCeiling,
        }
    }

    /// An unavailable process RSS observation.
    #[must_use]
    pub const fn unavailable(point: SamplePoint) -> Self {
        Self {
            point,
            kind: MeasurementKind::Process,
        }
    }
}
impl std::fmt::Display for MeasurementError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{MEASUREMENT_FAILURE_CODE}: {} at the {} sample; retry on a supported host or pass --max-memory none",
            match self.kind {
                MeasurementKind::Process => "cannot measure the current process's memory",
                MeasurementKind::DefaultCeiling =>
                    "cannot determine the default memory ceiling because physical RAM is unavailable",
            },
            self.point.name()
        )
    }
}
impl std::error::Error for MeasurementError {}

/// The requested time/memory budget could not be armed. No check may run
/// with that budget silently disabled.
#[derive(Debug)]
#[non_exhaustive]
pub enum StartError {
    /// The watchdog thread could not start.
    Thread(std::io::Error),
    /// The initial memory observation was unavailable.
    Measurement(MeasurementError),
}
impl std::fmt::Display for StartError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Thread(error) => write!(
                f,
                "{START_FAILURE_CODE}: cannot start the budget watchdog: {error}; free host resources and retry, or pass --time-limit none --max-memory none"
            ),
            Self::Measurement(error) => error.fmt(f),
        }
    }
}
impl std::error::Error for StartError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(match self {
            Self::Thread(error) => error,
            Self::Measurement(error) => error,
        })
    }
}

/// Actual memory observations; their maximum is not the true process peak.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MemorySamples {
    /// Number of successful observations.
    pub count: u64,
    /// Largest observed byte count, absent when no observation succeeded.
    pub maximum: Option<u64>,
    /// Whether the initial observation succeeded.
    pub initial: bool,
    /// Whether the terminal observation succeeded.
    pub final_sample: bool,
    /// First unavailable observation, if any.
    pub unavailable: Option<SamplePoint>,
}

/// How often the watchdog wakes to compare elapsed time with the limit.
const TICK: Duration = Duration::from_millis(50);

/// Period between background memory samples, in addition to the initial and
/// terminal observations. Boundary sampling uses no child process on macOS.
pub const MEMORY_EVERY: Duration = if cfg!(target_os = "linux") {
    Duration::from_millis(100)
} else {
    Duration::from_millis(500)
};

/// The resource a budget limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Resource {
    /// Wall-clock time, in milliseconds.
    Time,
    /// Resident memory of the whole process, in bytes.
    Memory,
    /// Discovered in-model state identities.
    States,
    /// Breadth-first discovery depth (initial states have depth one).
    Depth,
    /// The caller requested cancellation.
    Canceled,
}

impl Resource {
    /// The name in dive's output.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Time => "time",
            Self::Memory => "memory",
            Self::States => "states",
            Self::Depth => "depth",
            Self::Canceled => "canceled",
        }
    }

    /// The unit of the resource's limit and observation, as reports print
    /// it.
    #[must_use]
    pub const fn unit(self) -> &'static str {
        match self {
            Self::Time => "ms",
            Self::Memory => "bytes",
            Self::States => "states",
            Self::Depth => "levels",
            Self::Canceled => "requests",
        }
    }

    const fn flag(self) -> u8 {
        match self {
            Self::Time => 1,
            Self::Memory => 2,
            Self::States => 3,
            Self::Depth => 4,
            Self::Canceled => CANCELED,
        }
    }
}

/// The phase a stopped run was in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Phase {
    /// Model startup, before state generation starts.
    Startup,
    /// Evaluator-backed startup work while binding a fresh model.
    Binding,
    /// The owning entry point samples resources before publishing a result.
    Finalization,
    /// Safety search.
    Search,
    /// Finite sampled safety execution.
    Simulation,
    /// Depth-first iterative-deepening execution.
    Dfid,
    /// Behavior-graph capture for temporal checking.
    Capture,
    /// Temporal analysis after capture: planning, labeling, product, search.
    Temporal,
    /// Rebuilding a counterexample using the search's predecessor log.
    Trace,
    /// Independent validation of supplied counterexample states.
    Validation,
}

impl Phase {
    /// The name in dive's output.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Startup => "check-startup",
            Self::Binding => "model-binding",
            Self::Finalization => "finalization",
            Self::Search => "safety-search",
            Self::Simulation => "simulation",
            Self::Dfid => "dfid",
            Self::Capture => "graph-capture",
            Self::Temporal => "temporal-analysis",
            Self::Trace => "trace-reconstruction",
            Self::Validation => "trace-validation",
        }
    }
}

/// A run stopped by its budget. The statistics at the stop are the result's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stopped {
    /// What ran out.
    pub resource: Resource,
    /// The limit: milliseconds, bytes, admitted states, BFS levels or cancellation requests.
    pub limit: u64,
    /// The exhausted observation in the same unit. For state/depth ceilings,
    /// this is the next admission that was prevented.
    pub observed: u64,
    /// Milliseconds from arming the relevant budget to the reported stop.
    pub elapsed_ms: u64,
    /// The phase the run was in.
    pub phase: Phase,
    /// The set that was not built for the memory it would take. The memory
    /// observed is then still below the limit.
    pub set: Option<String>,
}

impl Stopped {
    /// How to continue: a short hint for the person or tool that started the
    /// run.
    #[must_use]
    pub fn hint(&self) -> &'static str {
        if self.set.is_some() {
            return "set a larger --max-memory; the run made no claim about the model";
        }
        match self.resource {
            Resource::Time => {
                "raise --time-limit, or pass --time-limit=none; the run made no claim about the model"
            }
            Resource::Memory => {
                "raise --max-memory, or pass --max-memory=none; the run made no claim about the model"
            }
            Resource::States => {
                "raise --max-states, or pass --max-states=none; the run made no claim about the model"
            }
            Resource::Depth => {
                "raise --max-depth, or pass --max-depth=none; the run made no claim about the model"
            }
            Resource::Canceled => {
                "retry with a clear cancellation flag; the run made no claim about the model"
            }
        }
    }
}

impl std::fmt::Display for Stopped {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(set) = &self.set {
            return write!(
                f,
                "stopped during {} at the memory limit of {} bytes: {set}",
                self.phase.name(),
                self.limit
            );
        }
        match self.resource {
            Resource::Time => write!(
                f,
                "stopped during {} after {} ms: the time limit is {} ms",
                self.phase.name(),
                self.observed,
                self.limit
            ),
            Resource::Memory => write!(
                f,
                "stopped during {}: resident memory {} bytes exceeds the ceiling of {} bytes",
                self.phase.name(),
                self.observed,
                self.limit
            ),
            Resource::Canceled => write!(f, "canceled during {}", self.phase.name()),
            Resource::States | Resource::Depth => write!(
                f,
                "stopped during {}: the next {} would be {}, exceeding the limit of {}",
                self.phase.name(),
                self.resource.name(),
                self.observed,
                self.limit
            ),
        }
    }
}

/// What ran out, before the phase is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exhausted {
    /// What ran out.
    pub resource: Resource,
    /// The limit.
    pub limit: u64,
    /// What was observed.
    pub observed: u64,
    /// Milliseconds from arming to this poll.
    pub elapsed_ms: u64,
}

impl Exhausted {
    /// The stop in `phase`.
    #[must_use]
    pub const fn during(self, phase: Phase) -> Stopped {
        Stopped {
            resource: self.resource,
            limit: self.limit,
            observed: self.observed,
            elapsed_ms: self.elapsed_ms,
            phase,
            set: None,
        }
    }
}

const MEASUREMENT_FAILED: u8 = 5;
const PUBLISHING: u8 = 6;
const CANCELED: u8 = 7;

#[derive(Default)]
enum Sampler {
    #[default]
    Native,
    #[cfg(test)]
    Injected(Arc<dyn Fn() -> Option<u64> + Send + Sync>),
}
impl std::fmt::Debug for Sampler {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("process-memory sampler")
    }
}
impl Sampler {
    fn read(&self) -> Option<u64> {
        match self {
            Self::Native => resident_bytes(),
            #[cfg(test)]
            Self::Injected(sample) => sample(),
        }
    }
}

#[derive(Debug)]
struct Inner {
    tripped: AtomicU8,
    observed: AtomicU64,
    unavailable: AtomicU8,
    sample_count: AtomicU64,
    sample_maximum: AtomicU64,
    sample_points: AtomicU8,
    sampler: Sampler,
    started: Instant,
    /// Nanoseconds after `started` from which the time limit counts, or
    /// [`TIME_HELD`] while a held deadline waits for its release.
    time_origin: AtomicU64,
    done: Mutex<bool>,
    wake: Condvar,
}
/// [`Inner::time_origin`] while the deadline is held.
const TIME_HELD: u64 = u64::MAX;
impl Inner {
    /// Time counted against the limit after `elapsed` since arming; `None`
    /// while the deadline is held.
    fn counted(&self, elapsed: Duration) -> Option<Duration> {
        match self.time_origin.load(Ordering::Acquire) {
            TIME_HELD => None,
            origin => Some(elapsed.saturating_sub(Duration::from_nanos(origin))),
        }
    }
    /// Trips the time limit when the counted time has reached it.
    fn check_time(&self, limit: Duration) -> bool {
        match self.counted(self.started.elapsed()) {
            Some(counted) if counted >= limit => {
                self.trip(Resource::Time, millis(counted));
                true
            }
            _ => false,
        }
    }
    fn publish(&self, flag: u8, observed: u64) {
        if self
            .tripped
            .compare_exchange(0, PUBLISHING, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
        {
            self.observed.store(observed, Ordering::Relaxed);
            self.tripped.store(flag, Ordering::Release);
        }
    }
    fn trip(&self, resource: Resource, observed: u64) {
        self.publish(resource.flag(), observed);
    }
    fn record_sample(
        &self,
        point: SamplePoint,
        value: Option<u64>,
        ceiling: u64,
    ) -> Result<(), MeasurementError> {
        let Some(bytes) = value else {
            let _ = self.unavailable.compare_exchange(
                0,
                point.flag(),
                Ordering::Relaxed,
                Ordering::Relaxed,
            );
            self.publish(MEASUREMENT_FAILED, 0);
            return Err(MeasurementError::unavailable(point));
        };
        self.sample_maximum.fetch_max(bytes, Ordering::Relaxed);
        self.sample_count.fetch_add(1, Ordering::Relaxed);
        self.sample_points
            .fetch_or(1 << point.flag(), Ordering::Release);
        if bytes > ceiling {
            self.trip(Resource::Memory, bytes);
        }
        Ok(())
    }
    fn sample(&self, point: SamplePoint, ceiling: u64) -> Result<(), MeasurementError> {
        self.record_sample(point, self.sampler.read(), ceiling)
    }
}

/// A run's time and memory limits, and once armed, the flag that says
/// whether either is exhausted or the caller canceled.
#[derive(Clone, Debug, Default)]
pub struct Budget {
    /// The wall-clock limit; `None` is unlimited. TLC setting: `None`.
    pub time: Option<Duration>,
    /// The whole-process resident-memory ceiling, in bytes; `None` is
    /// unlimited. TLC setting: its JVM heap ([`default_memory`]).
    pub memory: Option<u64>,
    signal: Option<Arc<Inner>>,
    cancel: Option<Arc<AtomicBool>>,
    /// Test-only: the time limit counts from [`Self::release_held_time`] at
    /// this point.
    hold_time: Option<HoldPoint>,
}

/// Test-only: where a held time limit starts counting
/// ([`Budget::hold_time_until`]).
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HoldPoint {
    /// The end of start-up: Core's last start-up check before `Init`, when
    /// the safety search or the graph capture begins.
    Search,
    /// The end of `Init`: the safety search has generated every initial
    /// state and starts expanding them.
    Expansion,
    /// The entry to the native source-row setup during graph capture.
    SourceRows,
    /// The first entry to temporal atom evaluation, after capture.
    TemporalAtoms,
    /// The search for a later state or step where a temporal property needs a
    /// part that has no value.
    LabelSearch,
    /// The search for a note on a temporal property beside another result.
    InitialNote,
    /// The evaluation of the other temporal properties on a confirmed
    /// counterexample.
    OtherProperties,
    /// The search for the error of another temporal property on a confirmed
    /// counterexample.
    ErrorBesideViolation,
    /// The independent evaluation of an error that Core found.
    ErrorConfirmation,
    /// The independent replay of the counterexample a search reports.
    Replay,
}

impl Budget {
    /// Trips an armed budget deterministically while a test expansion is in
    /// flight (this crate's tests only).
    #[cfg(test)]
    #[doc(hidden)]
    pub fn trip_for_test(&self) {
        if let Some(inner) = &self.signal {
            inner.trip(Resource::Time, millis(inner.started.elapsed()));
        }
    }

    /// No limit at all.
    #[must_use]
    pub const fn unlimited() -> Self {
        Self {
            time: None,
            memory: None,
            signal: None,
            cancel: None,
            hold_time: None,
        }
    }

    /// `time` and `memory`, not yet armed.
    #[must_use]
    pub const fn new(time: Option<Duration>, memory: Option<u64>) -> Self {
        Self {
            time,
            memory,
            signal: None,
            cancel: None,
            hold_time: None,
        }
    }

    /// Sets a request to cancel this run when its owner stores `true` in
    /// `cancel`. Keep the flag set until the run returns. A cancellation-only
    /// budget needs no watchdog thread.
    ///
    /// ```
    /// use std::sync::{Arc, atomic::{AtomicBool, Ordering}};
    /// use dive_runtime::budget::{Budget, Resource};
    /// let flag = Arc::new(AtomicBool::new(false));
    /// let budget = Budget::unlimited().with_cancel(Some(flag.clone()));
    /// let armed = budget.start()?.expect("cancelable budget");
    /// flag.store(true, Ordering::Relaxed);
    /// assert_eq!(armed.budget().poll()?.map(|stop| stop.resource), Some(Resource::Canceled));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[must_use]
    pub fn with_cancel(mut self, cancel: Option<Arc<AtomicBool>>) -> Self {
        self.cancel = cancel;
        self
    }

    /// Test-only phase anchoring: once armed, the time limit does not count
    /// until the run reaches `point` ([`Self::release_held_time`]), so a
    /// phase-specific test cannot expire in an earlier phase when its runner
    /// is descheduled. Memory is unaffected, and a deadline that is never
    /// released never expires.
    #[doc(hidden)]
    #[must_use]
    pub const fn hold_time_until(mut self, point: HoldPoint) -> Self {
        self.hold_time = Some(point);
        self
    }

    /// Starts counting a time limit held until `point` from now; otherwise
    /// (another point, already released, or not held) does nothing. A held
    /// zero limit is exhausted before this returns, so the next poll at
    /// `point` stops the run on every machine.
    #[doc(hidden)]
    pub fn release_held_time(&self, point: HoldPoint) {
        if self.hold_time == Some(point)
            && let Some(inner) = &self.signal
            && inner
                .time_origin
                .compare_exchange(
                    TIME_HELD,
                    u64::try_from(inner.started.elapsed().as_nanos())
                        .unwrap_or(TIME_HELD - 1)
                        .min(TIME_HELD - 1),
                    Ordering::AcqRel,
                    Ordering::Relaxed,
                )
                .is_ok()
        {
            if self.time == Some(Duration::ZERO) {
                inner.check_time(Duration::ZERO);
            }
            inner.wake.notify_all();
        }
    }

    /// Whether neither limit nor a cancellation flag is set.
    #[must_use]
    pub const fn is_unlimited(&self) -> bool {
        self.time.is_none() && self.memory.is_none() && self.cancel.is_none()
    }

    /// Whether this budget is armed, by [`Self::start`] or by a caller that
    /// already started its watchdog.
    #[must_use]
    pub const fn is_armed(&self) -> bool {
        self.signal.is_some()
    }

    /// Arms the budget and starts a watchdog for time or memory limits. The
    /// watchdog stops when dropped. `None` means unlimited or already armed.
    ///
    /// # Errors
    /// Returns [`StartError`] when the initial memory observation is unavailable
    /// or the thread cannot start. Callers must abort rather than disable limits.
    pub fn start(&self) -> Result<Option<Watchdog>, StartError> {
        self.start_with_sampler(
            |watched, time, memory| {
                std::thread::Builder::new()
                    .name("dive-budget".into())
                    .spawn(move || watch(&watched, time, memory))
            },
            Sampler::Native,
        )
    }

    #[cfg(test)]
    fn start_with(
        &self,
        spawn: impl FnOnce(Arc<Inner>, Option<Duration>, Option<u64>) -> std::io::Result<JoinHandle<()>>,
    ) -> Result<Option<Watchdog>, StartError> {
        self.start_with_sampler(spawn, Sampler::Native)
    }

    fn start_with_sampler(
        &self,
        spawn: impl FnOnce(Arc<Inner>, Option<Duration>, Option<u64>) -> std::io::Result<JoinHandle<()>>,
        sampler: Sampler,
    ) -> Result<Option<Watchdog>, StartError> {
        if self.is_unlimited() || self.is_armed() {
            return Ok(None);
        }
        let inner = Arc::new(Inner {
            tripped: AtomicU8::new(0),
            observed: AtomicU64::new(0),
            unavailable: AtomicU8::new(0),
            sample_count: AtomicU64::new(0),
            sample_maximum: AtomicU64::new(0),
            sample_points: AtomicU8::new(0),
            sampler,
            started: Instant::now(),
            time_origin: AtomicU64::new(if self.hold_time.is_some() {
                TIME_HELD
            } else {
                0
            }),
            done: Mutex::new(false),
            wake: Condvar::new(),
        });
        let (time, memory) = (self.time, self.memory);
        if time == Some(Duration::ZERO) && self.hold_time.is_none() {
            inner.trip(Resource::Time, millis(inner.started.elapsed()));
        }
        if let Some(ceiling) = memory {
            inner
                .sample(SamplePoint::Initial, ceiling)
                .map_err(StartError::Measurement)?;
        }
        let room = memory.map(|ceiling| {
            let inner = inner.clone();
            // A refusal names the set; the watchdog's stop at the ceiling
            // does not. Reserved memory is not resident until it is used.
            let ceiling = ceiling - unasked(ceiling);
            dive_value::limit_memory(Arc::new(move |more| {
                inner
                    .sampler
                    .read()
                    .is_none_or(|used| used.saturating_add(more) <= ceiling)
            }))
        });
        let thread = if time.is_some() || memory.is_some() {
            Some(spawn(inner.clone(), time, memory).map_err(StartError::Thread)?)
        } else {
            None
        };
        Ok(Some(Watchdog {
            budget: Self {
                time,
                memory,
                signal: Some(inner),
                cancel: self.cancel.clone(),
                hold_time: self.hold_time,
            },
            thread,
            finished: false,
            _room: room,
        }))
    }

    /// What is exhausted, including a cancellation observed from the caller.
    /// An unarmed budget returns `Ok(None)`.
    ///
    /// # Errors
    /// Returns the first unavailable process-memory observation. It is never
    /// converted into a resource exhaustion with an invented byte count.
    #[inline]
    pub fn poll(&self) -> Result<Option<Exhausted>, MeasurementError> {
        let Some(inner) = &self.signal else {
            return Ok(None);
        };
        let mut flag = inner.tripped.load(Ordering::Relaxed);
        if flag == 0 {
            if self
                .cancel
                .as_ref()
                .is_none_or(|flag| !flag.load(Ordering::Relaxed))
            {
                return Ok(None);
            }
            inner.trip(Resource::Canceled, 1);
        }
        flag = inner.tripped.load(Ordering::Acquire);
        while flag == PUBLISHING {
            std::hint::spin_loop();
            flag = inner.tripped.load(Ordering::Acquire);
        }
        if flag == MEASUREMENT_FAILED {
            return Err(MeasurementError::unavailable(SamplePoint::from_flag(
                inner.unavailable.load(Ordering::Relaxed),
            )));
        }
        let resource = match flag {
            1 => Resource::Time,
            CANCELED => Resource::Canceled,
            _ => Resource::Memory,
        };
        let limit = match resource {
            Resource::Time => self
                .time
                .map_or(0, |t| u64::try_from(t.as_millis()).unwrap_or(u64::MAX)),
            Resource::Memory => self.memory.unwrap_or(0),
            Resource::States | Resource::Depth | Resource::Canceled => 0,
        };
        Ok(Some(Exhausted {
            resource,
            limit,
            observed: inner.observed.load(Ordering::Relaxed),
            elapsed_ms: millis(inner.started.elapsed()),
        }))
    }

    /// The stop of a run that ends because a set does not fit the memory
    /// limit: `None` when `message` is another refusal. Without a limit, a
    /// set may take [`dive_value::MAX_SET_BYTES`].
    ///
    /// ```
    /// use std::time::Duration;
    /// use dive_runtime::budget::{Budget, Phase};
    /// let budget = Budget::new(None, Some(1 << 30));
    /// let refusal = "building a set that takes more memory than the limit leaves (--max-memory)";
    /// let stop = budget.set_over_limit(refusal, Phase::Search, Duration::ZERO);
    /// assert!(stop.is_some_and(|stop| stop.limit == 1 << 30));
    /// assert!(budget.set_over_limit("RECURSIVE", Phase::Search, Duration::ZERO).is_none());
    /// ```
    #[must_use]
    pub fn set_over_limit(
        &self,
        message: &str,
        phase: Phase,
        elapsed: Duration,
    ) -> Option<Stopped> {
        dive_value::refused_for_memory(message).then(|| Stopped {
            resource: Resource::Memory,
            limit: self.memory.unwrap_or(dive_value::MAX_SET_BYTES),
            observed: match &self.signal {
                Some(inner) => inner.sampler.read(),
                None => resident_bytes(),
            }
            .unwrap_or(0),
            elapsed_ms: millis(elapsed),
            phase,
            set: Some(message.to_owned()),
        })
    }

    /// `verdict`, as a stop when it is a refusal that
    /// [`Self::set_over_limit`] recognizes.
    #[must_use]
    pub fn or_set_over_limit(
        &self,
        verdict: crate::Verdict,
        phase: Phase,
        elapsed: Duration,
    ) -> crate::Verdict {
        match &verdict {
            crate::Verdict::Unsupported { feature } => self
                .set_over_limit(feature, phase, elapsed)
                .map_or(verdict, |stop| crate::Verdict::Stopped(Box::new(stop))),
            _ => verdict,
        }
    }

    /// Actual memory samples of this armed run, if it has been started.
    #[must_use]
    pub fn memory_samples(&self) -> Option<MemorySamples> {
        let inner = self.signal.as_ref()?;
        let points = inner.sample_points.load(Ordering::Acquire);
        let count = inner.sample_count.load(Ordering::Relaxed);
        let unavailable = inner.unavailable.load(Ordering::Relaxed);
        Some(MemorySamples {
            count,
            maximum: (count != 0).then(|| inner.sample_maximum.load(Ordering::Relaxed)),
            initial: points & (1 << 1) != 0,
            final_sample: points & (1 << 3) != 0,
            unavailable: (unavailable != 0).then(|| SamplePoint::from_flag(unavailable)),
        })
    }
}

/// Applies the owning watchdog's terminal observation to a safety result.
/// Genuine earlier errors and witnesses retain their precedence; only a
/// successful exhaustion is replaced by a resource stop or measurement error.
pub fn finish_result(
    result: &mut crate::CheckResult,
    finished: Result<Option<Exhausted>, MeasurementError>,
    phase: Phase,
) {
    if result.verdict != crate::Verdict::Success {
        return;
    }
    result.verdict = match finished {
        Ok(Some(exhausted)) => crate::Verdict::Stopped(Box::new(exhausted.during(phase))),
        Err(error) => crate::Verdict::BudgetMeasurement { error },
        Ok(None) => return,
    };
    result.counterexample = None;
    result.collision = None;
    result.tlc_prints_stats = false;
}

/// What a memory limit of `ceiling` keeps back from a set being built: the
/// allocations too small to be asked for, and the elements between two
/// requests ([`dive_value::SetRoom`]).
fn unasked(ceiling: u64) -> u64 {
    let least = 2 * dive_value::LARGE_ALLOCATION as u64;
    (ceiling / 256).max(least.min(ceiling / 8))
}

fn millis(d: Duration) -> u64 {
    u64::try_from(d.as_millis()).unwrap_or(u64::MAX)
}

/// `opts` with its budget armed, and the watchdog to keep alive for the run;
/// `opts` itself when the budget is unlimited or already armed. Entry points
/// that run several stages arm once, so the stages share one clock.
///
/// ```
/// use std::time::Duration;
/// use dive_runtime::{CheckOptions, budget::{Budget, arm}};
/// let opts = CheckOptions {
///     budget: Budget::new(Some(Duration::from_secs(60)), None),
///     ..CheckOptions::dive(0)
/// };
/// let (watchdog, armed) = arm(&opts).expect("watchdog thread starts");
/// assert!(watchdog.is_some() && armed.budget.is_armed());
/// let (again, _) = arm(&armed).expect("already armed");
/// assert!(again.is_none());
/// ```
///
/// # Errors
/// Returns [`StartError`] if a requested budget cannot be enforced.
pub fn arm(
    opts: &crate::CheckOptions,
) -> Result<(Option<Watchdog>, std::borrow::Cow<'_, crate::CheckOptions>), StartError> {
    match opts.budget.start()? {
        Some(watchdog) => {
            let armed = crate::CheckOptions {
                budget: watchdog.budget().clone(),
                ..opts.clone()
            };
            Ok((Some(watchdog), std::borrow::Cow::Owned(armed)))
        }
        None => Ok((None, std::borrow::Cow::Borrowed(opts))),
    }
}

/// The armed budget's watchdog thread; stops it when dropped.
#[derive(Debug)]
pub struct Watchdog {
    budget: Budget,
    thread: Option<JoinHandle<()>>,
    finished: bool,
    /// Keeps a set being built within the memory limit between two samples.
    _room: Option<dive_value::MemoryLimitScope>,
}

impl Watchdog {
    /// The armed budget, to hand to the run.
    #[must_use]
    pub const fn budget(&self) -> &Budget {
        &self.budget
    }

    /// Checks the clock and takes the final memory sample before publishing a result. Only the
    /// watchdog's owning entry point calls this; nested armed calls do not.
    ///
    /// # Errors
    /// Returns a typed failure when memory measurement is unavailable.
    pub fn finish(&mut self) -> Result<Option<Exhausted>, MeasurementError> {
        if self.finished {
            return self.budget.poll();
        }
        self.finished = true;
        let earlier = self.budget.poll();
        if let Some(inner) = &self.budget.signal {
            *inner.done.lock().unwrap_or_else(PoisonError::into_inner) = true;
            inner.wake.notify_all();
            if let Some(ceiling) = self.budget.memory {
                let _ = inner.sample(SamplePoint::Final, ceiling);
            }
            if let Some(limit) = self.budget.time {
                inner.check_time(limit);
            }
        }
        match earlier {
            Ok(None) => self.budget.poll(),
            prior => prior,
        }
    }
}

impl Drop for Watchdog {
    /// Stops the watchdog. A sample in flight is not waited for: the thread
    /// sees the stop when the sample returns and exits by itself.
    fn drop(&mut self) {
        if let Some(inner) = &self.budget.signal {
            *inner.done.lock().unwrap_or_else(PoisonError::into_inner) = true;
            inner.wake.notify_all();
        }
        if let Some(thread) = self.thread.take()
            && thread.is_finished()
        {
            let _ = thread.join();
        }
    }
}

/// How long the watchdog sleeps: one tick, or less when the time limit
/// expires sooner, so that it wakes at the deadline and not up to a tick
/// after it. A held deadline (`counted` is `None`) is not due.
fn next_wait(tick: Duration, limit: Option<Duration>, counted: Option<Duration>) -> Duration {
    match (limit, counted) {
        (Some(limit), Some(counted)) => limit.saturating_sub(counted).min(tick),
        _ => tick,
    }
}

fn watch(inner: &Inner, time: Option<Duration>, memory: Option<u64>) {
    let started = inner.started;
    // Initial sampling completed before spawning; background sampling waits
    // a full period. The owner supplies the terminal observation.
    let mut sampled = started;
    let tick = time.map_or(TICK, |t| (t / 10).clamp(Duration::from_millis(1), TICK));
    let mut done = inner.done.lock().unwrap_or_else(PoisonError::into_inner);
    loop {
        if *done || inner.tripped.load(Ordering::Relaxed) != 0 {
            return;
        }
        if let Some(limit) = time
            && inner.check_time(limit)
        {
            return;
        }
        if let Some(ceiling) = memory
            && sampled.elapsed() >= MEMORY_EVERY
        {
            sampled = Instant::now();
            drop(done);
            let rss = inner.sampler.read();
            done = inner.done.lock().unwrap_or_else(PoisonError::into_inner);
            if *done {
                return;
            }
            if inner
                .record_sample(SamplePoint::Periodic, rss, ceiling)
                .is_err()
            {
                return;
            }
        }
        let wait = next_wait(tick, time, inner.counted(started.elapsed()));
        done = inner
            .wake
            .wait_timeout(done, wait)
            .unwrap_or_else(PoisonError::into_inner)
            .0;
    }
}

/// The process's memory, where the platform reports it: resident plus
/// swapped pages on Linux (a process that swaps still counts), resident pages
/// on macOS.
#[must_use]
pub fn resident_bytes() -> Option<u64> {
    if cfg!(target_os = "linux") {
        let text = std::fs::read_to_string("/proc/self/status").ok()?;
        linux_process_bytes(&text)
    } else {
        native_resident_bytes()
    }
}

#[cfg(target_os = "macos")]
fn native_resident_bytes() -> Option<u64> {
    memory_stats::memory_stats().and_then(|sample| u64::try_from(sample.physical_mem).ok())
}
#[cfg(not(target_os = "macos"))]
fn native_resident_bytes() -> Option<u64> {
    None
}

/// The machine's physical memory, where the platform reports it; read once
/// per process.
#[must_use]
pub fn physical_bytes() -> Option<u64> {
    static PHYSICAL: OnceLock<Option<u64>> = OnceLock::new();
    *PHYSICAL.get_or_init(|| {
        if cfg!(target_os = "linux") {
            std::fs::read_to_string("/proc/meminfo")
                .ok()
                .and_then(|text| kib_field(&text, "MemTotal:"))
        } else if cfg!(target_os = "macos") {
            command_number(Command::new("/usr/sbin/sysctl").args(["-n", "hw.memsize"]))
        } else {
            None
        }
    })
}

/// The memory this process may use: physical memory, or the smallest limit
/// of its control group or of a group above it where that is lower; read
/// once per process. `None` where physical memory is unknown.
#[must_use]
pub fn usable_bytes() -> Option<u64> {
    static USABLE: OnceLock<Option<u64>> = OnceLock::new();
    *USABLE.get_or_init(|| {
        let limit = cfg!(target_os = "linux")
            .then(|| std::fs::read_to_string("/proc/self/cgroup").ok())
            .flatten()
            .and_then(|membership| {
                cgroup_limit(&membership, Path::new("/sys/fs/cgroup"), &|file| {
                    std::fs::read_to_string(file).ok()
                })
            });
        physical_bytes().map(|physical| limit.map_or(physical, |limit| physical.min(limit)))
    })
}

/// The smallest memory limit of the control groups `membership`
/// (`/proc/self/cgroup`) names and of their ancestors, with the hierarchies
/// mounted under `root`: `memory.max` of version 2 and
/// `memory/memory.limit_in_bytes` of version 1. `read` gives a file's text.
/// `None` where no limit is set.
fn cgroup_limit(
    membership: &str,
    root: &Path,
    read: &dyn Fn(&Path) -> Option<String>,
) -> Option<u64> {
    membership
        .lines()
        .filter_map(|line| {
            let mut fields = line.splitn(3, ':');
            let (id, controllers, group) = (fields.next()?, fields.next()?, fields.next()?);
            let (mount, file) = if id == "0" && controllers.is_empty() {
                (root.to_path_buf(), "memory.max")
            } else if controllers.split(',').any(|name| name == "memory") {
                (root.join("memory"), "memory.limit_in_bytes")
            } else {
                return None;
            };
            // In a container the group's path may be absent under the mount,
            // whose root then holds the container's limit.
            Path::new(group.trim_start_matches('/'))
                .ancestors()
                .filter_map(|group| read(&mount.join(group).join(file))?.trim().parse().ok())
                .min()
        })
        .min()
}

/// The default memory ceiling, `--max-memory auto`: half of physical memory.
/// TLC's default footprint is its JVM heap (a quarter of physical memory)
/// plus off-heap fingerprint storage and its disk queue; dive keeps all of
/// that resident, so half keeps dive's capacity at least TLC's while still
/// stopping a runaway run before it exhausts the machine. `None`
/// where physical memory is unknown. A finite budget validates process-memory
/// availability independently when it is armed.
///
/// ```
/// if let Some(bytes) = dive_runtime::budget::default_memory() {
///     assert!(bytes > 0);
/// }
/// ```
#[must_use]
pub fn default_memory() -> Option<u64> {
    physical_bytes()
        .map(|bytes| bytes / 2)
        .filter(|bytes| *bytes != 0)
}

fn linux_process_bytes(text: &str) -> Option<u64> {
    kib_field(text, "VmRSS:")?.checked_add(kib_field(text, "VmSwap:")?)
}

fn kib_field(text: &str, key: &str) -> Option<u64> {
    let line = text.lines().find(|line| line.starts_with(key))?;
    let kib: u64 = line
        .strip_prefix(key)?
        .trim()
        .strip_suffix("kB")?
        .trim()
        .parse()
        .ok()?;
    kib.checked_mul(1024)
}

fn command_number(command: &mut Command) -> Option<u64> {
    let output = command.output().ok()?;
    if !output.status.success() {
        return None;
    }
    String::from_utf8(output.stdout).ok()?.trim().parse().ok()
}

#[cfg(test)]
mod tests {
    #![allow(clippy::expect_used, reason = "watchdog controls")]
    use super::*;

    #[test]
    fn a_small_memory_limit_keeps_back_what_is_not_asked_for() {
        assert_eq!(unasked(4 << 30), 16 << 20);
        for ceiling in [120 << 20, 300 << 20, 1 << 30] {
            assert_eq!(unasked(ceiling), 4 << 20, "{ceiling}");
        }
        assert_eq!(unasked(16 << 20), 2 << 20);
        assert_eq!(unasked(1), 0);
    }

    #[test]
    fn the_smallest_control_group_limit_is_read_in_both_versions() {
        let limit = |membership: &str, files: &[(&str, &str)]| {
            cgroup_limit(membership, Path::new("/cg"), &|file| {
                files
                    .iter()
                    .find(|(name, _)| Path::new(name) == file)
                    .map(|(_, text)| (*text).to_owned())
            })
        };
        let unified = [
            ("/cg/a/b/memory.max", "max\n"),
            ("/cg/a/memory.max", "4096\n"),
            ("/cg/memory.max", "8192\n"),
        ];
        assert_eq!(limit("0::/a/b\n", &unified), Some(4096));
        assert_eq!(limit("0::/\n", &unified), Some(8192));
        assert_eq!(limit("0::/other\n", &[]), None);
        let first = [
            ("/cg/memory/memory.limit_in_bytes", "1024\n"),
            ("/cg/memory.max", "1\n"),
        ];
        assert_eq!(
            limit("5:cpu:/x\n4:memory:/docker/abc\n", &first),
            Some(1024)
        );
        assert_eq!(limit("5:cpu:/x\n", &first), None);
    }

    #[test]
    fn an_armed_memory_limit_bounds_a_set_being_built() {
        let watchdog = Budget::new(None, Some(1000 << 20))
            .start_with_sampler(
                |_, _, _| std::thread::Builder::new().spawn(|| {}),
                Sampler::Injected(Arc::new(|| Some(400 << 20))),
            )
            .expect("initial measurement")
            .expect("finite budget");
        assert_eq!(dive_value::memory_allows(596 << 20), Some(true));
        assert_eq!(dive_value::memory_allows((596 << 20) + 1), Some(false));
        assert_eq!(watchdog.budget().poll().expect("measurement"), None);
        drop(watchdog);
        assert_eq!(dive_value::memory_allows(601 << 20), None);
    }

    fn wait_for(budget: &Budget) -> Option<Exhausted> {
        let started = Instant::now();
        while started.elapsed() < Duration::from_secs(10) {
            if let Some(e) = budget.poll().expect("measurement") {
                return Some(e);
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        None
    }

    #[test]
    fn a_spawn_failure_is_distinct_from_an_unlimited_budget() {
        let limited = Budget::new(Some(Duration::from_secs(60)), None);
        let error = limited
            .start_with(|_, _, _| Err(std::io::Error::other("injected thread exhaustion")))
            .expect_err("a requested watchdog must not disappear");
        assert!(error.to_string().contains(START_FAILURE_CODE));
        assert!(error.to_string().contains("injected thread exhaustion"));
        assert!(
            error
                .to_string()
                .contains("--time-limit none --max-memory none")
        );
        assert!(std::error::Error::source(&error).is_some());
        assert!(!limited.is_armed());
        assert!(!limited.is_unlimited());

        let attempted = std::cell::Cell::new(false);
        let unlimited = Budget::unlimited()
            .start_with(|_, _, _| {
                attempted.set(true);
                Err(std::io::Error::other(
                    "must not attempt an unlimited watchdog",
                ))
            })
            .expect("unlimited needs no host resource");
        assert!(unlimited.is_none());
        assert!(!attempted.get());
    }

    #[test]
    fn an_expired_time_limit_trips_with_the_elapsed_time() {
        let watchdog = Budget::new(Some(Duration::from_millis(20)), None)
            .start()
            .expect("watchdog thread starts")
            .expect("watchdog");
        let e = wait_for(watchdog.budget()).expect("trips");
        assert_eq!(e.resource, Resource::Time);
        assert_eq!(e.limit, 20);
        assert!(e.observed >= 20);
    }

    #[test]
    fn a_memory_ceiling_below_the_footprint_trips_where_memory_is_known() {
        if resident_bytes().is_none() {
            return;
        }
        let watchdog = Budget::new(None, Some(1))
            .start()
            .expect("watchdog thread starts")
            .expect("watchdog");
        let e = wait_for(watchdog.budget()).expect("trips");
        assert_eq!((e.resource, e.limit), (Resource::Memory, 1));
        assert!(e.observed > 1);
    }

    #[test]
    fn generous_limits_and_unarmed_budgets_never_trip() {
        let watchdog = Budget::new(Some(Duration::from_secs(3600)), Some(u64::MAX))
            .start()
            .expect("watchdog thread starts")
            .expect("watchdog");
        std::thread::sleep(Duration::from_millis(150));
        assert!(watchdog.budget().poll().expect("measurement").is_none());
        assert!(
            Budget::new(Some(Duration::ZERO), None)
                .poll()
                .expect("measurement")
                .is_none()
        );
        assert!(Budget::unlimited().start().expect("unlimited").is_none());
        // An armed budget is not armed twice.
        assert!(watchdog.budget().start().expect("armed").is_none());
    }

    #[test]
    fn a_held_time_limit_counts_only_after_release() {
        let mut watchdog = Budget::new(Some(Duration::ZERO), None)
            .hold_time_until(HoldPoint::TemporalAtoms)
            .start()
            .expect("watchdog thread starts")
            .expect("watchdog");
        std::thread::sleep(Duration::from_millis(20));
        assert!(watchdog.budget().poll().expect("measurement").is_none());
        let control = EvaluationControl::new(watchdog.budget(), Phase::Temporal).expect("control");
        // Another point does not release it.
        control.release_held_time(HoldPoint::Search);
        std::thread::sleep(Duration::from_millis(20));
        assert!(watchdog.budget().poll().expect("measurement").is_none());
        control.release_held_time(HoldPoint::TemporalAtoms);
        // A held zero limit is exhausted as soon as it is released.
        assert!(watchdog.budget().poll().expect("measurement").is_some());
        let exhausted = watchdog
            .finish()
            .expect("measurement")
            .expect("released zero limit is exhausted");
        assert_eq!(exhausted.resource, Resource::Time);
        // The counted time starts at release, not at arming.
        assert!(exhausted.elapsed_ms >= 20, "{exhausted:?}");
        assert!(exhausted.observed < exhausted.elapsed_ms, "{exhausted:?}");
    }

    #[test]
    fn linux_memory_requires_both_checked_components() {
        assert_eq!(
            linux_process_bytes("VmRSS: 2 kB\nVmSwap: 3 kB\n"),
            Some(5 * 1024)
        );
        for text in [
            "VmRSS: 2 kB\n",
            "VmRSS: 2 kB\nVmSwap: bad kB\n",
            "VmRSS: 2 kB\nVmSwap: 18446744073709551615 kB\n",
            "VmRSS: 18014398509481983 kB\nVmSwap: 1 kB\n",
        ] {
            assert_eq!(linux_process_bytes(text), None, "{text}");
        }
    }

    #[test]
    fn the_platform_reports_memory_on_linux_and_macos() {
        if cfg!(any(target_os = "linux", target_os = "macos")) {
            assert!(resident_bytes().is_some_and(|b| b > 0));
            assert!(physical_bytes().is_some_and(|b| b > resident_bytes().unwrap_or(0)));
        }
    }
    fn injected(sample: impl Fn() -> Option<u64> + Send + Sync + 'static) -> Watchdog {
        Budget::new(None, Some(100))
            .start_with_sampler(
                |inner, time, memory| {
                    std::thread::Builder::new().spawn(move || watch(&inner, time, memory))
                },
                Sampler::Injected(Arc::new(sample)),
            )
            .expect("initial observation succeeds")
            .expect("finite budget")
    }

    #[test]
    fn an_initial_measurement_failure_never_starts_an_unguarded_run() {
        let attempted = std::cell::Cell::new(false);
        let error = Budget::new(None, Some(100))
            .start_with_sampler(
                |_, _, _| {
                    attempted.set(true);
                    Err(std::io::Error::other("must not spawn"))
                },
                Sampler::Injected(Arc::new(|| None)),
            )
            .expect_err("observation must fail closed");
        assert!(matches!(
            error,
            StartError::Measurement(MeasurementError {
                point: SamplePoint::Initial,
                kind: MeasurementKind::Process
            })
        ));
        assert!(!attempted.get());
        assert!(error.to_string().contains(MEASUREMENT_FAILURE_CODE));
    }

    #[test]
    fn initial_and_final_samples_are_shared_and_finish_is_idempotent() {
        let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let reads = calls.clone();
        let mut watchdog = injected(move || {
            Some(if reads.fetch_add(1, Ordering::Relaxed) == 0 {
                10
            } else {
                20
            })
        });
        assert!(watchdog.budget().start().expect("already armed").is_none());
        assert_eq!(watchdog.finish(), Ok(None));
        assert_eq!(watchdog.finish(), Ok(None));
        assert_eq!(calls.load(Ordering::Relaxed), 2);
        assert_eq!(
            watchdog.budget().memory_samples(),
            Some(MemorySamples {
                count: 2,
                maximum: Some(20),
                initial: true,
                final_sample: true,
                unavailable: None
            })
        );
    }

    #[test]
    fn final_unknown_memory_is_a_typed_error_never_a_zero_byte_stop() {
        let calls = std::sync::atomic::AtomicUsize::new(0);
        let mut watchdog =
            injected(move || (calls.fetch_add(1, Ordering::Relaxed) == 0).then_some(10));
        assert_eq!(
            watchdog.finish(),
            Err(MeasurementError::unavailable(SamplePoint::Final))
        );
        assert_eq!(
            watchdog.budget().poll(),
            Err(MeasurementError::unavailable(SamplePoint::Final))
        );
        assert_eq!(
            watchdog.budget().memory_samples(),
            Some(MemorySamples {
                count: 1,
                maximum: Some(10),
                initial: true,
                final_sample: false,
                unavailable: Some(SamplePoint::Final)
            })
        );
    }

    #[test]
    fn final_excess_has_the_real_observed_bytes() {
        let calls = std::sync::atomic::AtomicUsize::new(0);
        let mut watchdog = injected(move || {
            Some(if calls.fetch_add(1, Ordering::Relaxed) == 0 {
                10
            } else {
                101
            })
        });
        let stopped = watchdog.finish().expect("measurement").expect("excess");
        assert_eq!(
            (stopped.resource, stopped.limit, stopped.observed),
            (Resource::Memory, 100, 101)
        );
        assert_eq!(
            watchdog.budget().memory_samples().expect("armed").maximum,
            Some(101)
        );
    }

    #[test]
    fn the_watchdog_sleeps_no_longer_than_the_time_left() {
        let ms = Duration::from_millis;
        assert_eq!(
            next_wait(TICK, Some(ms(120_000)), Some(ms(119_990))),
            ms(10)
        );
        assert_eq!(next_wait(TICK, Some(ms(120_000)), Some(ms(100))), TICK);
        assert_eq!(next_wait(TICK, Some(ms(120_000)), Some(ms(120_001))), ms(0));
        // A held deadline and an unlimited run keep the plain tick.
        assert_eq!(next_wait(TICK, Some(ms(120_000)), None), TICK);
        assert_eq!(next_wait(TICK, None, Some(ms(7))), TICK);
    }

    #[test]
    fn a_periodic_sensor_failure_interrupts_without_fabricating_exhaustion() {
        let calls = std::sync::atomic::AtomicUsize::new(0);
        let mut watchdog =
            injected(move || (calls.fetch_add(1, Ordering::Relaxed) == 0).then_some(10));
        let started = Instant::now();
        while watchdog.budget().poll() == Ok(None) && started.elapsed() < Duration::from_secs(5) {
            std::thread::sleep(Duration::from_millis(5));
        }
        let expected = Err(MeasurementError::unavailable(SamplePoint::Periodic));
        assert_eq!(watchdog.budget().poll(), expected);
        assert_eq!(
            watchdog.finish(),
            expected,
            "retain the first observed failure"
        );
    }

    #[test]
    fn zero_time_is_known_before_the_watchdog_can_run() {
        let mut watchdog = Budget::new(Some(Duration::ZERO), None)
            .start_with(|_, _, _| std::thread::Builder::new().spawn(|| {}))
            .expect("spawn")
            .expect("finite");
        let stop = watchdog
            .budget()
            .poll()
            .expect("clock")
            .expect("zero budget");
        assert_eq!((stop.resource, stop.limit), (Resource::Time, 0));
        assert_eq!(
            watchdog.finish().expect("clock").expect("stop").resource,
            Resource::Time
        );
    }

    #[test]
    fn final_clock_check_does_not_depend_on_watchdog_scheduling() {
        let mut watchdog = Budget::new(Some(Duration::from_millis(1)), None)
            .start_with(|_, _, _| std::thread::Builder::new().spawn(|| {}))
            .expect("spawn")
            .expect("finite");
        std::thread::sleep(Duration::from_millis(3));
        assert_eq!(
            watchdog.budget().poll(),
            Ok(None),
            "injected watchdog performs no checks"
        );
        let stop = watchdog.finish().expect("clock").expect("deadline");
        assert_eq!((stop.resource, stop.limit), (Resource::Time, 1));
        assert!(stop.observed >= 1);
    }
}

/// The run evidence used to classify cooperative evaluator interruption.
///
/// This is passed explicitly through checker classification helpers. Its opaque
/// identity prevents another driver's interruption becoming this run's stop.
#[derive(Debug)]
pub struct EvaluationControl {
    budget: Budget,
    phase: Phase,
    identity: u64,
}

impl dive_eval::HostControl for EvaluationControl {
    fn check(&self) -> Result<(), dive_eval::Interrupted> {
        match self.budget.poll() {
            Ok(None) => Ok(()),
            Ok(Some(_)) | Err(_) => Err(dive_eval::Interrupted::new(self.identity)),
        }
    }
}

/// Checks producer assumptions under the already armed startup budget.
/// Binding and independent validation retain their own explicit boundaries.
#[doc(hidden)]
#[must_use]
pub fn check_assumptions(model: &dive_model::Model, budget: &Budget) -> Option<crate::Verdict> {
    let control = match EvaluationControl::new(budget, Phase::Startup) {
        Ok(control) => control,
        Err(error) => {
            return Some(crate::Verdict::InternalError {
                message: error.to_string(),
            });
        }
    };
    let _scope = match control.enter(&model.evaluator) {
        Ok(scope) => scope,
        Err(error) => {
            return Some(crate::Verdict::InternalError {
                message: error.to_string(),
            });
        }
    };
    match model.check_assumptions() {
        dive_eval::AssumptionOutcome::AllTrue => None,
        dive_eval::AssumptionOutcome::False {
            property, message, ..
        } => Some(crate::Verdict::AssumptionFalse { property, message }),
        dive_eval::AssumptionOutcome::Error { error, message, .. } => Some(
            control
                .verdict(&error)
                .unwrap_or_else(|| crate::class::assumption_error(&error, message)),
        ),
    }
}

impl EvaluationControl {
    /// Makes an explicit context from the already armed budget and actual phase.
    ///
    /// # Errors
    /// The native identity representation is exhausted.
    pub fn new(budget: &Budget, phase: Phase) -> Result<Arc<Self>, dive_eval::HostControlConflict> {
        // Pointer identity is opaque and never dereferenced. Retaining this
        // budget retains its signal, so another live run cannot reuse it.
        let identity = budget
            .signal
            .as_ref()
            .map_or(Ok(0), |signal| u64::try_from(Arc::as_ptr(signal) as usize))
            .map_err(|_| dive_eval::HostControlConflict)?;
        Ok(Arc::new(Self {
            budget: budget.clone(),
            phase,
            identity,
        }))
    }

    /// Starts a test deadline held until `point` ([`Budget::hold_time_until`]);
    /// does nothing for an ordinary budget or another point.
    #[doc(hidden)]
    pub fn release_held_time(&self, point: HoldPoint) {
        self.budget.release_held_time(point);
    }

    /// Installs this phase's context for evaluator loop checkpoints.
    /// Unlimited and unarmed budgets install a no-op owner scope, so another
    /// driver cannot replace control while this evaluator is in use.
    ///
    /// # Errors
    /// Another driver owns the evaluator's control registration.
    pub fn enter(
        self: &Arc<Self>,
        evaluator: &dive_eval::Evaluator,
    ) -> Result<dive_eval::HostControlScope, dive_eval::HostControlConflict> {
        evaluator.host_control(Some(self.clone()))
    }

    /// Matches this context's interruption to actual exhaustion or measurement failure.
    /// A genuine evaluation error or another owner's interruption returns `None`.
    #[must_use]
    pub fn verdict(&self, error: &dive_eval::EvalError) -> Option<crate::Verdict> {
        if !self.owns(error) {
            return None;
        }
        match self.budget.poll() {
            Ok(Some(exhausted)) => Some(crate::Verdict::Stopped(Box::new(
                exhausted.during(self.phase),
            ))),
            Err(error) => Some(crate::Verdict::BudgetMeasurement { error }),
            Ok(None) => None,
        }
    }

    /// Whether this typed interruption belongs to the same armed run.
    /// Identity alone is not proof that a resource was exhausted.
    #[must_use]
    pub fn owns(&self, error: &dive_eval::EvalError) -> bool {
        self.identity != 0
            && self.budget.is_armed()
            && !self.budget.is_unlimited()
            && error
                .interruption()
                .is_some_and(|interruption| interruption.token() == self.identity)
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "deterministic armed-control evidence")]
mod evaluator_controls {
    use super::*;
    use dive_eval::HostControl;

    #[test]
    fn measurement_failure_interrupts_only_its_owner_and_never_fabricates_exhaustion() {
        let watchdog = Budget::new(None, Some(100))
            .start_with_sampler(
                |_, _, _| std::thread::Builder::new().spawn(|| {}),
                Sampler::Injected(Arc::new(|| Some(10))),
            )
            .expect("initial measurement")
            .expect("finite budget");
        let control = EvaluationControl::new(watchdog.budget(), Phase::Search).expect("control");
        assert_eq!(control.check(), Ok(()));
        let failure = MeasurementError::unavailable(SamplePoint::Periodic);
        assert_eq!(
            watchdog
                .budget()
                .signal
                .as_ref()
                .expect("armed")
                .record_sample(SamplePoint::Periodic, None, 100),
            Err(failure)
        );
        let error = dive_eval::EvalError::interrupted(control.check().expect_err("interrupt"));
        assert_eq!(
            control.verdict(&error),
            Some(crate::Verdict::BudgetMeasurement { error: failure })
        );
        let temporal =
            EvaluationControl::new(watchdog.budget(), Phase::Temporal).expect("same run");
        assert_eq!(
            temporal.verdict(&error),
            Some(crate::Verdict::BudgetMeasurement { error: failure })
        );
        let genuine = dive_eval::EvalError::general("host interrupted evaluation");
        assert!(control.verdict(&genuine).is_none());
        let other = Budget::new(Some(Duration::from_secs(3600)), None)
            .start()
            .expect("thread")
            .expect("watchdog");
        let other = EvaluationControl::new(other.budget(), Phase::Search).expect("other owner");
        assert!(other.verdict(&error).is_none());
    }

    #[test]
    fn contexts_require_actual_exhaustion_of_the_same_signal_and_keep_the_current_phase() {
        let watchdog = Budget::new(Some(Duration::from_secs(3600)), None)
            .start()
            .expect("thread")
            .expect("watchdog");
        let budget = watchdog.budget();
        let search = EvaluationControl::new(budget, Phase::Search).expect("search control");
        let temporal = EvaluationControl::new(budget, Phase::Temporal).expect("temporal control");
        let fake = dive_eval::EvalError::interrupted(dive_eval::Interrupted::new(search.identity));
        assert!(search.owns(&fake));
        assert!(
            search.verdict(&fake).is_none(),
            "identity alone is not exhaustion"
        );
        budget.trip_for_test();
        let error = std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    dive_eval::EvalError::interrupted(search.check().expect_err("interrupted"))
                })
                .join()
                .expect("worker")
        });
        assert!(
            matches!(search.verdict(&error),Some(crate::Verdict::Stopped(stop)) if stop.phase==Phase::Search)
        );
        assert!(
            matches!(temporal.verdict(&error),Some(crate::Verdict::Stopped(stop)) if stop.phase==Phase::Temporal)
        );
        let other_watchdog = Budget::new(Some(Duration::from_secs(3600)), None)
            .start()
            .expect("thread")
            .expect("watchdog");
        other_watchdog.budget().trip_for_test();
        let other =
            EvaluationControl::new(other_watchdog.budget(), Phase::Capture).expect("other run");
        assert!(!other.owns(&error));
        assert!(other.verdict(&error).is_none());
        for unarmed in [Budget::unlimited(), Budget::new(Some(Duration::ZERO), None)] {
            let control = EvaluationControl::new(&unarmed, Phase::Search).expect("control");
            assert!(!control.owns(&error));
            assert!(control.verdict(&error).is_none());
        }
        let genuine = dive_eval::EvalError::general("host interrupted evaluation");
        assert!(search.verdict(&genuine).is_none());
    }
}

#[cfg(test)]
#[allow(
    clippy::expect_used,
    clippy::panic,
    reason = "deterministic assumption control evidence"
)]
mod assumption_controls {
    use super::*;

    const LOOP: &str = "PrintT(\"before-loop\") /\\ (\\A i \\in 1..4096: i = i)";

    fn model(assumption: &str, options: &crate::CheckOptions) -> dive_model::Model {
        let source = format!(
            "---- MODULE ControlledAssume ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             ASSUME {assumption}\nInit == x = 0\nNext == x' = x\n====\n"
        );
        let analysis = dive_sema::analyze_source(
            "ControlledAssume.tla",
            &source,
            &dive_sema::Options::default(),
        );
        let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
        let config = dive_config::parse("INIT Init\nNEXT Next\n")
            .into_config()
            .expect("config");
        dive_model::bind(
            ir,
            &config,
            &dive_model::BindOptions {
                eval: options.eval,
                symmetry_liveness: options.symmetry_liveness,
                no_deadlock: false,
                host: None,
            },
        )
        .expect("bind")
    }

    #[test]
    fn producer_assumption_loops_stop_with_their_owner_and_restore_control() {
        for options in [crate::CheckOptions::tlc(0, 0), crate::CheckOptions::dive(0)] {
            let model = model(LOOP, &options);
            let watchdog = Budget::new(Some(Duration::from_secs(3600)), None)
                .start()
                .expect("watchdog")
                .expect("finite budget");
            watchdog.budget().trip_for_test();
            assert!(matches!(
                check_assumptions(&model, watchdog.budget()),
                Some(crate::Verdict::Stopped(stop)) if stop.phase == Phase::Startup
            ));
            let prints = model.take_output();
            assert_eq!(prints.len(), 1);
            assert!(prints[0].contains("before-loop"));
            // A stopped assumption did not cache false/error truth, and its
            // scope did not leave the expired capability on this evaluator.
            assert!(matches!(
                model.check_assumptions(),
                dive_eval::AssumptionOutcome::AllTrue
            ));
            assert_eq!(model.take_output().len(), 1);
        }
    }

    #[test]
    fn real_assumption_failures_keep_their_class_before_a_checkpoint() {
        for options in [crate::CheckOptions::tlc(0, 0), crate::CheckOptions::dive(0)] {
            let watchdog = Budget::new(Some(Duration::from_secs(3600)), None)
                .start()
                .expect("watchdog")
                .expect("finite budget");
            watchdog.budget().trip_for_test();
            // A deciding false/error before a cooperative checkpoint keeps
            // its genuine class, including when the signal has already tripped.
            for budget in [&Budget::unlimited(), watchdog.budget()] {
                assert!(matches!(
                    check_assumptions(&model("FALSE", &options), budget),
                    Some(crate::Verdict::AssumptionFalse { .. })
                ));
                assert!(matches!(
                    check_assumptions(&model("1 \\div 0 = 0", &options), budget),
                    Some(crate::Verdict::EvaluationError {
                        site: crate::ErrorSite::Assumption,
                        code: 2105,
                        reported: 2105,
                        ..
                    })
                ));
                assert_eq!(check_assumptions(&model("TRUE", &options), budget), None);
            }
        }
    }

    #[test]
    fn assumption_measurement_failure_remains_a_measurement_failure() {
        for options in [crate::CheckOptions::tlc(0, 0), crate::CheckOptions::dive(0)] {
            let model = model(LOOP, &options);
            let watchdog = Budget::new(None, Some(100))
                .start_with_sampler(
                    |_, _, _| std::thread::Builder::new().spawn(|| {}),
                    Sampler::Injected(Arc::new(|| Some(10))),
                )
                .expect("initial measurement")
                .expect("finite budget");
            let failure = MeasurementError::unavailable(SamplePoint::Periodic);
            assert_eq!(
                watchdog
                    .budget()
                    .signal
                    .as_ref()
                    .expect("armed")
                    .record_sample(SamplePoint::Periodic, None, 100),
                Err(failure)
            );
            assert_eq!(
                check_assumptions(&model, watchdog.budget()),
                Some(crate::Verdict::BudgetMeasurement { error: failure })
            );
            assert_eq!(model.take_output().len(), 1);
        }
    }
}
