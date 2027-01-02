//! The budget of a check: the cancel flag, the deadline and `--max-memory`.
//!
//! [`supervise`] is `check.py`'s supervisor. It runs the strategy on a
//! thread of its own and watches the budget from the caller's thread: at
//! the deadline, at an interrupt, or when the process has grown by more
//! than `--max-memory` since the check began, it signals a stop at once,
//! whether the strategy is binding a model, running Core or replaying a
//! witness. Rows delivered before the stop stay delivered. The supervisor
//! joins a cooperative worker and discards subsequent rows. A stalled
//! worker cannot delay the caller indefinitely (see [`retire`]).
//!
//! A strategy marks its last row as the answer ([`Output::answer`]). The
//! answer ends the check: a stop that comes while the strategy frees its
//! diagrams only cuts that short.
//!
//! [`limits`] gives a strategy its engine limits: the cancel hook, which
//! fires at the deadline or when the supervisor stops, and the share of
//! `--max-memory` the decision diagrams may use, as a node budget and a
//! memory estimate. A strategy hands [`Watch::limits`] to the engine and
//! passes every engine error through [`Watch::reason`], so a deadline is
//! reported as `time limit` and an interrupt as `interrupted`; a diagram
//! that outgrows its node budget is `memory exhausted`, as the Python
//! worker reports its `MemoryError`. [`Watch::bitset`] is the check before
//! the packed search allocates its membership bitset, which gives way to rows
//! when it does not fit.
//!
//! Ported from `scripts/symbolic/check.py` (`supervise`, auto's default
//! memory cap), `worker_process.py` (`limit_memory`) and the `Stopped` and
//! `MemoryError` arms of the worker mains.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::{Duration, Instant};

use dive_symbolic::limits::{DEFAULT_MEMORY_ESTIMATE, RECOMMENDED_STACK};
use dive_symbolic::packed::search::{BITSET_EXHAUSTED, MEMORY_EXHAUSTED};
use dive_symbolic::{Error, Limits, Row, StopReason};

use super::request::{Budget, CheckRequest, Outcome, Status};

/// The stop reason of a deadline, as the Python worker words it.
pub(super) const TIME_LIMIT: &str = "time limit";

/// How often the supervisor looks at the budget while a check runs.
pub(super) const POLL: Duration = Duration::from_millis(5);

/// Wait briefly for the worker to release its input, diagrams and other
/// local data. The engine polls, but a blocked read or an external
/// process need not respond to the stop flag. Never wait indefinitely
/// for one of those, or change the reason already chosen by the caller.
pub(super) fn retire(worker: std::thread::JoinHandle<()>) {
    let started = Instant::now();
    while !worker.is_finished() {
        if started.elapsed() >= Duration::from_millis(50) {
            return;
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    let _ = worker.join();
}

/// Bytes the native diagram manager spends on a decision node and its
/// unique-table slot.
const NODE_BYTES: u64 = 24;

/// The stop when no thread can be started for the check.
const NO_THREAD: &str = "the system did not start an engine thread";

/// The limits of one check and why it stopped.
#[derive(Debug)]
pub(super) struct Watch {
    limits: Limits,
    timed_out: Arc<AtomicBool>,
    max_memory: Option<u64>,
}

impl Watch {
    /// The limits to run the engine under.
    pub(super) fn limits(&self) -> &Limits {
        &self.limits
    }

    /// The same budget with no value past the size every check allows. A
    /// caller with another engine to ask leaves such a model to it.
    pub(super) fn without_large_values(mut self) -> Self {
        self.limits = self.limits.with_large_values(0);
        self
    }

    /// The same budget with half of the memory, for an attempt that the
    /// declared layout's diagrams are kept beside.
    pub(super) fn attempt(&self) -> Self {
        Self {
            limits: self.limits.clone(),
            timed_out: Arc::clone(&self.timed_out),
            max_memory: self.max_memory.map(|bytes| bytes / 2),
        }
    }

    /// Whether the deadline has passed.
    pub(super) fn timed_out(&self) -> bool {
        self.timed_out.load(Ordering::Relaxed)
    }

    /// `error` with a stop worded by its cause: the engine reports every
    /// stop of the cancel hook as an interrupt, and the deadline's is a
    /// `time limit`. A set that does not fit the memory limit is a stop.
    pub(super) fn reason(&self, error: Error) -> Error {
        match error {
            Error::Stopped(StopReason::Canceled) if self.timed_out() => {
                Error::Stopped(StopReason::Budget(TIME_LIMIT.to_owned()))
            }
            other => over_limit(other),
        }
    }

    /// The most rows a sparse packed membership set may hold: half of
    /// `--max-memory`, the dense bitset's share, at [`SPARSE_ROW_WORDS`] times
    /// the `bytes` of a row each.
    pub(super) fn sparse_rows(&self, bytes: usize) -> u64 {
        let bytes = u64::try_from(bytes).unwrap_or(u64::MAX);
        self.max_memory.map_or(u64::MAX, |budget| {
            budget / 2 / SPARSE_ROW_WORDS.saturating_mul(bytes).max(1)
        })
    }

    /// The bytes the tables of a packed temporal search may take: what a
    /// membership bitset of `bitset` bytes leaves of the packed search's half
    /// of `--max-memory`. A sparse search has given its hash set back.
    pub(super) fn graph(&self, bitset: u64) -> u64 {
        self.max_memory
            .map_or(u64::MAX, |budget| (budget / 2).saturating_sub(bitset))
    }

    /// Whether a packed membership bitset of `bytes` fits the memory
    /// budget: at most half of `--max-memory`, the share the decision
    /// diagrams get on the other routes. Call it before the search
    /// allocates the bitset. Without a budget the allocation itself
    /// decides (`packed::search` reserves it fallibly).
    ///
    /// # Errors
    ///
    /// The stop `compiled state bitset exceeds available memory`, the
    /// compiled worker's exit 4 under its address-space limit.
    pub(super) fn bitset(&self, bytes: u64) -> Result<(), Error> {
        match self.max_memory {
            Some(budget) if bytes > budget / 2 => Err(Error::Stopped(StopReason::Budget(
                BITSET_EXHAUSTED.to_owned(),
            ))),
            _ => Ok(()),
        }
    }
}

/// `error`, as a stop when it refuses a set for the memory it would take: a
/// larger limit can answer the question.
pub(super) fn over_limit(error: Error) -> Error {
    if error.is_unsupported() && dive_value::refused_for_memory(&error.to_string()) {
        Error::Stopped(StopReason::Budget(error.to_string()))
    } else {
        error
    }
}

/// `error` of a run in which a set did not fit the memory limit. A constant
/// that was not evaluated for that is left as an expression, which a
/// strategy may refuse for its form: a larger limit can answer the question.
fn without_room(error: Error) -> Error {
    match over_limit(error) {
        error if error.is_unsupported() => Error::Stopped(StopReason::Budget(format!(
            "{MEMORY_EXHAUSTED}: a set takes more than the limit leaves, and without its value: \
             {error}"
        ))),
        error => error,
    }
}

/// The rows' worth of memory one reached row costs a sparse packed search: the
/// hash set entry while the set doubles, and the row in its layer.
const SPARSE_ROW_WORDS: u64 = 4;

/// The engine limits of `budget`. The deadline starts now.
///
/// Without `max_memory`, the budget is [`default_memory`]. With it, the decision diagrams may hold half of it: a node
/// budget of that many bytes of nodes, and a memory estimate of the same
/// half (at most the default 512 MiB the Python engine gives CUDD), which
/// plans the garbage-collection threshold and the computed cache within it.
///
/// # Errors
///
/// None today; strategies call it with `?` so that a budget can refuse.
#[allow(
    clippy::unnecessary_wraps,
    reason = "every strategy calls it with `?`; a budget may refuse before the engine starts"
)]
pub(super) fn limits(budget: &Budget) -> Result<Watch, Error> {
    let timed_out = Arc::new(AtomicBool::new(false));
    let max_memory = bounded(budget.max_memory.or_else(default_memory));
    let mut limits = Limits::default();
    if let Some(progress) = &budget.search_progress {
        limits = limits.with_search_progress(progress.clone());
    }
    if let Some(progress) = &budget.path_progress {
        limits = limits.with_path_progress(progress.clone());
    }
    if let Some(bytes) = max_memory {
        let share = bytes / 2;
        let nodes = usize::try_from(share / NODE_BYTES).unwrap_or(usize::MAX);
        let estimate = usize::try_from(share)
            .unwrap_or(usize::MAX)
            .min(DEFAULT_MEMORY_ESTIMATE);
        limits = limits
            .with_node_budget(nodes)
            .with_memory_estimate(estimate);
    }
    if let Some(states) = budget.initial_predicate_above {
        limits = limits.with_initial_predicate_above(states);
    }
    if let Some(nodes) = budget.meeting_nodes {
        limits = limits.with_meeting_nodes(nodes);
    }
    let cancel = budget.cancel.clone();
    let deadline = budget
        .time_limit
        .and_then(|limit| Instant::now().checked_add(limit));
    if cancel.is_some() || deadline.is_some() {
        let fired = Arc::clone(&timed_out);
        limits = limits.with_cancel(Arc::new(move || {
            if cancel
                .as_ref()
                .is_some_and(|flag| flag.load(Ordering::Relaxed))
            {
                return true;
            }
            if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                fired.store(true, Ordering::Relaxed);
            }
            fired.load(Ordering::Relaxed)
        }));
    }
    Ok(Watch {
        limits,
        timed_out,
        max_memory,
    })
}

/// The memory budget of `max_memory`: `Some(u64::MAX)` is none.
pub(super) fn bounded(max_memory: Option<u64>) -> Option<u64> {
    max_memory.filter(|bytes| *bytes != u64::MAX)
}

/// The resident size a check with a resolved `budget` may reach.
pub(super) fn ceiling(budget: &Budget) -> Option<u64> {
    let bytes = bounded(budget.max_memory)?;
    let base = budget
        .memory_base
        .or_else(dive_runtime::budget::resident_bytes)?;
    Some(base.saturating_add(bytes))
}

/// A row on its way to the caller.
enum Event {
    /// A finished row that others may follow.
    Row(Row),
    /// The last row, and the status of the check.
    Answer(Row, Status),
}

/// Where a strategy delivers its rows.
#[derive(Clone, Copy)]
pub(super) struct Output<'a>(&'a (dyn Fn(Event) + Sync));

impl Output<'_> {
    /// Delivers a row that others may follow.
    pub(super) fn row(&self, row: Row) {
        (self.0)(Event::Row(row));
    }

    /// Delivers the last row of a check that ends with `status`, and returns
    /// that outcome. Nothing may be reported after it.
    pub(super) fn answer(&self, row: Row, status: Status) -> Outcome {
        (self.0)(Event::Answer(row, status));
        Outcome::Done(status)
    }
}

/// How a job that no stop ended has ended.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Ended<T> {
    /// Its last row is delivered.
    Answered(Status),
    /// It returned a value without giving an answer.
    Returned(T),
}

/// What the check's thread sends the supervisor.
enum Message<T> {
    /// A row.
    Event(Event),
    /// The end of the check.
    Done(Result<T, Error>),
}

/// What the supervisor stops a check for.
struct Monitor {
    /// The caller's cancel flag.
    cancel: Option<Arc<AtomicBool>>,
    /// The end of the time limit.
    deadline: Option<Instant>,
    /// The resident size the process may grow to.
    ceiling: Option<u64>,
}

impl Monitor {
    /// The stop the budget calls for now, if any: an interrupt first, then
    /// the deadline, then memory.
    fn check(&self) -> Result<(), Error> {
        if self
            .cancel
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Relaxed))
        {
            return Err(Error::Stopped(StopReason::Canceled));
        }
        if self
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            return Err(Error::Stopped(StopReason::Budget(TIME_LIMIT.to_owned())));
        }
        if let Some(ceiling) = self.ceiling
            && dive_runtime::budget::resident_bytes().is_some_and(|bytes| bytes > ceiling)
        {
            return Err(Error::Stopped(StopReason::Budget(
                MEMORY_EXHAUSTED.to_owned(),
            )));
        }
        Ok(())
    }
}

/// Watches a binding made before the check for the check's interrupt, memory
/// limit and time limit, which counts from this call.
///
/// # Errors
/// The watch cannot start.
pub(super) fn watch_startup(
    budget: &Budget,
) -> Result<Option<dive_runtime::budget::Watchdog>, dive_runtime::budget::StartError> {
    let mut budget = budget.clone();
    budget.max_memory = budget.max_memory.or_else(default_memory);
    dive_runtime::budget::Budget::new(budget.time_limit, ceiling(&budget))
        .with_cancel(budget.cancel)
        .start()
}

/// The control that ends an evaluation at `watchdog`'s stop.
pub(super) fn startup_control(
    watchdog: Option<&dive_runtime::budget::Watchdog>,
) -> Result<Option<Arc<dyn dive_eval::HostControl>>, dive_eval::HostControlConflict> {
    use dive_runtime::budget::{EvaluationControl, Phase};
    watchdog
        .map(|watchdog| EvaluationControl::new(watchdog.budget(), Phase::Startup))
        .transpose()
        .map(|control| control.map(|control| control as Arc<dyn dive_eval::HostControl>))
}

/// The stop that `watchdog` calls for, worded as [`Monitor::check`] does.
pub(super) fn startup_stop(watchdog: &dive_runtime::budget::Watchdog) -> Option<Error> {
    use dive_runtime::budget::Resource;
    let reason = match watchdog.budget().poll().ok()??.resource {
        Resource::Canceled => StopReason::Canceled,
        Resource::Memory => StopReason::Budget(MEMORY_EXHAUSTED.to_owned()),
        _ => StopReason::Budget(TIME_LIMIT.to_owned()),
    };
    Some(Error::Stopped(reason))
}

/// The memory budget of every strategy that is given none: half of the
/// memory the process may use, which a control group may hold below the
/// physical memory Core's default halves; in whole MiB and at least one.
pub(super) fn default_memory() -> Option<u64> {
    dive_runtime::budget::usable_bytes().map(|bytes| (bytes >> 21).max(1) << 20)
}

/// Runs `run` on `request` on a thread of its own and watches the budget
/// from this one: `check.py`'s `supervise`.
///
/// The time limit counts from this call, so it covers binding and
/// validation. The memory budget is the growth of the whole process's
/// resident size (resident and swapped pages on Linux) over its size at
/// this call, so other work in the process counts against it. Without a
/// budget (`None`, not `Some(u64::MAX)`) it is [`default_memory`]. The first
/// stop wins: an interrupt (`interrupted`), the deadline (`time limit`) or
/// memory (`memory exhausted`). The budget is looked at before each row is
/// delivered, so no row made after the stop is printed, and a check whose
/// budget is already spent stops before it reads its files. Once an
/// answer is delivered, no later stop or error replaces it.
///
/// # Errors
///
/// The stop, or the check's own error.
pub(super) fn supervise<T: Send + 'static>(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
    report: Option<&mut dyn FnMut(&str)>,
    run: impl FnOnce(&CheckRequest, Output<'_>) -> Result<T, Error> + Send + 'static,
) -> Result<Ended<T>, Error> {
    let mut budget = request.budget.clone();
    let stage = super::files::TraceStage::default();
    budget.trace_stage = stage.clone();
    let result = supervise_job(budget, rows, report, || {
        let mut request = request.clone();
        Ok(move |budget, out: Output<'_>| {
            request.budget = budget;
            run(&request, out)
        })
    });
    if result.is_err() {
        stage.discard();
    }
    result.map_err(over_limit)
}

/// Watches the budget of a job whose inputs are owned by its worker thread.
/// `prepare` takes ownership of the inputs only after the initial stop check.
pub(super) fn supervise_job<T: Send + 'static, F>(
    mut budget: Budget,
    rows: &mut dyn FnMut(&Row),
    mut report: Option<&mut dyn FnMut(&str)>,
    prepare: impl FnOnce() -> Result<F, Error>,
) -> Result<Ended<T>, Error>
where
    F: FnOnce(Budget, Output<'_>) -> Result<T, Error> + Send + 'static,
{
    let started = Instant::now();
    budget.max_memory = budget.max_memory.or_else(default_memory);
    let monitor = Monitor {
        cancel: budget.cancel.clone(),
        deadline: budget
            .time_limit
            .and_then(|limit| started.checked_add(limit)),
        ceiling: ceiling(&budget),
    };
    monitor.check()?;
    // Between two samples, a set being built stays within the limit.
    let no_room = Arc::new(AtomicBool::new(false));
    let _room = monitor.ceiling.map(|ceiling| {
        let no_room = Arc::clone(&no_room);
        dive_value::limit_memory(Arc::new(move |more| {
            let fits = dive_runtime::budget::resident_bytes()
                .is_none_or(|bytes| bytes.saturating_add(more) <= ceiling);
            if !fits {
                no_room.store(true, Ordering::Relaxed);
            }
            fits
        }))
    });
    let run = prepare();
    monitor.check()?;
    let run = run?;
    let stop = Arc::new(AtomicBool::new(false));
    budget.cancel = Some(Arc::clone(&stop));
    let progress = budget.search_progress.clone();
    let mut sampled = started;
    let mut reported = Duration::ZERO;
    let (sender, receiver) = mpsc::channel();
    let worker = std::thread::Builder::new()
        .name("dive-symbolic-check".to_owned())
        .stack_size(RECOMMENDED_STACK)
        .spawn(move || {
            let deliver = |event| {
                let _ = sender.send(Message::Event(event));
            };
            let result = run(budget, Output(&deliver));
            let _ = sender.send(Message::Done(result));
        })
        .map_err(|_| Error::Stopped(StopReason::Budget(NO_THREAD.to_owned())))?;
    loop {
        let message = receiver.recv_timeout(POLL);
        // The budget comes first: nothing the check sends after its stop
        // is delivered, as the supervisor's kill ends the worker's output.
        if let Err(reason) = monitor.check() {
            stop.store(true, Ordering::Relaxed);
            retire(worker);
            return Err(reason);
        }
        if let Some(progress) = &progress
            && sampled.elapsed() >= Duration::from_secs(1)
        {
            progress.request();
            sampled = Instant::now();
        }
        if let Some(report) = report.as_mut() {
            let elapsed = started.elapsed();
            if due(elapsed, reported) {
                reported = elapsed;
                let layer = progress
                    .as_ref()
                    .and_then(dive_symbolic::search::Progress::latest);
                report(&progress_line(
                    elapsed,
                    layer.as_ref(),
                    dive_runtime::budget::resident_bytes(),
                ));
            }
        }
        match message {
            Ok(Message::Event(Event::Row(row))) => rows(&row),
            Ok(Message::Event(Event::Answer(row, status))) => {
                rows(&row);
                release(&receiver, &monitor);
                stop.store(true, Ordering::Relaxed);
                retire(worker);
                return Ok(Ended::Answered(status));
            }
            Ok(Message::Done(result)) => {
                return result.map(Ended::Returned).map_err(|error| {
                    if no_room.load(Ordering::Relaxed) {
                        without_room(error)
                    } else {
                        error
                    }
                });
            }
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => {
                return Err(Error::Bug("the check thread panicked".to_owned()));
            }
        }
    }
}

/// Waits for an answered check to free what it holds, for as long as its
/// budget lasts.
fn release<T>(receiver: &mpsc::Receiver<Message<T>>, monitor: &Monitor) {
    while matches!(
        receiver.recv_timeout(POLL),
        Err(RecvTimeoutError::Timeout) | Ok(Message::Event(_))
    ) && monitor.check().is_ok()
    {}
}

fn due(elapsed: Duration, reported: Duration) -> bool {
    elapsed.saturating_sub(reported) >= Duration::from_secs(30)
}

fn progress_line(
    elapsed: Duration,
    sample: Option<&dive_symbolic::Json>,
    resident: Option<u64>,
) -> String {
    use std::fmt::Write as _;
    let mut line = format!("symbolic  {}s", elapsed.as_secs());
    if let Some(sample) = sample {
        for (key, label) in [
            ("depth", "depth"),
            ("path_depth", "path depth"),
            ("admitted_states", "admitted states"),
            ("nodes", "nodes"),
        ] {
            let label = if key == "admitted_states"
                && sample.get("unit") == Some(&dive_symbolic::Json::from("classes"))
            {
                "admitted classes"
            } else {
                label
            };
            if let Some(number) = sample.get(key).and_then(dive_symbolic::Json::as_int) {
                let _ = write!(line, "  {label} {number}");
            }
        }
    }
    if let Some(bytes) = resident {
        let _ = write!(line, "  resident {bytes} bytes");
    }
    line
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::Duration;

    use dive_symbolic::{Error, Row, StopReason};

    use super::super::request::{Budget, CheckRequest, Outcome, Status, Strategy};
    use super::{Ended, Output, limits, supervise};

    #[test]
    fn progress_uses_the_elapsed_interval_and_only_observed_metrics() {
        use dive_symbolic::Json;
        let zero = Duration::ZERO;
        let tick = Duration::from_secs(30);
        assert!(!super::due(Duration::from_millis(29_999), zero));
        assert!(super::due(tick, zero));
        assert!(!super::due(tick, tick));
        assert!(super::due(tick * 2, tick));
        assert_eq!(super::progress_line(tick, None, None), "symbolic  30s");
        let sample = Json::object([
            ("depth", Json::from(5_usize)),
            ("admitted_states", Json::from(13_usize)),
            ("nodes", Json::from(24_usize)),
        ]);
        assert_eq!(
            super::progress_line(tick, Some(&sample), Some(1024)),
            "symbolic  30s  depth 5  admitted states 13  nodes 24  resident 1024 bytes"
        );
        let classes = Json::object([
            ("depth", Json::from(5_usize)),
            ("admitted_states", Json::from(13_usize)),
            ("unit", Json::from("classes")),
        ]);
        assert_eq!(
            super::progress_line(tick, Some(&classes), None),
            "symbolic  30s  depth 5  admitted classes 13"
        );
        let path = Json::object([
            ("path_depth", Json::from(0_usize)),
            ("nodes", Json::from(4_usize)),
        ]);
        assert_eq!(
            super::progress_line(tick, Some(&path), None),
            "symbolic  30s  path depth 0  nodes 4"
        );
    }

    fn stop(watch: &super::Watch) -> Option<String> {
        let error = watch.limits().check().err()?;
        Row::terminal(&watch.reason(error)).dumps().ok()
    }

    #[test]
    fn a_set_over_the_memory_limit_is_a_stop_and_no_other_refusal_is() {
        let refused = "bound exporter: a set too large for the memory limit: S";
        let stop = super::over_limit(Error::refusal(refused));
        assert_eq!(stop, Error::Stopped(StopReason::Budget(refused.to_owned())));
        for kept in [
            Error::refusal("a set larger than dive's enumeration limit"),
            Error::Bug(refused.to_owned()),
        ] {
            assert_eq!(super::over_limit(kept.clone()), kept);
        }
        // Once a set did not fit, a refusal may be for want of its value.
        let form = Error::refusal("mixed-type equality at line 4");
        let stop = super::without_room(form.clone());
        assert!(matches!(&stop, Error::Stopped(StopReason::Budget(_))));
        assert!(stop.to_string().contains(&form.to_string()), "{stop}");
        for kept in [Error::Bug("x".into()), Error::Stopped(StopReason::Canceled)] {
            assert_eq!(super::without_room(kept.clone()), kept);
        }
    }

    #[test]
    fn no_budget_never_stops() -> Result<(), Error> {
        let watch = limits(&Budget {
            max_memory: Some(u64::MAX),
            ..Budget::default()
        })?;
        assert!(!watch.limits().canceled() && !watch.timed_out());
        assert_eq!(stop(&watch), None);
        assert_eq!(watch.limits().node_budget, None);
        assert!(watch.bitset(u64::MAX).is_ok());
        Ok(())
    }

    #[test]
    fn a_deadline_is_a_time_limit_and_a_flag_is_an_interrupt() -> Result<(), Error> {
        let budget = Budget {
            time_limit: Some(Duration::ZERO),
            ..Budget::default()
        };
        let watch = limits(&budget)?;
        assert_eq!(
            stop(&watch).as_deref(),
            Some(r#"{"verdict": "stopped", "reason": "time limit"}"#)
        );

        let flag = Arc::new(AtomicBool::new(false));
        let budget = Budget {
            time_limit: Some(Duration::from_secs(3600)),
            cancel: Some(Arc::clone(&flag)),
            ..Budget::default()
        };
        let watch = limits(&budget)?;
        assert_eq!(stop(&watch), None);
        flag.store(true, Ordering::Relaxed);
        assert_eq!(
            stop(&watch).as_deref(),
            Some(r#"{"verdict": "stopped", "reason": "interrupted"}"#)
        );
        let kept = watch.reason(Error::Stopped(StopReason::NodeBudget { budget: 1 }));
        assert_eq!(kept.to_string(), "memory exhausted");
        Ok(())
    }

    #[test]
    fn a_memory_budget_is_a_node_budget_and_a_bitset_bound() -> Result<(), Error> {
        let budget = Budget {
            max_memory: Some(48 << 20),
            ..Budget::default()
        };
        let watch = limits(&budget)?;
        assert_eq!(watch.limits().node_budget, Some(1 << 20));
        assert_eq!(watch.limits().memory_estimate, 24 << 20);
        assert!(watch.bitset(24 << 20).is_ok());
        let refused = watch.bitset((24 << 20) + 1).err().map(|e| e.to_string());
        assert_eq!(
            refused.as_deref(),
            Some("compiled state bitset exceeds available memory")
        );
        // Half of the budget holds four copies of each row.
        assert_eq!(watch.sparse_rows(8), (24 << 20) / 32);
        assert_eq!(watch.sparse_rows(64), (24 << 20) / 256);

        let large = Budget {
            max_memory: Some(64 << 30),
            ..Budget::default()
        };
        let watch = limits(&large)?;
        assert_eq!(watch.limits().memory_estimate, 512 << 20);
        assert_eq!(
            watch.limits().node_budget,
            Some((32 << 30) / 24),
            "the node budget is not capped by the estimate"
        );
        Ok(())
    }

    fn request(budget: Budget) -> CheckRequest {
        let mut request = CheckRequest::new("M.tla".into(), "M.cfg".into(), Strategy::Symbolic);
        request.budget = budget;
        request
    }

    #[allow(clippy::unnecessary_wraps, reason = "a strategy's signature")]
    fn rows_then_wait(request: &CheckRequest, out: Output<'_>) -> Result<Outcome, Error> {
        let mut row = Row::default();
        row.insert("verdict", "partial");
        out.row(row);
        while !request
            .budget
            .cancel
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Relaxed))
        {
            std::thread::sleep(Duration::from_millis(1));
        }
        // Simulate cleanup after noticing cancellation. A worker that
        // was simply detached would still hold its request on return.
        std::thread::sleep(Duration::from_millis(10));
        out.row(Row::default());
        Ok(Outcome::Done(Status::Success))
    }

    #[allow(clippy::unnecessary_wraps, reason = "a strategy's signature")]
    fn finished(_: &CheckRequest, out: Output<'_>) -> Result<Outcome, Error> {
        let mut row = Row::default();
        row.insert("verdict", "success");
        Ok(out.answer(row, Status::Success))
    }

    /// Answers, holds on until the supervisor signals a stop, and then does
    /// everything that must not reach the caller.
    fn answered_then_wait(request: &CheckRequest, out: Output<'_>) -> Result<Outcome, Error> {
        finished(request, out)?;
        while !request
            .budget
            .cancel
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Relaxed))
        {
            std::thread::sleep(Duration::from_millis(1));
        }
        out.row(Row::default());
        Err(Error::Bug("the clean-up failed".to_owned()))
    }

    /// The caller raises the flag while it takes the answer, so the stop
    /// always falls between the answer and the end of the worker.
    #[test]
    fn a_stop_after_the_answer_changes_nothing() {
        let flag = Arc::new(AtomicBool::new(false));
        let checked = request(Budget {
            cancel: Some(Arc::clone(&flag)),
            ..Budget::default()
        });
        for run in [finished, answered_then_wait] {
            flag.store(false, Ordering::Relaxed);
            let mut printed = Vec::new();
            let result = supervise(
                &checked,
                &mut |row| {
                    printed.extend(row.dumps());
                    flag.store(true, Ordering::Relaxed);
                },
                None,
                run,
            );
            assert_eq!(result, Ok(Ended::Answered(Status::Success)));
            assert_eq!(printed, [r#"{"verdict": "success"}"#]);
        }
    }

    fn never(_: &CheckRequest, _: Output<'_>) -> Result<Outcome, Error> {
        Err(Error::Bug("the check ran".to_owned()))
    }

    #[test]
    fn the_supervisor_stops_a_check_that_does_not_poll() {
        let mut printed = Vec::new();
        let budget = Budget {
            time_limit: Some(Duration::from_millis(30)),
            ..Budget::default()
        };
        let checked = request(budget);
        let result = supervise(
            &checked,
            &mut |row| printed.extend(row.dumps()),
            None,
            rows_then_wait,
        );
        assert_eq!(
            result,
            Err(Error::Stopped(StopReason::Budget("time limit".to_owned())))
        );
        assert_eq!(Arc::strong_count(&checked.budget.fallback), 1);
        assert_eq!(printed, [r#"{"verdict": "partial"}"#]);

        let flag = Arc::new(AtomicBool::new(false));
        let budget = Budget {
            cancel: Some(Arc::clone(&flag)),
            ..Budget::default()
        };
        let mut printed = Vec::new();
        let checked = request(budget);
        let result = supervise(
            &checked,
            &mut |row| {
                printed.extend(row.dumps());
                flag.store(true, Ordering::Relaxed);
            },
            None,
            rows_then_wait,
        );
        assert_eq!(result, Err(Error::Stopped(StopReason::Canceled)));
        assert_eq!(Arc::strong_count(&checked.budget.fallback), 1);
        assert_eq!(printed, [r#"{"verdict": "partial"}"#]);
    }

    #[test]
    fn a_stalled_worker_cannot_block_a_stop() -> Result<(), Box<dyn std::error::Error>> {
        let (release, wait) = std::sync::mpsc::channel();
        let (done, completion) = std::sync::mpsc::channel();
        let worker = std::thread::spawn(move || {
            let resumed = wait.recv_timeout(Duration::from_secs(5)).is_ok();
            let _ = done.send(resumed);
        });
        super::retire(worker);
        release.send(())?;
        assert!(completion.recv_timeout(Duration::from_secs(5))?);
        Ok(())
    }

    #[test]
    fn a_spent_budget_stops_before_the_check_starts() {
        let budget = Budget {
            time_limit: Some(Duration::ZERO),
            ..Budget::default()
        };
        let result = supervise(&request(budget), &mut |_| {}, None, never);
        assert_eq!(
            result,
            Err(Error::Stopped(StopReason::Budget("time limit".to_owned())))
        );
        let budget = Budget {
            cancel: Some(Arc::new(AtomicBool::new(true))),
            time_limit: Some(Duration::ZERO),
            ..Budget::default()
        };
        let result = supervise(&request(budget), &mut |_| {}, None, never);
        assert_eq!(result, Err(Error::Stopped(StopReason::Canceled)));
    }

    #[test]
    fn a_check_within_its_budget_ends_as_it_ends() {
        let mut printed = Vec::new();
        let budget = Budget {
            time_limit: Some(Duration::from_secs(3600)),
            max_memory: Some(1 << 40),
            cancel: Some(Arc::new(AtomicBool::new(false))),
            ..Budget::default()
        };
        let result = supervise(
            &request(budget),
            &mut |row| printed.extend(row.dumps()),
            None,
            finished,
        );
        assert_eq!(result, Ok(Ended::Answered(Status::Success)));
        assert_eq!(printed, [r#"{"verdict": "success"}"#]);
    }

    #[allow(clippy::unnecessary_wraps, reason = "a strategy's signature")]
    fn memory(request: &CheckRequest, out: Output<'_>) -> Result<Outcome, Error> {
        let mut row = Row::default();
        match request.budget.max_memory {
            Some(bytes) => row.insert("max_memory", bytes),
            None => row.insert("max_memory", "none"),
        };
        Ok(out.answer(row, Status::Success))
    }

    fn budget_seen(strategy: Strategy, max_memory: Option<u64>) -> Vec<String> {
        let mut checked = CheckRequest::new("M.tla".into(), "M.cfg".into(), strategy);
        checked.budget.max_memory = max_memory;
        let mut printed = Vec::new();
        let _ = supervise(
            &checked,
            &mut |row| printed.extend(row.dumps()),
            None,
            memory,
        );
        printed
    }

    #[test]
    fn every_strategy_without_a_budget_gets_the_default() -> Result<(), Error> {
        let Some(half) = super::default_memory() else {
            return Ok(());
        };
        let unlimited = format!(r#"{{"max_memory": {}}}"#, u64::MAX);
        for strategy in [
            Strategy::auto(1),
            Strategy::Symbolic,
            Strategy::occupancy(None),
            Strategy::compiled(1),
            Strategy::FiniteInduction,
        ] {
            assert_eq!(
                budget_seen(strategy.clone(), None),
                [format!(r#"{{"max_memory": {half}}}"#)],
                "{strategy:?}"
            );
            assert_eq!(
                budget_seen(strategy, Some(u64::MAX)),
                std::slice::from_ref(&unlimited)
            );
        }
        // A route that only asks for the engine limits has the default too.
        let watch = limits(&Budget::default())?;
        assert!(watch.limits().node_budget.is_some());
        // `Some(u64::MAX)` is no budget at all.
        let watch = limits(&Budget {
            max_memory: Some(u64::MAX),
            ..Budget::default()
        })?;
        assert_eq!(watch.limits().node_budget, None);
        assert!(watch.bitset(u64::MAX).is_ok());
        Ok(())
    }

    /// The supervisor's monitor names each stop it watches, in order: an
    /// interrupt, then a spent deadline, then a resident size past its
    /// ceiling; with none of them it lets the check run.
    #[test]
    fn the_monitor_reports_each_stop_it_watches() {
        let idle = super::Monitor {
            cancel: Some(Arc::new(AtomicBool::new(false))),
            deadline: None,
            ceiling: None,
        };
        assert!(idle.check().is_ok());
        let interrupted = super::Monitor {
            cancel: Some(Arc::new(AtomicBool::new(true))),
            deadline: Some(std::time::Instant::now()),
            ceiling: Some(0),
        };
        assert!(matches!(
            interrupted.check(),
            Err(Error::Stopped(StopReason::Canceled))
        ));
        let late = super::Monitor {
            cancel: None,
            deadline: Some(std::time::Instant::now()),
            ceiling: None,
        };
        assert!(matches!(
            late.check(),
            Err(Error::Stopped(StopReason::Budget(reason))) if reason == super::TIME_LIMIT
        ));
        if dive_runtime::budget::resident_bytes().is_some() {
            let full = super::Monitor {
                cancel: None,
                deadline: None,
                ceiling: Some(0),
            };
            assert!(matches!(
                full.check(),
                Err(Error::Stopped(StopReason::Budget(reason))) if reason == super::MEMORY_EXHAUSTED
            ));
        }
    }
}
