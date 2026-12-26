//! Budgets and cancellation for one engine session.
//!
//! The engine has no clock and catches no signal. A caller that wants a
//! deadline or an interrupt passes a [`CancelHook`]; a caller that wants a
//! memory bound passes a node budget and a memory estimate. `dive-api` turns
//! `--time-limit` and `--max-memory` into these.

use std::fmt;

pub use dive_bdd::{CancelHook, Config};

use crate::error::{Error, StopReason};

/// Memory a manager plans for when the caller gives no estimate, in bytes.
/// The Python engine gives CUDD the same figure.
pub const DEFAULT_MEMORY_ESTIMATE: usize = 512 << 20;

/// Expression nesting the occupancy engine's source walk follows before it
/// stops with `bound expression nesting limit`.
pub const DEFAULT_DEPTH_LIMIT: usize = 512;

/// Expression nesting the evaluator follows before it refuses: the default
/// of [`Limits::depth_limit`].
///
/// The Python engine has no named bound: it fails with `RecursionError`, at
/// a depth set by the interpreter's recursion limit (1000 frames in the
/// shipped worker, 2000 under the differential probe) and the tag mix.
/// Measured over every tag mix, Python spends at least twice as many frames
/// per TLA+ level as this evaluator spends depth units, so 2048 units reach
/// at least twice as deep as the probe and four times as deep as
/// `check.py`; nesting Python refuses by accident, such as a chain of 600
/// `~`, is evaluated.
///
/// The full limit applies on [`on_engine_stack`]. On any other thread the
/// evaluator also refuses, with [`CALLER_STACK_REFUSAL`], once it has used
/// [`CALLER_STACK_BUDGET`] of the caller's stack, so no caller overflows.
pub const EVAL_DEPTH_LIMIT: usize = 2048;

/// The stack the evaluator uses on a thread other than
/// [`on_engine_stack`]'s before it refuses: half of the 2 MiB a spawned
/// Rust thread gets by default.
pub const CALLER_STACK_BUDGET: usize = 1 << 20;

/// The refusal when the evaluator reaches [`CALLER_STACK_BUDGET`].
pub const CALLER_STACK_REFUSAL: &str = "expression nesting exceeds the calling thread's stack; run the engine on limits::on_engine_stack";

/// The refusal when the evaluator reaches the stack it may use on
/// [`on_engine_stack`]'s thread.
pub const ENGINE_STACK_REFUSAL: &str = "expression nesting exceeds the engine stack";

/// The stack the evaluator may use on [`on_engine_stack`]'s thread: the
/// whole of [`RECOMMENDED_STACK`] but a margin for its callers' frames.
const ENGINE_STACK_BUDGET: usize = RECOMMENDED_STACK - (8 << 20);

thread_local! {
    /// Whether this thread is [`on_engine_stack`]'s.
    static ON_ENGINE_STACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The stack address of the outermost evaluation in progress.
    static STACK_BASE: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// Enters one evaluation level: refuses when the evaluator has used more of
/// this thread's stack than it may. Returns whether this is the outermost
/// level, which must call [`leave_stack`].
pub(crate) fn enter_stack() -> Result<bool, Error> {
    let marker = 0_u8;
    let here = std::ptr::addr_of!(marker).addr();
    let base = STACK_BASE.get();
    let Some(base) = base else {
        STACK_BASE.set(Some(here));
        return Ok(true);
    };
    let (budget, refusal) = if ON_ENGINE_STACK.get() {
        (ENGINE_STACK_BUDGET, ENGINE_STACK_REFUSAL)
    } else {
        (CALLER_STACK_BUDGET, CALLER_STACK_REFUSAL)
    };
    if base.abs_diff(here) > budget {
        return Err(Error::refusal(refusal));
    }
    Ok(false)
}

/// Leaves the outermost evaluation level.
pub(crate) fn leave_stack(outermost: bool) {
    if outermost {
        STACK_BASE.set(None);
    }
}

/// The stack the engine needs for [`EVAL_DEPTH_LIMIT`].
///
/// Measured worst case (a quantifier per level, debug build): about 3.75 KB
/// per nesting level, 7.7 MB at the limit; release builds use about a
/// quarter of that. 64 MiB leaves a margin above eight times.
pub const RECOMMENDED_STACK: usize = 64 << 20;

/// Runs `body`, which binds or checks models, on a thread with
/// [`RECOMMENDED_STACK`] of stack, and returns its result.
///
/// ```
/// use dive_symbolic::limits::on_engine_stack;
///
/// assert_eq!(on_engine_stack(|| 6 * 7)?, 42);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// A stop when no thread can be started, and [`Error::Bug`] when `body`
/// panics.
pub fn on_engine_stack<T: Send>(body: impl FnOnce() -> T + Send) -> Result<T, Error> {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .name("dive-symbolic".to_owned())
            .stack_size(RECOMMENDED_STACK)
            .spawn_scoped(scope, || {
                ON_ENGINE_STACK.set(true);
                body()
            })
            .map_err(|_| Error::from(dive_bdd::BddError::ThreadUnavailable))?;
        worker
            .join()
            .map_err(|_| Error::Bug("the engine thread panicked".to_owned()))
    })
}

/// Budgets and the cancel hook of one session.
///
/// ```
/// use std::sync::Arc;
/// use dive_symbolic::Limits;
///
/// let limits = Limits::default().with_node_budget(1 << 20).with_cancel(Arc::new(|| true));
/// assert_eq!(limits.config().node_budget, Some(1 << 20));
/// assert!(limits.check().is_err());
/// ```
#[derive(Clone)]
#[non_exhaustive]
pub struct Limits {
    /// The largest number of decision nodes a manager may hold.
    pub node_budget: Option<usize>,
    /// Memory a manager may plan to use, in bytes.
    pub memory_estimate: usize,
    /// Polled inside long operations and between stages.
    pub cancel: Option<CancelHook>,
    /// Expression nesting the evaluator follows before it refuses.
    pub depth_limit: usize,
    /// The most initial states `Init` is enumerated for when it also has
    /// an exact predicate form (`encode::build_initial`). Larger products
    /// are built as the predicate. Both forms give the same states and
    /// counts; zero always takes the predicate, which A/B tests use.
    pub initial_predicate_above: usize,
    pub(crate) search_progress: Option<crate::search::Progress>,
    pub(crate) path_progress: Option<crate::path::Progress>,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            node_budget: None,
            memory_estimate: DEFAULT_MEMORY_ESTIMATE,
            cancel: None,
            depth_limit: EVAL_DEPTH_LIMIT,
            initial_predicate_above: crate::encode::INIT_LIMIT,
            search_progress: None,
            path_progress: None,
        }
    }
}

impl Limits {
    /// Share the completed bounds of one path query with its supervisor.
    ///
    /// ```
    /// use dive_symbolic::{Limits, path::Progress};
    /// let progress = Progress::default();
    /// let limits = Limits::default().with_path_progress(progress.clone());
    /// assert_eq!(progress.completed(), Vec::<dive_symbolic::Json>::new());
    /// ```
    #[must_use]
    pub fn with_path_progress(mut self, progress: crate::path::Progress) -> Self {
        self.path_progress = Some(progress);
        self
    }

    /// Share sampled layers of an exhaustive bit-level search.
    ///
    /// ~~~
    /// use dive_symbolic::{Limits, search::Progress};
    /// let progress = Progress::default();
    /// let limits = Limits::default().with_search_progress(progress.clone());
    /// assert!(progress.latest().is_none());
    /// ~~~
    #[must_use]
    pub fn with_search_progress(mut self, progress: crate::search::Progress) -> Self {
        self.search_progress = Some(progress);
        self
    }

    pub(crate) fn discard_bounds(&self) {
        if let Some(progress) = &self.search_progress {
            progress.clear();
        }
        if let Some(progress) = &self.path_progress {
            progress.clear();
        }
    }

    /// Limit each manager to `nodes` decision nodes.
    #[must_use]
    pub fn with_node_budget(mut self, nodes: usize) -> Self {
        self.node_budget = Some(nodes);
        self
    }

    /// Plan each manager for about `bytes` of memory.
    #[must_use]
    pub fn with_memory_estimate(mut self, bytes: usize) -> Self {
        self.memory_estimate = bytes;
        self
    }

    /// Poll `hook` inside long operations and between stages.
    #[must_use]
    pub fn with_cancel(mut self, hook: CancelHook) -> Self {
        self.cancel = Some(hook);
        self
    }

    /// Refuse expressions nested deeper than `depth`.
    #[must_use]
    pub fn with_depth_limit(mut self, depth: usize) -> Self {
        self.depth_limit = depth;
        self
    }

    /// Build `Init` as a predicate once its product of choices exceeds
    /// `states`, where it has that form.
    #[must_use]
    pub fn with_initial_predicate_above(mut self, states: usize) -> Self {
        self.initial_predicate_above = states;
        self
    }

    /// The manager configuration these limits ask for.
    ///
    /// ```
    /// use dive_symbolic::Limits;
    ///
    /// let config = Limits::default().config();
    /// assert_eq!(config.memory_estimate, Some(512 << 20));
    /// assert_eq!(config.node_budget, None);
    /// ```
    #[must_use]
    pub fn config(&self) -> Config {
        let mut config = Config::default().with_memory_estimate(self.memory_estimate);
        if let Some(nodes) = self.node_budget {
            config = config.with_node_budget(nodes);
        }
        if let Some(hook) = &self.cancel {
            config = config.with_cancel(hook.clone());
        }
        config
    }

    /// Whether the cancel hook has fired.
    #[must_use]
    pub fn canceled(&self) -> bool {
        self.cancel.as_ref().is_some_and(|hook| hook())
    }

    /// Stops the run if the cancel hook has fired.
    ///
    /// # Errors
    ///
    /// [`Error::Stopped`] with [`StopReason::Canceled`].
    pub fn check(&self) -> Result<(), Error> {
        if self.canceled() {
            Err(Error::Stopped(StopReason::Canceled))
        } else {
            Ok(())
        }
    }
}

impl fmt::Debug for Limits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Limits")
            .field("node_budget", &self.node_budget)
            .field("memory_estimate", &self.memory_estimate)
            .field("cancel", &self.cancel.is_some())
            .field("search_progress", &self.search_progress.is_some())
            .field("path_progress", &self.path_progress.is_some())
            .field("depth_limit", &self.depth_limit)
            .field("initial_predicate_above", &self.initial_predicate_above)
            .finish()
    }
}
