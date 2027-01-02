//! Budgets and cancellation for one engine session.
//!
//! The engine has no clock and catches no signal. A caller that wants a
//! deadline or an interrupt passes a [`CancelHook`]; a caller that wants a
//! memory bound passes a node budget and a memory estimate. `dive-api` turns
//! `--time-limit` and `--max-memory` into these.

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

pub use dive_bdd::{CancelHook, Config};

use crate::bdd::Bdd;
use crate::error::{Error, StopReason};
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;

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

/// The alternatives any one record, tuple or sequence value may have. A value
/// with more draws on the check's [`Limits::large_values`].
pub const ALTERNATIVES: usize = 16_384;

/// The default of [`Limits::large_values`].
pub const LARGE_VALUES: u64 = 1 << 25;

/// The units one binding of a binder with too many of them costs: its scope,
/// its guard and the reading of its body.
const BINDING_UNITS: u64 = 32;

/// The bytes one node of [`Limits::node_budget`] stands for.
const NODE_BYTES: usize = 24;

/// The units one witness of `Init` costs past
/// [`INIT_LIMIT`](crate::encode::INIT_LIMIT): its walk and its encoding.
const WITNESS_UNITS: u64 = 32;

/// The units one alternative of a layout field with too many of them costs
/// each time the layout grows, since the check starts again over it. A check
/// can pay for 1024 of them, over all its growths.
const FIELD_UNITS: u64 = 1 << 15;

/// About the bytes one component of an alternative costs, at any level, with
/// its share of the alternative's key and table entry. One value may hold
/// [`Limits::memory_estimate`] of them.
const COMPONENT_BYTES: usize = 64;

/// The work the inference of a layout may take before the declared one is used
/// instead, when that one has a field of more than
/// [`FIELD_LIMIT`](crate::property::infer::FIELD_LIMIT) alternatives: a unit for
/// each diagram operation, for each node it adds, and for each state and each
/// action tried on it in a packed search that left its layout.
pub const INFERENCE_WORK: u64 = 1 << 21;

/// The units each further layout takes, so that a field which gains one value
/// at a time, as a counter does, ends the attempt after 32 of them.
const LAYOUT_WORK: u64 = INFERENCE_WORK >> 5;

/// How an attempt that used all its work stops. Its caller goes on with the
/// declared layout, so no report carries it.
const WORK_SPENT: &str = "the work of inferring a layout";

/// The work of one attempt, shared by the managers it makes. It reads no clock, so an attempt repeats from run to run.
#[derive(Clone)]
pub(crate) struct Work {
    used: Arc<AtomicU64>,
    searching: Arc<AtomicBool>,
    budget: u64,
}

impl Work {
    /// Counts `units`. A search in progress is counted and not stopped: it may
    /// be the one that answers.
    ///
    /// # Errors
    ///
    /// A stop once the budget is used.
    pub(crate) fn charge(&self, units: u64) -> Result<(), Error> {
        let used = self.used.fetch_add(units, Ordering::Relaxed);
        if used.saturating_add(units) > self.budget && !self.searching.load(Ordering::Relaxed) {
            return Err(Error::Stopped(StopReason::Budget(WORK_SPENT.to_owned())));
        }
        Ok(())
    }
}

/// How the refusal of a value past [`Limits::large_values`] ends.
pub const LARGE_VALUES_SPENT: &str = " and the budget for larger values";

/// How the refusal of a value too large for [`Limits::memory_estimate`] ends.
pub const VALUE_MEMORY: &str = " exceeds the memory one value may take";

/// What one value being built has so far.
#[derive(Default)]
pub(crate) struct Held {
    alternatives: usize,
    components: usize,
    /// Whether every alternative draws on [`Limits::large_values`], because
    /// what the value is built from is large.
    large: bool,
}

impl Held {
    /// The count of a value built from large ones.
    pub(crate) fn large() -> Self {
        Self {
            large: true,
            ..Self::default()
        }
    }
}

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
    /// The most diagram nodes the proof of a `SYMMETRY` permutation reads in a
    /// search for a state that tells two lists of conjuncts apart, before it
    /// builds their conjunctions. Both give the same answer; with zero the
    /// conjunctions decide, which tests use.
    pub meeting_nodes: usize,
    /// What values with more than [`ALTERNATIVES`] alternatives may cost, all
    /// together, in one check: a unit for each combination tried and for each
    /// component of an alternative kept. Binders with more than
    /// [`BINDING_LIMIT`](crate::eval::core::BINDING_LIMIT) bindings and inferred
    /// layout fields with more than
    /// [`FIELD_LIMIT`](crate::property::infer::FIELD_LIMIT) alternatives draw on
    /// it too, and so do the witnesses of `Init` past
    /// [`INIT_LIMIT`](crate::encode::INIT_LIMIT). With zero there are none.
    pub large_values: u64,
    /// The units used, shared by clones.
    large_used: Arc<AtomicU64>,
    /// What the managers of one attempt may do.
    pub(crate) work: Option<Work>,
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
            meeting_nodes: 1 << 24,
            large_values: LARGE_VALUES,
            large_used: Arc::default(),
            work: None,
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

    /// Read at most `nodes` diagram nodes in a search for a state that tells
    /// two lists of conjuncts apart.
    #[must_use]
    pub fn with_meeting_nodes(mut self, nodes: usize) -> Self {
        self.meeting_nodes = nodes;
        self
    }

    /// Let values with more than [`ALTERNATIVES`] alternatives cost `units`
    /// in one check.
    #[must_use]
    pub fn with_large_values(mut self, units: u64) -> Self {
        self.large_values = units;
        self
    }

    /// The units large values have used so far. The count reads no clock and
    /// repeats from run to run.
    #[must_use]
    pub fn large_values_used(&self) -> u64 {
        self.large_used.load(Ordering::Relaxed)
    }

    /// These limits for an attempt over an inferred layout that the declared
    /// one can replace. What it uses of the larger values is its own. The
    /// declared layout's manager is kept beside it, so it plans for half of the
    /// memory.
    pub(crate) fn inference(&self) -> Self {
        let mut inference = self.clone();
        inference.node_budget = self.node_budget.map(|nodes| nodes / 2);
        inference.memory_estimate = self.memory_estimate / 2;
        inference.large_used = Arc::default();
        inference.work = Some(Work {
            used: Arc::default(),
            searching: Arc::default(),
            budget: INFERENCE_WORK,
        });
        inference
    }

    /// Starts or ends a search, which the attempt's work does not stop.
    pub fn searching(&self, searching: bool) {
        if let Some(work) = &self.work {
            work.searching.store(searching, Ordering::Relaxed);
        }
    }

    /// Counts one more layout of the attempt.
    ///
    /// # Errors
    ///
    /// A stop once the attempt's work is used.
    pub(crate) fn layout_grows(&self) -> Result<(), Error> {
        self.work
            .as_ref()
            .map_or(Ok(()), |work| work.charge(LAYOUT_WORK))
    }

    /// Counts a packed search that expanded `states` states of a layout the
    /// attempt leaves, each with `actions` actions. The search is over, so the
    /// next layout is the one that stops.
    pub(crate) fn left_after(&self, states: u64, actions: usize) {
        if let Some(work) = &self.work {
            let each = u64::try_from(actions).unwrap_or(u64::MAX).saturating_add(1);
            let units = states.saturating_mul(each).min(work.budget);
            work.used.fetch_add(units, Ordering::Relaxed);
        }
    }

    /// Starts a new check's count.
    pub(crate) fn reset_large_values(&self) {
        self.large_used.store(0, Ordering::Relaxed);
    }

    /// Counts `units` of a large value.
    ///
    /// # Errors
    ///
    /// A refusal that starts with `too_many` once the check has used its
    /// budget; a stop once the check is canceled.
    pub(crate) fn large_value(&self, units: usize, too_many: &str) -> Result<(), Error> {
        self.spend(u64::try_from(units).unwrap_or(u64::MAX), too_many)
    }

    /// Counts the `total` bindings of one binder, which cost nothing up to
    /// [`BINDING_LIMIT`](crate::eval::core::BINDING_LIMIT).
    ///
    /// # Errors
    ///
    /// Those of [`Limits::large_value`].
    pub(crate) fn bindings(&self, total: u128) -> Result<(), Error> {
        if total <= crate::eval::core::BINDING_LIMIT {
            return Ok(());
        }
        let total = u64::try_from(total).unwrap_or(u64::MAX);
        self.spend(
            total.saturating_mul(BINDING_UNITS),
            "quantifier exceeds 100000 bindings",
        )
    }

    /// Counts the witness of `Init` that `index` others came before, which
    /// costs nothing up to [`INIT_LIMIT`](crate::encode::INIT_LIMIT).
    ///
    /// # Errors
    ///
    /// Those of [`Limits::large_value`].
    pub(crate) fn initial_witness(&self, index: usize) -> Result<(), Error> {
        if index < crate::encode::INIT_LIMIT {
            return Ok(());
        }
        self.spend(WITNESS_UNITS, crate::encode::TOO_MANY_INITIAL)
    }

    /// The most initial states a search that lists them in rows of `bytes`
    /// each may hold. With a node budget they may take a quarter of its
    /// memory: the search copies them to its first layer and to its set of
    /// states.
    pub(crate) fn initial_rows(&self, bytes: usize) -> usize {
        let Some(nodes) = self.node_budget else {
            return usize::MAX;
        };
        let memory = nodes.saturating_mul(NODE_BYTES);
        memory / 4 / bytes.max(1)
    }

    /// Counts the growth of an inferred layout field to `alternatives`, which
    /// costs nothing up to
    /// [`FIELD_LIMIT`](crate::property::infer::FIELD_LIMIT).
    ///
    /// # Errors
    ///
    /// Those of [`Limits::large_value`].
    pub(crate) fn field(&self, alternatives: usize) -> Result<(), Error> {
        if alternatives <= crate::property::infer::FIELD_LIMIT {
            return Ok(());
        }
        let alternatives = u64::try_from(alternatives).unwrap_or(u64::MAX);
        self.spend(
            alternatives.saturating_mul(FIELD_UNITS),
            "inferred layout exceeds 256 alternatives at one field",
        )
    }

    /// Takes `units` from the budget.
    fn spend(&self, units: u64, too_many: &str) -> Result<(), Error> {
        let used = self.large_used.fetch_add(units, Ordering::Relaxed);
        if used.saturating_add(units) > self.large_values {
            return Err(too_large(too_many));
        }
        self.check()
    }

    /// Counts the combinations of the `left` alternatives of one operand with
    /// the `right` ones of another, which cost nothing while each has at most
    /// [`ALTERNATIVES`]. Call it before they are tried.
    ///
    /// # Errors
    ///
    /// Those of [`Limits::large_value`].
    pub(crate) fn combinations(
        &self,
        left: usize,
        right: usize,
        too_many: &str,
    ) -> Result<(), Error> {
        if left.max(right) <= ALTERNATIVES {
            return Ok(());
        }
        self.large_value(left.saturating_mul(right), too_many)
    }

    /// Counts one reading of every alternative of `atom`, which costs nothing
    /// up to [`ALTERNATIVES`], and for values of any number of integers or
    /// other plain scalars. A quantifier, a fold or a choice may read one value
    /// once for each of its own members.
    ///
    /// # Errors
    ///
    /// Those of [`Limits::large_value`].
    pub(crate) fn reading(&self, atom: &OrderedMap<Key, Bdd>) -> Result<(), Error> {
        if atom.len() <= ALTERNATIVES {
            return Ok(());
        }
        match atom.keys().find(|key| !key.is_padding()) {
            Some(Key::Tuple(_)) => {
                self.reread(atom.len(), "tuple domain exceeds 16384 alternatives")
            }
            Some(Key::Record(_)) => {
                self.reread(atom.len(), "record domain exceeds 16384 alternatives")
            }
            _ => Ok(()),
        }
    }

    /// Counts `units` of reading a large value again. Without a budget for
    /// building one, the only large values are those a declared layout stores,
    /// which are read freely.
    ///
    /// # Errors
    ///
    /// Those of [`Limits::large_value`].
    pub(crate) fn reread(&self, units: usize, too_many: &str) -> Result<(), Error> {
        if self.large_values == 0 {
            return Ok(());
        }
        self.large_value(units, too_many)
    }

    /// Counts one more alternative of `components` components
    /// ([`Key::components`](crate::pyrepr::Key::components)) in the value
    /// that has `held` so far. Call it before the alternative is built.
    ///
    /// # Errors
    ///
    /// A refusal, whatever the number of alternatives, of a value too large
    /// for [`Limits::memory_estimate`]; those of [`Limits::large_value`] for
    /// an alternative past [`ALTERNATIVES`].
    pub(crate) fn keep(
        &self,
        held: &mut Held,
        components: usize,
        too_many: &str,
    ) -> Result<(), Error> {
        held.alternatives = held.alternatives.saturating_add(1);
        held.components = held.components.saturating_add(components);
        if held.components.saturating_mul(COMPONENT_BYTES) > self.memory_estimate {
            let value = too_many
                .split_once(" exceeds ")
                .map_or(too_many, |(value, _)| value);
            return Err(Error::refusal(format!("{value}{VALUE_MEMORY}")));
        }
        if held.large || held.alternatives > ALTERNATIVES {
            self.large_value(components, too_many)?;
        }
        Ok(())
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

/// The refusal of a value past the budget for large ones.
fn too_large(too_many: &str) -> Error {
    Error::refusal(format!("{too_many}{LARGE_VALUES_SPENT}"))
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
            .field("meeting_nodes", &self.meeting_nodes)
            .field("large_values", &self.large_values)
            .field("large_used", &self.large_used)
            .field("work", &self.work.is_some())
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::{INFERENCE_WORK, Limits};

    #[test]
    fn an_attempt_stops_once_its_work_is_used_but_not_in_a_search() {
        let limits = Limits::default();
        assert!(limits.work.is_none());
        let attempt = limits.inference();
        let Some(work) = &attempt.work else {
            unreachable!("an attempt has a budget of work");
        };
        assert!(work.charge(INFERENCE_WORK).is_ok());
        attempt.searching(true);
        assert!(work.charge(1).is_ok());
        attempt.searching(false);
        assert!(work.charge(1).is_err());
        // The next attempt has its own budget.
        let next = limits.inference();
        assert!(next.work.is_some_and(|work| work.charge(1).is_ok()));
    }
}
