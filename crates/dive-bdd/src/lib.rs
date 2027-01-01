//! Binary decision diagrams for dive's symbolic checker.
//!
//! The crate offers one interface, [`BddManager`], over a fixed variable
//! order, and its implementation, [`NativeManager`], written for dive: a node
//! arena with a unique table, complement edges, a computed cache and
//! mark-and-sweep collection at operation boundaries. Its operations run on
//! an explicit stack, so the number of variable levels never threatens the
//! thread stack.
//!
//! It stores the same canonical diagram as CUDD: one terminal (true), and a
//! complement bit that may sit on a low edge or a root but never on a high
//! edge. A function therefore has the same nodes, the same
//! [`dag_size`](BddManager::dag_size) and the same
//! [`finite-state-predicate-v1`](PredicateNodes) export as in the Python
//! checker.
//!
//! Every operation that can create nodes returns a [`BddError`] instead of
//! growing past the configured [node budget](Config::with_node_budget) or
//! running on after the [cancellation hook](Config::with_cancel) fired.
//!
//! ```
//! use dive_bdd::{BddManager, Config, NativeManager, Var};
//!
//! # fn main() -> Result<(), dive_bdd::BddError> {
//! // Current and next bits interleaved, as the symbolic checker orders them.
//! let mut m = NativeManager::from_order(["x", "x_next", "y", "y_next"], Config::default())?;
//! let (x, xn, y, yn) = (Var::new(0), Var::new(1), Var::new(2), Var::new(3));
//!
//! // Relation: x' = ~x and y' = y.
//! let (fx, fxn, fy, fyn) = (m.var(x)?, m.var(xn)?, m.var(y)?, m.var(yn)?);
//! let flip = m.xor(&fx, &fxn)?;
//! let keep = m.equiv(&fy, &fyn)?;
//! let relation = m.and(&flip, &keep)?;
//!
//! // Image of the state x = 0, y = 1.
//! let state = m.cube(&[(x, false), (y, true)])?;
//! let next = m.and_exists(&state, &relation, &[x, y])?;
//! let image = m.rename(&next, &[(xn, x), (yn, y)])?;
//! assert_eq!(image, m.cube(&[(x, true), (y, true)])?);
//! assert_eq!(m.sat_count(&image, &[x, y])?, 1u32.into());
//! # Ok(())
//! # }
//! ```

#![forbid(unsafe_code)]

/// The SHA-256 of this crate's covered sources, computed by its build script
/// (ADR 0175). The symbolic implementation identity combines it with the
/// other covered crates' digests, so a stored receipt, seal or obligation
/// cache from a build with other sources authorizes nothing.
pub const SOURCE_DIGEST: &str = env!("DIVE_SOURCE_DIGEST");

mod dag;
mod native;
mod predicate;

use std::fmt;
use std::hash::Hash;
use std::sync::Arc;

use num_bigint::BigUint;

pub use native::{NativeBdd, NativeManager};
pub use predicate::{PREDICATE_FORMAT, PredicateNode, PredicateNodes};

/// A decision variable, identified by its position in the manager's order.
///
/// The order is fixed when the manager is created, so a variable's index is
/// also its level: variable 0 is tested first.
///
/// ```
/// use dive_bdd::Var;
///
/// assert_eq!(Var::new(3).index(), 3);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var(u32);

impl Var {
    /// The variable at position `index` of the order.
    ///
    /// ```
    /// assert!(dive_bdd::Var::new(0) < dive_bdd::Var::new(1));
    /// ```
    #[must_use]
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// The position of the variable in the order.
    ///
    /// ```
    /// assert_eq!(dive_bdd::Var::new(7).index(), 7);
    /// ```
    #[must_use]
    pub const fn index(self) -> u32 {
        self.0
    }
}

/// A hook polled inside long operations. Returning `true` cancels the
/// operation with [`BddError::Canceled`].
///
/// ```
/// use std::sync::Arc;
/// use std::sync::atomic::{AtomicBool, Ordering};
///
/// let flag = Arc::new(AtomicBool::new(false));
/// let seen = Arc::clone(&flag);
/// let hook: dive_bdd::CancelHook = Arc::new(move || seen.load(Ordering::Relaxed));
/// assert!(!hook());
/// ```
pub type CancelHook = Arc<dyn Fn() -> bool + Send + Sync>;

/// Limits and hooks for a manager.
///
/// ```
/// use dive_bdd::{BddManager, Config, NativeManager};
///
/// let config = Config::default().with_node_budget(1_000_000);
/// let manager = NativeManager::from_order(["a", "b"], config);
/// assert!(manager.is_ok());
/// ```
#[derive(Clone, Default)]
#[non_exhaustive]
pub struct Config {
    /// The largest number of decision nodes the manager may hold.
    pub node_budget: Option<usize>,
    /// Polled inside long operations.
    pub cancel: Option<CancelHook>,
    /// Base-2 logarithm of the largest computed cache, in entries.
    pub cache_log2: Option<u8>,
    /// Nodes in use below which garbage is never collected.
    pub gc_threshold: Option<usize>,
    /// Memory the manager may plan to use, in bytes.
    pub memory_estimate: Option<usize>,
    /// Interpreter steps of an image for each thread it runs on.
    pub image_thread_steps: Option<u64>,
}

impl Config {
    /// Limit the manager to `nodes` decision nodes. An operation that needs
    /// more, after garbage has been collected, fails with
    /// [`BddError::NodeBudgetExceeded`].
    ///
    /// ```
    /// let config = dive_bdd::Config::default().with_node_budget(4096);
    /// assert_eq!(config.node_budget, Some(4096));
    /// ```
    #[must_use]
    pub fn with_node_budget(mut self, nodes: usize) -> Self {
        self.node_budget = Some(nodes);
        self
    }

    /// Poll `hook` inside long operations.
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let config = dive_bdd::Config::default().with_cancel(Arc::new(|| false));
    /// assert!(config.cancel.is_some());
    /// ```
    #[must_use]
    pub fn with_cancel(mut self, hook: CancelHook) -> Self {
        self.cancel = Some(hook);
        self
    }

    /// Cap the computed cache at `2^log2` entries.
    ///
    /// ```
    /// let config = dive_bdd::Config::default().with_cache_log2(18);
    /// assert_eq!(config.cache_log2, Some(18));
    /// ```
    #[must_use]
    pub fn with_cache_log2(mut self, log2: u8) -> Self {
        self.cache_log2 = Some(log2);
        self
    }
}

impl Config {
    /// Do not collect garbage while fewer than `nodes` decision nodes are in
    /// use. Above that, a collection runs whenever the node count has doubled
    /// since the last one. A higher threshold trades memory for time. Under a
    /// [node budget](Self::with_node_budget), a manager that has collected
    /// eight times doubles the threshold at each further collection, to at
    /// most five eighths of the budget, and the largest computed cache with
    /// it, to at most three eighths of the bytes of the budget's nodes unless
    /// [`with_cache_log2`](Self::with_cache_log2) set its size.
    ///
    /// ```
    /// let config = dive_bdd::Config::default().with_gc_threshold(1 << 20);
    /// assert_eq!(config.gc_threshold, Some(1 << 20));
    /// ```
    #[must_use]
    pub fn with_gc_threshold(mut self, nodes: usize) -> Self {
        self.gc_threshold = Some(nodes);
        self
    }
}

impl Config {
    /// Plan for about `bytes` of memory, as CUDD's `max_memory` does: five
    /// eighths for decision nodes before garbage is first collected and
    /// three eighths for the computed cache at its largest. Collecting garbage also discards the computed
    /// results that mention it, so a manager with room to keep its garbage
    /// repeats less work. [`with_gc_threshold`](Self::with_gc_threshold) and
    /// [`with_cache_log2`](Self::with_cache_log2) take precedence.
    ///
    /// ```
    /// let config = dive_bdd::Config::default().with_memory_estimate(512 << 20);
    /// assert_eq!(config.memory_estimate, Some(512 << 20));
    /// ```
    #[must_use]
    pub fn with_memory_estimate(mut self, bytes: usize) -> Self {
        self.memory_estimate = Some(bytes);
        self
    }

    /// Run an image on one thread for every `steps` interpreter steps that
    /// the last image of the same actions took, up to the number of threads
    /// [`BddManager::image`] is asked for. A small image is faster on the
    /// calling thread alone, and the default keeps it there; with 0, every
    /// image runs on all the threads it is asked for. The image computed is
    /// the same either way.
    ///
    /// ```
    /// let config = dive_bdd::Config::default().with_image_thread_steps(0);
    /// assert_eq!(config.image_thread_steps, Some(0));
    /// ```
    #[must_use]
    pub fn with_image_thread_steps(mut self, steps: u64) -> Self {
        self.image_thread_steps = Some(steps);
        self
    }

    /// Nodes in use below which garbage is not collected, for a back end
    /// that spends `node_bytes` on a node and its unique-table slot.
    pub(crate) fn planned_gc_threshold(&self, node_bytes: usize, default: usize) -> usize {
        self.gc_threshold
            .or_else(|| self.memory_estimate.map(|bytes| bytes / 8 * 5 / node_bytes))
            .unwrap_or(default)
            .max(16)
    }

    /// Entries of the largest computed cache, for a back end that spends
    /// `entry_bytes` on an entry and holds `2^default_log2` without a plan.
    pub(crate) fn planned_cache_entries(&self, entry_bytes: usize, default_log2: u8) -> usize {
        self.cache_log2
            .map(|log2| 1 << log2.min(30))
            .or_else(|| {
                self.memory_estimate
                    .map(|bytes| bytes / 8 * 3 / entry_bytes)
            })
            .unwrap_or(1 << default_log2)
    }
}

impl fmt::Debug for Config {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Config")
            .field("node_budget", &self.node_budget)
            .field("cancel", &self.cancel.is_some())
            .field("cache_log2", &self.cache_log2)
            .field("gc_threshold", &self.gc_threshold)
            .field("memory_estimate", &self.memory_estimate)
            .field("image_thread_steps", &self.image_thread_steps)
            .finish()
    }
}

/// Why an operation did not produce a result.
///
/// ```
/// use dive_bdd::{BddError, BddManager, Config, NativeManager, Var};
///
/// let mut m = NativeManager::from_order(["a"], Config::default()).unwrap();
/// assert_eq!(m.var(Var::new(5)), Err(BddError::UnknownVariable(Var::new(5))));
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum BddError {
    /// The operation needed more decision nodes than the budget allows.
    NodeBudgetExceeded {
        /// The configured budget, in decision nodes.
        budget: usize,
    },
    /// The cancellation hook returned `true`.
    Canceled,
    /// The variable is not in the manager's order.
    UnknownVariable(Var),
    /// A name occurs twice in an order, or a variable twice in a mapping.
    DuplicateVariable(String),
    /// The function depends on a variable outside the given variable list.
    VariableOutsideDomain(Var),
    /// The handle belongs to another manager.
    ForeignHandle,
    /// The order has more variables than a manager can hold.
    TooManyVariables,
    /// A transferred node list is malformed.
    InvalidPredicate(&'static str),
    /// The system did not start a thread for an image.
    ThreadUnavailable,
    /// A bug in this crate.
    Internal(&'static str),
}

impl fmt::Display for BddError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NodeBudgetExceeded { budget } => {
                write!(f, "BDD node budget of {budget} nodes exceeded")
            }
            Self::Canceled => f.write_str("BDD operation canceled"),
            Self::UnknownVariable(var) => write!(f, "unknown BDD variable {}", var.index()),
            Self::DuplicateVariable(name) => write!(f, "duplicate BDD variable {name}"),
            Self::VariableOutsideDomain(var) => write!(
                f,
                "function depends on variable {} outside the given variables",
                var.index()
            ),
            Self::ForeignHandle => f.write_str("BDD handle belongs to another manager"),
            Self::TooManyVariables => f.write_str("too many BDD variables"),
            Self::InvalidPredicate(reason) => write!(f, "invalid predicate: {reason}"),
            Self::ThreadUnavailable => f.write_str("the system did not start an image thread"),
            Self::Internal(reason) => write!(f, "internal BDD error: {reason}"),
        }
    }
}

impl std::error::Error for BddError {}

/// One step of a diagram: a constant, or a decision on the top variable.
///
/// `low` and `high` are the functions obtained by fixing `var` to false and to
/// true. Complement edges are already applied, so they are ordinary handles.
///
/// ```
/// use dive_bdd::{BddManager, BddNode, Config, NativeManager, Var};
///
/// # fn main() -> Result<(), dive_bdd::BddError> {
/// let mut m = NativeManager::from_order(["a"], Config::default())?;
/// let a = m.var(Var::new(0))?;
/// let BddNode::Inner { var, low, high } = m.node(&a)? else { unreachable!() };
/// assert_eq!(var, Var::new(0));
/// assert!(m.is_false(&low) && m.is_true(&high));
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BddNode<B> {
    /// The constant function with this value.
    Terminal(bool),
    /// A decision on `var`.
    Inner {
        /// The top variable of the function.
        var: Var,
        /// The function when `var` is false.
        low: B,
        /// The function when `var` is true.
        high: B,
    },
}

/// Node counts of a manager.
///
/// ```
/// use dive_bdd::{BddManager, Config, NativeManager, Var};
///
/// # fn main() -> Result<(), dive_bdd::BddError> {
/// let mut m = NativeManager::from_order(["a"], Config::default())?;
/// let _a = m.var(Var::new(0))?;
/// assert_eq!(m.stats().nodes, 1);
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Decision nodes held now, including garbage not yet collected.
    pub nodes: usize,
    /// The largest value `nodes` has had.
    pub peak_nodes: usize,
    /// Completed garbage collections.
    pub gc_runs: u64,
}

/// A satisfying assignment: one value for each requested variable, in order.
pub type Assignment = Vec<(Var, bool)>;

/// One conjunct of an action's partitioned transition relation.
///
/// Applying it to a state set is
/// `rename(and_exists(states, relation, quantify), rename)`.
///
/// ```
/// use dive_bdd::{BddManager, Config, ImagePart, NativeManager, Var};
///
/// # fn main() -> Result<(), dive_bdd::BddError> {
/// let mut m = NativeManager::from_order(["x", "x_next"], Config::default())?;
/// let (x, xn) = (Var::new(0), Var::new(1));
/// let part = ImagePart { relation: m.var(xn)?, quantify: vec![x], rename: vec![(xn, x)] };
/// assert_eq!(part.quantify.len(), part.rename.len());
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Debug)]
pub struct ImagePart<B> {
    /// The relation over current and next bits.
    pub relation: B,
    /// The current bits the relation rewrites.
    pub quantify: Vec<Var>,
    /// `(next, current)` pairs applied after quantification.
    pub rename: Vec<(Var, Var)>,
}

/// One action of a transition system: a guard over current bits and the
/// parts of its relation, applied in order.
///
/// ```
/// use dive_bdd::{BddManager, Config, ImageAction, NativeManager};
///
/// let m = NativeManager::from_order(["x"], Config::default()).unwrap();
/// let stutter = ImageAction { guard: m.constant(true), parts: Vec::new() };
/// assert!(stutter.parts.is_empty());
/// ```
#[derive(Clone, Debug)]
pub struct ImageAction<B> {
    /// States in which the action is enabled.
    pub guard: B,
    /// The conjuncts of the relation, in application order.
    pub parts: Vec<ImagePart<B>>,
}

/// A BDD manager over a fixed variable order.
///
/// Handles ([`BddManager::Bdd`]) keep their function alive; dropping the last
/// handle lets a later operation reclaim its nodes. Two handles of one manager
/// are equal exactly when they denote the same Boolean function, so comparing
/// with [`constant`](Self::constant) or using [`is_false`](Self::is_false)
/// takes constant time.
///
/// ```
/// use dive_bdd::{BddManager, Config, NativeManager, Var};
///
/// fn majority<M: BddManager>() -> Result<usize, dive_bdd::BddError> {
///     let mut m = M::from_order(["a", "b", "c"], Config::default())?;
///     let (a, b, c) = (m.var(Var::new(0))?, m.var(Var::new(1))?, m.var(Var::new(2))?);
///     let ab = m.and(&a, &b)?;
///     let a_or_b = m.or(&a, &b)?;
///     let rest = m.and(&c, &a_or_b)?;
///     let f = m.or(&ab, &rest)?;
///     Ok(m.dag_size(&f)?)
/// }
///
/// assert_eq!(majority::<NativeManager>(), Ok(5));
/// ```
pub trait BddManager: Sized {
    /// A handle to a Boolean function of this manager.
    type Bdd: Clone + Eq + Hash + fmt::Debug;

    /// Create a manager whose variables are `names`, first name on top.
    ///
    /// # Errors
    ///
    /// [`BddError::DuplicateVariable`] if a name repeats and
    /// [`BddError::TooManyVariables`] beyond the supported number of levels.
    fn from_order<I, S>(names: I, config: Config) -> Result<Self, BddError>
    where
        I: IntoIterator<Item = S>,
        S: Into<String>;

    /// The number of variables.
    fn var_count(&self) -> usize;

    /// The name given to `var` in [`from_order`](Self::from_order).
    fn var_name(&self, var: Var) -> Option<&str>;

    /// The variable called `name`.
    fn var_by_name(&self, name: &str) -> Option<Var>;

    /// The level of `var`. The order is fixed, so this is its index.
    fn level_of_var(&self, var: Var) -> Option<u32> {
        (usize::try_from(var.index()).ok()? < self.var_count()).then_some(var.index())
    }

    /// The constant function `value`.
    fn constant(&self, value: bool) -> Self::Bdd;

    /// Whether `f` is the constant true, in constant time.
    fn is_true(&self, f: &Self::Bdd) -> bool;

    /// Whether `f` is the constant false, in constant time.
    fn is_false(&self, f: &Self::Bdd) -> bool;

    /// The function that is true exactly when `var` is.
    ///
    /// # Errors
    ///
    /// [`BddError::UnknownVariable`], or a budget or cancellation error.
    fn var(&mut self, var: Var) -> Result<Self::Bdd, BddError>;

    /// Negation.
    ///
    /// # Errors
    ///
    /// [`BddError::ForeignHandle`].
    fn not(&mut self, f: &Self::Bdd) -> Result<Self::Bdd, BddError>;

    /// Conjunction.
    ///
    /// # Errors
    ///
    /// A budget, cancellation or foreign-handle error.
    fn and(&mut self, f: &Self::Bdd, g: &Self::Bdd) -> Result<Self::Bdd, BddError>;

    /// Disjunction.
    ///
    /// # Errors
    ///
    /// A budget, cancellation or foreign-handle error.
    fn or(&mut self, f: &Self::Bdd, g: &Self::Bdd) -> Result<Self::Bdd, BddError>;

    /// Exclusive or.
    ///
    /// # Errors
    ///
    /// A budget, cancellation or foreign-handle error.
    fn xor(&mut self, f: &Self::Bdd, g: &Self::Bdd) -> Result<Self::Bdd, BddError>;

    /// Equivalence: true where `f` and `g` agree.
    ///
    /// # Errors
    ///
    /// A budget, cancellation or foreign-handle error.
    fn equiv(&mut self, f: &Self::Bdd, g: &Self::Bdd) -> Result<Self::Bdd, BddError>;

    /// If-then-else: `(f and g) or (not f and h)`.
    ///
    /// # Errors
    ///
    /// A budget, cancellation or foreign-handle error.
    fn ite(&mut self, f: &Self::Bdd, g: &Self::Bdd, h: &Self::Bdd) -> Result<Self::Bdd, BddError>;

    /// Existential quantification of `vars` in `f`.
    ///
    /// # Errors
    ///
    /// A budget, cancellation, unknown-variable or foreign-handle error.
    fn exist(&mut self, f: &Self::Bdd, vars: &[Var]) -> Result<Self::Bdd, BddError>;

    /// The relational product `exists vars. f and g`, computed without
    /// building the conjunction.
    ///
    /// # Errors
    ///
    /// A budget, cancellation, unknown-variable or foreign-handle error.
    fn and_exists(
        &mut self,
        f: &Self::Bdd,
        g: &Self::Bdd,
        vars: &[Var],
    ) -> Result<Self::Bdd, BddError>;

    /// Replace variables by variables, simultaneously: each `(from, to)` pair
    /// substitutes `to` for `from`.
    ///
    /// # Errors
    ///
    /// [`BddError::DuplicateVariable`] if a `from` variable repeats, or a
    /// budget, cancellation, unknown-variable or foreign-handle error.
    fn rename(&mut self, f: &Self::Bdd, pairs: &[(Var, Var)]) -> Result<Self::Bdd, BddError>;

    /// Replace variables by functions, simultaneously.
    ///
    /// # Errors
    ///
    /// [`BddError::DuplicateVariable`] if a substituted variable repeats, or
    /// a budget, cancellation, unknown-variable or foreign-handle error.
    fn compose(
        &mut self,
        f: &Self::Bdd,
        substitution: &[(Var, Self::Bdd)],
    ) -> Result<Self::Bdd, BddError>;

    /// The conjunction of the given literals. Contradictory literals give
    /// false; no literals give true.
    ///
    /// # Errors
    ///
    /// A budget, cancellation or unknown-variable error.
    fn cube(&mut self, literals: &[(Var, bool)]) -> Result<Self::Bdd, BddError>;

    /// The top decision of `f`.
    ///
    /// # Errors
    ///
    /// [`BddError::ForeignHandle`].
    fn node(&self, f: &Self::Bdd) -> Result<BddNode<Self::Bdd>, BddError>;

    /// Whether the edge to `f` carries the complement bit, that is, whether
    /// `f` is false when every variable is true. The predicate transfer
    /// format writes such an edge as a negative reference.
    ///
    /// # Errors
    ///
    /// [`BddError::ForeignHandle`].
    fn is_complemented(&self, f: &Self::Bdd) -> Result<bool, BddError>;

    /// The variables `f` depends on, in order.
    ///
    /// # Errors
    ///
    /// [`BddError::ForeignHandle`].
    fn support(&self, f: &Self::Bdd) -> Result<Vec<Var>, BddError>;

    /// The number of nodes of `f`, counting the terminal, as CUDD's
    /// `Cudd_DagSize` does. A constant has size 1.
    ///
    /// # Errors
    ///
    /// [`BddError::ForeignHandle`].
    fn dag_size(&self, f: &Self::Bdd) -> Result<usize, BddError>;

    /// [`BddManager::dag_size`] when it is at most `limit`, else `None`. A
    /// back end can stop reading `f` there.
    ///
    /// # Errors
    ///
    /// [`BddError::ForeignHandle`].
    fn dag_size_within(&self, f: &Self::Bdd, limit: usize) -> Result<Option<usize>, BddError> {
        Ok(Some(self.dag_size(f)?).filter(|&size| size <= limit))
    }

    /// The exact number of assignments to `vars` that satisfy `f`.
    ///
    /// # Errors
    ///
    /// [`BddError::VariableOutsideDomain`] if `f` depends on a variable that
    /// is not in `vars`.
    fn sat_count(&self, f: &Self::Bdd, vars: &[Var]) -> Result<BigUint, BddError>;

    /// Write the shared diagram of `roots` as `finite-state-predicate-v1`
    /// nodes. Position `i` of `bits` is the variable written as bit `i`.
    ///
    /// # Errors
    ///
    /// [`BddError::VariableOutsideDomain`] if a root depends on a variable
    /// that is not in `bits`.
    fn export_nodes(&self, bits: &[Var], roots: &[&Self::Bdd]) -> Result<PredicateNodes, BddError>;

    /// The union over `actions` of the successors of `states`:
    ///
    /// ```text
    /// result = false
    /// for action in actions:
    ///     image = states and action.guard
    ///     for part in action.parts:
    ///         image = rename(and_exists(image, part.relation, part.quantify), part.rename)
    ///     result = result or image
    /// ```
    ///
    /// The actions are independent, so a back end may compute their images
    /// on up to `threads` threads; the result is the same function for every
    /// thread count. The provided implementation is the loop above on the
    /// calling thread.
    ///
    /// An image whose threads run out of node budget is computed again on
    /// the calling thread. Within a few nodes of the smallest budget a
    /// one-thread manager fits, a threaded manager can still run out, and
    /// whether it does can vary from run to run: its computed cache differs
    /// from the one-thread manager's. That is a budget error, never a
    /// different function. Several threads may also fit a budget that one
    /// thread does not.
    ///
    /// Threads pay only for an image that is large enough; see
    /// [`Config::with_image_thread_steps`].
    ///
    /// # Errors
    ///
    /// A budget, cancellation, unknown-variable or foreign-handle error.
    ///
    /// ```
    /// use dive_bdd::{BddManager, Config, ImageAction, ImagePart, NativeManager, Var};
    ///
    /// # fn main() -> Result<(), dive_bdd::BddError> {
    /// let mut m = NativeManager::from_order(["x", "x_next"], Config::default())?;
    /// let (x, xn) = (Var::new(0), Var::new(1));
    /// let (fx, fxn) = (m.var(x)?, m.var(xn)?);
    /// let flip = ImageAction {
    ///     guard: m.constant(true),
    ///     parts: vec![ImagePart { relation: m.xor(&fx, &fxn)?, quantify: vec![x], rename: vec![(xn, x)] }],
    /// };
    /// let off = m.not(&fx)?;
    /// assert_eq!(m.image(&off, &[flip], 1)?, fx);
    /// # Ok(())
    /// # }
    /// ```
    fn image(
        &mut self,
        states: &Self::Bdd,
        actions: &[ImageAction<Self::Bdd>],
        threads: usize,
    ) -> Result<Self::Bdd, BddError> {
        let _ = threads;
        image_on_this_thread(self, states, actions)
    }

    /// Rewrite `actions` into fewer, larger steps with the same images.
    ///
    /// Consecutive parts of an action are conjoined, and their variables
    /// quantified and renamed together, when no later part of the group
    /// reads or writes a variable an earlier one writes: applying such parts
    /// one after another equals applying their conjunction once. The guard
    /// is conjoined into the first part. A conjunction of more than
    /// `node_limit` nodes is not formed, so a relation that is partitioned
    /// because its conjunction is large stays partitioned.
    ///
    /// # Errors
    ///
    /// A budget, cancellation or foreign-handle error.
    ///
    /// ```
    /// use dive_bdd::{BddManager, Config, ImageAction, ImagePart, NativeManager, Var};
    ///
    /// # fn main() -> Result<(), dive_bdd::BddError> {
    /// let mut m = NativeManager::from_order(["x", "x_next", "y", "y_next"], Config::default())?;
    /// let v = |index| Var::new(index);
    /// let (x, xn, y, yn) = (m.var(v(0))?, m.var(v(1))?, m.var(v(2))?, m.var(v(3))?);
    /// let swap = ImageAction {
    ///     guard: m.constant(true),
    ///     parts: vec![
    ///         ImagePart { relation: m.xor(&x, &xn)?, quantify: vec![v(0)], rename: vec![(v(1), v(0))] },
    ///         ImagePart { relation: m.xor(&y, &yn)?, quantify: vec![v(2)], rename: vec![(v(3), v(2))] },
    ///     ],
    /// };
    /// let clustered = m.cluster(std::slice::from_ref(&swap), 1 << 10)?;
    /// assert_eq!(clustered[0].parts.len(), 1);
    /// let both = m.and(&x, &y)?;
    /// assert_eq!(m.image(&both, &clustered, 1)?, m.image(&both, &[swap], 1)?);
    /// # Ok(())
    /// # }
    /// ```
    fn cluster(
        &mut self,
        actions: &[ImageAction<Self::Bdd>],
        node_limit: usize,
    ) -> Result<Vec<ImageAction<Self::Bdd>>, BddError> {
        let mut clustered = Vec::with_capacity(actions.len());
        for action in actions {
            let mut parts: Vec<ImagePart<Self::Bdd>> = Vec::with_capacity(action.parts.len());
            for part in &action.parts {
                let merged = match parts.last() {
                    Some(group) if independent(self, group, part)? => {
                        let relation = self.and(&group.relation, &part.relation)?;
                        (self.dag_size(&relation)? <= node_limit).then_some(relation)
                    }
                    _ => None,
                };
                match (merged, parts.last_mut()) {
                    (Some(relation), Some(group)) => {
                        group.relation = relation;
                        group.quantify.extend_from_slice(&part.quantify);
                        group.rename.extend_from_slice(&part.rename);
                    }
                    _ => parts.push(part.clone()),
                }
            }
            let mut guard = action.guard.clone();
            if let Some(first) = parts.first_mut() {
                let relation = self.and(&guard, &first.relation)?;
                if self.dag_size(&relation)? <= node_limit {
                    first.relation = relation;
                    guard = self.constant(true);
                }
            }
            clustered.push(ImageAction { guard, parts });
        }
        Ok(clustered)
    }

    /// Decision nodes held, the peak, and the collection count.
    fn stats(&self) -> Stats;

    /// Reclaim the nodes of functions without handles now.
    fn collect_garbage(&mut self);

    /// Build the functions of a `finite-state-predicate-v1` node list.
    /// Bit `i` of the list is variable `bits[i]`. Returns one handle per
    /// entry of `predicate.roots`.
    ///
    /// The list need not be reduced or ordered; a list written by
    /// [`export_nodes`](Self::export_nodes) or by CUDD in the same order is
    /// rebuilt node for node.
    ///
    /// # Errors
    ///
    /// [`BddError::InvalidPredicate`] for an out-of-range bit or reference, or
    /// a budget, cancellation or unknown-variable error.
    fn import_nodes(
        &mut self,
        bits: &[Var],
        predicate: &PredicateNodes,
    ) -> Result<Vec<Self::Bdd>, BddError> {
        predicate::import(self, bits, predicate)
    }

    /// One satisfying assignment of `f` over `care`, or `None` if `f` is
    /// false. Among the candidates it is the first in the order of
    /// [`pick_iter`](Self::pick_iter).
    ///
    /// # Errors
    ///
    /// [`BddError::VariableOutsideDomain`] if `f` depends on a variable that
    /// is not in `care`.
    fn pick(&self, f: &Self::Bdd, care: &[Var]) -> Result<Option<Assignment>, BddError> {
        Ok(self.pick_iter(f, care)?.next())
    }

    /// Every satisfying assignment of `f` over `care`, in lexicographic order
    /// with false before true and the top variable most significant.
    ///
    /// # Errors
    ///
    /// [`BddError::VariableOutsideDomain`] if `f` depends on a variable that
    /// is not in `care`.
    fn pick_iter(&self, f: &Self::Bdd, care: &[Var]) -> Result<PickIter<'_, Self>, BddError> {
        PickIter::new(self, f, care)
    }
}

/// [`BddManager::image`] with the trait's own operations, one action after
/// another.
pub(crate) fn image_on_this_thread<M: BddManager>(
    manager: &mut M,
    states: &M::Bdd,
    actions: &[ImageAction<M::Bdd>],
) -> Result<M::Bdd, BddError> {
    let mut union = Union::default();
    for action in actions {
        let mut image = manager.and(states, &action.guard)?;
        for part in &action.parts {
            let product = manager.and_exists(&image, &part.relation, &part.quantify)?;
            image = manager.rename(&product, &part.rename)?;
        }
        union.push(manager, image)?;
    }
    union.finish(manager)
}

/// Whether applying `group` and then `part` equals applying their
/// conjunction: `part` neither reads nor writes what `group` writes.
fn independent<M: BddManager>(
    manager: &M,
    group: &ImagePart<M::Bdd>,
    part: &ImagePart<M::Bdd>,
) -> Result<bool, BddError> {
    let written = |var: &Var| {
        group.quantify.contains(var)
            || group
                .rename
                .iter()
                .any(|(from, to)| from == var || to == var)
    };
    Ok(!(manager.support(&part.relation)?.iter().any(written)
        || part.quantify.iter().any(written)
        || part
            .rename
            .iter()
            .any(|(from, to)| written(from) || written(to))))
}

/// A disjunction of many functions, joined as a balanced tree: a function is
/// joined with one that already covers as many, as a binary counter carries.
/// Joining each new function to the running result instead would walk the
/// growing result once per function.
pub(crate) struct Union<B> {
    /// Partial unions with the number of functions each covers.
    pending: Vec<(B, u32)>,
}

impl<B> Default for Union<B> {
    fn default() -> Self {
        Self {
            pending: Vec::new(),
        }
    }
}

impl<B: Clone> Union<B> {
    pub(crate) fn push<M: BddManager<Bdd = B>>(
        &mut self,
        manager: &mut M,
        mut function: B,
    ) -> Result<(), BddError> {
        let mut rank = 0;
        while let Some((other, _)) = self.pending.pop_if(|(_, other)| *other == rank) {
            function = manager.or(&other, &function)?;
            rank += 1;
        }
        self.pending.push((function, rank));
        Ok(())
    }

    pub(crate) fn finish<M: BddManager<Bdd = B>>(mut self, manager: &mut M) -> Result<B, BddError> {
        let Some((mut result, _)) = self.pending.pop() else {
            return Ok(manager.constant(false));
        };
        while let Some((other, _)) = self.pending.pop() {
            result = manager.or(&other, &result)?;
        }
        Ok(result)
    }
}

/// Iterator over the satisfying assignments of a function, returned by
/// [`BddManager::pick_iter`].
///
/// ```
/// use dive_bdd::{BddManager, Config, NativeManager, Var};
///
/// # fn main() -> Result<(), dive_bdd::BddError> {
/// let mut m = NativeManager::from_order(["a", "b"], Config::default())?;
/// let (a, b) = (Var::new(0), Var::new(1));
/// let (fa, fb) = (m.var(a)?, m.var(b)?);
/// let f = m.or(&fa, &fb)?;
/// let all: Vec<_> = m.pick_iter(&f, &[a, b])?.collect();
/// assert_eq!(all.len(), 3);
/// assert_eq!(all[0], vec![(a, false), (b, true)]);
/// # Ok(())
/// # }
/// ```
pub struct PickIter<'a, M: BddManager> {
    manager: &'a M,
    care: Vec<Var>,
    /// The function entering each decided depth and the value chosen there.
    path: Vec<(M::Bdd, bool)>,
    root: Option<M::Bdd>,
    done: bool,
}

impl<'a, M: BddManager> PickIter<'a, M> {
    fn new(manager: &'a M, f: &M::Bdd, care: &[Var]) -> Result<Self, BddError> {
        let mut care = care.to_vec();
        care.sort_unstable();
        care.dedup();
        for var in manager.support(f)? {
            if care.binary_search(&var).is_err() {
                return Err(BddError::VariableOutsideDomain(var));
            }
        }
        Ok(Self {
            manager,
            care,
            path: Vec::new(),
            root: Some(f.clone()),
            done: manager.is_false(f),
        })
    }

    /// The cofactors of `f` for `var`, which is at or above `f`'s top variable.
    fn cofactors(&self, f: &M::Bdd, var: Var) -> (M::Bdd, M::Bdd) {
        match self.manager.node(f) {
            Ok(BddNode::Inner {
                var: top,
                low,
                high,
            }) if top == var => (low, high),
            _ => (f.clone(), f.clone()),
        }
    }

    /// Extend the path from `f` to full depth, preferring false.
    fn descend(&mut self, mut f: M::Bdd) {
        while let Some(&var) = self.care.get(self.path.len()) {
            let (low, high) = self.cofactors(&f, var);
            let value = self.manager.is_false(&low);
            self.path.push((f, value));
            f = if value { high } else { low };
        }
    }
}

impl<M: BddManager> Iterator for PickIter<'_, M> {
    type Item = Assignment;

    fn next(&mut self) -> Option<Assignment> {
        if self.done {
            return None;
        }
        if let Some(root) = self.root.take() {
            self.descend(root);
        } else {
            // Flip the deepest false choice whose true branch is satisfiable.
            loop {
                let Some((f, value)) = self.path.pop() else {
                    self.done = true;
                    return None;
                };
                if value {
                    continue;
                }
                let var = self.care[self.path.len()];
                let (_, high) = self.cofactors(&f, var);
                if !self.manager.is_false(&high) {
                    self.path.push((f, true));
                    self.descend(high);
                    break;
                }
            }
        }
        Some(
            self.care
                .iter()
                .zip(&self.path)
                .map(|(&var, &(_, value))| (var, value))
                .collect(),
        )
    }
}
