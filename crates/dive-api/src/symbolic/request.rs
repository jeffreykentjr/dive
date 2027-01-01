//! The request and outcome types of a symbolic check.
//!
//! These types are the contract between the command line, Sail and the
//! engine. They are fixed by ADR 0168; the slices that port the engine fill
//! the functions behind them and do not change them.

use std::path::PathBuf;
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use dive_symbolic::Profile;

/// One module and the configuration to check it with.
///
/// ```
/// use dive_api::symbolic::Revision;
///
/// let revision = Revision::new("Spec.tla", "Spec.cfg");
/// assert_eq!(revision.config.to_str(), Some("Spec.cfg"));
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Revision {
    /// The TLA+ module.
    pub module: PathBuf,
    /// The model configuration.
    pub config: PathBuf,
    /// The predicates that stand in for the configuration's (`--init`,
    /// `--next`). Every route reads the configuration through them.
    pub predicates: dive_config::Predicates,
    /// Module directories searched before the standard modules
    /// (`--library-path`).
    pub library_paths: Vec<PathBuf>,
    /// Module directories searched after the standard modules
    /// (`--module-path`).
    pub module_paths: Vec<PathBuf>,
    /// Do not check for deadlock, whatever the configuration says (TLC's
    /// `-deadlock`).
    pub no_deadlock: bool,
}

impl Revision {
    /// The revision of `module` under `config`.
    pub fn new(module: impl Into<PathBuf>, config: impl Into<PathBuf>) -> Self {
        Self {
            module: module.into(),
            config: config.into(),
            predicates: dive_config::Predicates::default(),
            library_paths: Vec::new(),
            module_paths: Vec::new(),
            no_deadlock: false,
        }
    }

    /// The configuration as the check reads it: the file, with
    /// [`predicates`](Self::predicates) in place of its own.
    pub(super) fn config_text(&self) -> std::io::Result<String> {
        self.with_predicates(std::fs::read_to_string(&self.config)?)
    }

    /// [`config_text`](Self::config_text) of a file that need not be UTF-8:
    /// what digests of the configuration cover.
    pub(super) fn config_bytes(&self) -> std::io::Result<Vec<u8>> {
        let bytes = std::fs::read(&self.config)?;
        if self.predicates.is_empty() {
            return Ok(bytes);
        }
        self.with_predicates(String::from_utf8_lossy(&bytes).into_owned())
            .map(String::into_bytes)
    }

    fn with_predicates(&self, text: String) -> std::io::Result<String> {
        // Both profiles place the statements alike; the default one accepts
        // every text the other does.
        match self.predicates.apply(&text, dive_config::Options::dive()) {
            Ok(std::borrow::Cow::Borrowed(_)) => Ok(text),
            Ok(std::borrow::Cow::Owned(replaced)) => Ok(replaced),
            Err(error) => Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, error)),
        }
    }
}

/// The receipt files of a symbolic-path check. Both may be given: the check
/// verifies one receipt and writes another.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct PathReceipt {
    /// Where to write the receipt of this check (`--write-path-receipt`).
    pub write: Option<PathBuf>,
    /// A receipt of an earlier check to verify (`--verify-path-receipt`).
    pub verify: Option<PathBuf>,
}

impl PathReceipt {
    /// These receipt files.
    #[must_use]
    pub fn new(write: Option<PathBuf>, verify: Option<PathBuf>) -> Self {
        Self { write, verify }
    }
}

/// The finite strategy of a check (`--strategy`).
///
/// The variants with fields are non-exhaustive; build them with the
/// constructors.
///
/// ```
/// use dive_api::symbolic::Strategy;
///
/// assert_eq!(Strategy::auto(1), Strategy::default());
/// assert!(matches!(Strategy::compiled(4), Strategy::Compiled { workers: 4, .. }));
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Strategy {
    /// Choose a finite representation, or tell the caller to run Core.
    #[non_exhaustive]
    Auto {
        /// Workers of a compiled search, 1 to 8.
        workers: u8,
    },
    /// The symbolic engine.
    Symbolic,
    /// Exact search on population vectors.
    #[non_exhaustive]
    Occupancy {
        /// The most population vectors to reach (`--max-orbits`).
        max_orbits: Option<u64>,
    },
    /// Exact packed search.
    #[non_exhaustive]
    Compiled {
        /// Workers, 1 to 8.
        workers: u8,
    },
    /// Certification of a finite predicate.
    FiniteInduction,
    /// Bounded paths and k-induction over one relation.
    #[non_exhaustive]
    SymbolicPath {
        /// The path bounds to answer (`--path-bound`, at least one).
        bounds: Vec<u32>,
        /// The length of the k-induction step (`--k-induction`).
        k_induction: Option<u32>,
        /// The receipt files.
        receipt: PathReceipt,
    },
    /// Bounded paths, or induction, by an SMT solver.
    #[non_exhaustive]
    Smt {
        /// The most steps (`--path-bound`); absent for
        /// [`Mode::ProveInductive`].
        bound: Option<u32>,
        /// A Z3-compatible binary (`--solver`); absent for `sail`.
        solver: Option<PathBuf>,
    },
}

impl Strategy {
    /// `auto`, with this many workers for a compiled search.
    #[must_use]
    pub fn auto(workers: u8) -> Self {
        Self::Auto { workers }
    }

    /// `occupancy`, reaching at most `max_orbits` population vectors.
    #[must_use]
    pub fn occupancy(max_orbits: Option<u64>) -> Self {
        Self::Occupancy { max_orbits }
    }

    /// `compiled` with this many workers.
    #[must_use]
    pub fn compiled(workers: u8) -> Self {
        Self::Compiled { workers }
    }

    /// `symbolic-path` over these bounds.
    #[must_use]
    pub fn symbolic_path(bounds: Vec<u32>, k_induction: Option<u32>, receipt: PathReceipt) -> Self {
        Self::SymbolicPath {
            bounds,
            k_induction,
            receipt,
        }
    }

    /// `smt` over paths of at most `bound` steps, solved by `solver`.
    #[must_use]
    pub fn smt(bound: Option<u32>, solver: Option<PathBuf>) -> Self {
        Self::Smt { bound, solver }
    }

    /// The name `--strategy` takes for this strategy.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::Auto { .. } => "auto",
            Self::Symbolic => "symbolic",
            Self::Occupancy { .. } => "occupancy",
            Self::Compiled { .. } => "compiled",
            Self::FiniteInduction => "finite-induction",
            Self::SymbolicPath { .. } => "symbolic-path",
            Self::Smt { .. } => "smt",
        }
    }
}

impl Default for Strategy {
    fn default() -> Self {
        Self::auto(1)
    }
}

/// What a check is asked to establish.
pub use dive_symbolic::Mode;

/// The resource budget of one check.
///
/// ```
/// use dive_api::symbolic::Budget;
///
/// let mut budget = Budget::default();
/// budget.max_memory = Some(1 << 30);
/// assert!(budget.time_limit.is_none() && budget.cancel.is_none());
/// ```
#[derive(Clone, Debug, Default)]
#[non_exhaustive]
pub struct Budget {
    /// Wall time for the whole check, binding and validation included.
    pub time_limit: Option<Duration>,
    /// Memory in bytes. The decision diagrams get half of it as a node
    /// budget, and the check stops with `memory exhausted` once the process
    /// has grown by more than all of it since the check began.
    ///
    /// The growth is the whole process's resident size, plus swapped pages
    /// on Linux. Only Linux and macOS report it. On other platforms the
    /// engine still enforces its internal allocation limits. The budget is meant
    /// for one check per process, as the command line runs it. A caller that
    /// does other work in the same process, or runs several checks at once,
    /// should pass `Some(u64::MAX)` or allow for that work in the figure.
    ///
    /// `None` is the default, half of physical memory or of the cgroup
    /// limit where that is lower; `Some(u64::MAX)` is no budget
    /// (`--max-memory none`).
    pub max_memory: Option<u64>,
    /// The process's resident size the growth counts from: its size when the
    /// check began if `None`. The command line evaluates constants before it.
    #[doc(hidden)]
    pub memory_base: Option<u64>,
    /// Set to stop the check with [`Status::Stopped`]. The supervisor
    /// gives the worker up to 50 ms to exit after signaling the stop.
    /// A blocked worker can outlive the call. No further rows are delivered.
    pub cancel: Option<Arc<AtomicBool>>,
    /// Threads an image may use; zero lets the engine choose.
    pub image_threads: usize,
    /// A test seam: the engine's
    /// [`initial_predicate_above`](dive_symbolic::Limits::initial_predicate_above),
    /// which changes cost, never a result.
    #[doc(hidden)]
    pub initial_predicate_above: Option<usize>,
    /// A test seam: the engine's
    /// [`meeting_nodes`](dive_symbolic::Limits::meeting_nodes), which changes
    /// cost, never a result.
    #[doc(hidden)]
    pub meeting_nodes: Option<usize>,
    /// The validated finding to report if the budget stops the check while
    /// a search that could only replace it is still running.
    pub(super) fallback: Fallback,
    /// Latest layer of the active revision's forward search.
    pub(super) search_progress: Option<dive_symbolic::search::Progress>,
    /// Shared only by the supervisor and its single path worker.
    pub(super) path_progress: Option<dive_symbolic::path::Progress>,
    /// Replaced for every call to the supervisor, even on a cloned request.
    pub(super) trace_stage: super::files::TraceStage,
}

/// Where a strategy holds a [`Held`] finding for the supervisor.
pub(super) type Fallback = Arc<Mutex<Option<Held>>>;

/// A violation already found and validated: its whole row, and the trace
/// file still to be written.
#[derive(Debug)]
pub(super) struct Held {
    pub(super) row: dive_symbolic::Row,
    pub(super) trace_file: Option<(PathBuf, Vec<u8>)>,
}

/// Where the local proof key comes from. Seals and receipts are made and
/// trusted only with a key. `Debug` never prints the key.
///
/// ```
/// use dive_api::symbolic::ProofKey;
///
/// assert_eq!(format!("{:?}", ProofKey::Bytes([7; 32])), "Bytes(..)");
/// ```
#[derive(Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum ProofKey {
    /// The file `DIVE_SYMBOLIC_PROOF_KEY` names, when it is set and the file
    /// qualifies.
    #[default]
    FromEnv,
    /// No key.
    None,
    /// This key.
    Bytes([u8; 32]),
}

impl std::fmt::Debug for ProofKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::FromEnv => "FromEnv",
            Self::None => "None",
            Self::Bytes(_) => "Bytes(..)",
        })
    }
}

/// Ablation switches of the symbolic engine. They change cost, never a
/// result.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Ablation {
    /// Allocate each variable whole, in declaration order.
    pub order_by_path: bool,
    /// Compute each action image in one operation.
    pub single_partition: bool,
}

/// One symbolic check: `dive check --strategy ...` as a value.
///
/// ```
/// use dive_api::symbolic::{CheckRequest, Mode, Strategy};
///
/// let mut request = CheckRequest::new("Spec.tla".into(), "Spec.cfg".into(), Strategy::Symbolic);
/// request.mode = Mode::ProveInductive;
/// assert!(request.validate().is_ok());
///
/// request.write_predicate = Some("closed.json".into());
/// let refused = request.validate().err().map(|error| error.to_string());
/// assert_eq!(
///     refused.as_deref(),
///     Some("direct induction and portable predicate checking require separate runs")
/// );
/// ```
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct CheckRequest {
    /// The revisions: the first is the check, the rest are `--recheck`.
    pub revisions: Vec<Revision>,
    /// The strategy.
    pub strategy: Strategy,
    /// Optional branch and invariant filters for bounded SMT checks.
    pub guidance: super::Guidance,
    /// What to establish.
    pub mode: Mode,
    /// Whether the caller runs in the TLC profile (`--compat=tlc`). Finite
    /// induction refuses it.
    pub compat_tlc: bool,
    /// The configured invariant that declares the finite layout
    /// (`--type-invariant`).
    pub type_invariant: Option<String>,
    /// Optional inductive candidate and safety property for a named
    /// induction check. Requires a finite layout and `Mode::ProveInductive`.
    pub induction_names: Option<(String, String)>,
    /// The operator that bounds the constants the configuration leaves
    /// unassigned (`--const-init`): one check covers every assignment it and
    /// the `ASSUME`s admit. `symbolic` and `auto` only.
    pub const_init: Option<String>,
    /// Learn the members of wide set fields (`--refine-domains`).
    pub refine_domains: bool,
    /// Where to write the closed set of a successful search
    /// (`--write-predicate`).
    pub write_predicate: Option<PathBuf>,
    /// A predicate to check for induction (`--verify-predicate`).
    pub verify_predicate: Option<PathBuf>,
    /// Where to write the first counterexample (`--trace`).
    pub trace: Option<PathBuf>,
    /// Where to write each counterexample's files (`--run-dir`): an absent or
    /// empty directory.
    pub run_dir: Option<PathBuf>,
    /// Save a validated behavior or counterexample from a symbolic path
    /// search (`--example-trace`). Mutually exclusive with `trace`.
    pub example_trace: Option<PathBuf>,
    /// Sample one symbolic path with this seed, validating the sampled word.
    /// Requires exactly one bound and excludes induction and receipts.
    pub simulation_seed: Option<i64>,
    /// Maximum number of distinct failing paths to return, shortest first.
    pub max_error: Option<u32>,
    /// Variable or nullary state operator observed at each step of a failing path.
    pub view: Option<String>,
    /// The resource budget.
    pub budget: Budget,
    /// The local proof key.
    pub proof_key: ProofKey,
    /// Ablation switches.
    pub ablation: Ablation,
}

impl CheckRequest {
    /// Sample a symbolic path. With no seed, draw one now so the request
    /// itself can be replayed. Returns the chosen seed.
    ///
    /// ```no_run
    /// # fn choose(request: &mut dive_api::symbolic::CheckRequest) {
    /// let seed = request.simulate_path(Some(-1));
    /// assert_eq!(request.simulation_seed, Some(seed));
    /// # }
    /// ```
    pub fn simulate_path(&mut self, seed: Option<i64>) -> i64 {
        let seed = seed.unwrap_or_else(dive_stdlib::random::fresh_seed);
        self.simulation_seed = Some(seed);
        seed
    }

    /// A fresh exhaustive check of `module` under `config`.
    #[must_use]
    pub fn new(module: PathBuf, config: PathBuf, strategy: Strategy) -> Self {
        Self {
            revisions: vec![Revision::new(module, config)],
            strategy,
            guidance: super::Guidance::default(),
            mode: Mode::Search,
            compat_tlc: false,
            type_invariant: None,
            induction_names: None,
            const_init: None,
            refine_domains: false,
            write_predicate: None,
            verify_predicate: None,
            trace: None,
            run_dir: None,
            example_trace: None,
            simulation_seed: None,
            max_error: None,
            view: None,
            budget: Budget::default(),
            proof_key: ProofKey::default(),
            ablation: Ablation::default(),
        }
    }

    /// Checks the combination of options, with the worker's messages in the
    /// worker's order ([`usage`](super::usage())). [`check`](super::check())
    /// calls it first.
    ///
    /// # Errors
    ///
    /// The first rule the request breaks.
    pub fn validate(&self) -> Result<(), UsageError> {
        super::usage::request(self)
    }

    /// The profile the request binds and replays in: TLC's under
    /// [`compat_tlc`](Self::compat_tlc), the default one otherwise.
    ///
    /// ```
    /// use dive_api::symbolic::{CheckRequest, Profile, Strategy};
    ///
    /// let mut request = CheckRequest::new("M.tla".into(), "M.cfg".into(), Strategy::Symbolic);
    /// assert_eq!(request.profile(), Profile::Default);
    /// request.compat_tlc = true;
    /// assert_eq!(request.profile(), Profile::Tlc);
    /// ```
    #[must_use]
    pub fn profile(&self) -> Profile {
        if self.compat_tlc {
            Profile::Tlc
        } else {
            Profile::Default
        }
    }
}

/// The options of an in-memory check ([`check_input`](super::check_input)).
#[derive(Clone, Debug, Default)]
#[non_exhaustive]
pub struct CheckOptions {
    /// What to establish.
    pub mode: Mode,
    /// The configured invariant that declares the finite layout.
    pub type_invariant: Option<String>,
    /// Learn the members of wide set fields.
    pub refine_domains: bool,
    /// The resource budget.
    pub budget: Budget,
    /// Ablation switches.
    pub ablation: Ablation,
}

/// A source-obligation question: is `candidate` inductive over the layout
/// `layout`, and does it imply `property`?
///
/// ```
/// use dive_api::symbolic::{ObligationRequest, Revision};
///
/// let request = ObligationRequest::new(Revision::new("Spec.tla", "Spec.cfg"));
/// assert!(request.candidate.is_none() && request.obligation_cache.is_none());
/// ```
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct ObligationRequest {
    /// The module and configuration.
    pub revision: Revision,
    /// The source operator that declares the layout.
    pub layout: Option<String>,
    /// The candidate inductive invariant.
    pub candidate: Option<String>,
    /// The property to prove.
    pub property: Option<String>,
    /// The directory of the local obligation cache.
    pub obligation_cache: Option<PathBuf>,
    /// The local proof key.
    pub proof_key: ProofKey,
    /// The profile the model is bound in.
    pub profile: Profile,
    /// The resource budget.
    pub budget: Budget,
}

impl ObligationRequest {
    /// The obligations of `revision`, with nothing named yet.
    #[must_use]
    pub fn new(revision: Revision) -> Self {
        Self {
            revision,
            layout: None,
            candidate: None,
            property: None,
            obligation_cache: None,
            proof_key: ProofKey::default(),
            profile: Profile::Default,
            budget: Budget::default(),
        }
    }
}

/// A request that combines options the checker does not accept together.
/// The command line reports it as a usage error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UsageError {
    message: String,
}

impl UsageError {
    pub(super) fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }

    /// The message.
    #[must_use]
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl std::fmt::Display for UsageError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for UsageError {}

/// Why no finite representation could be selected: a refusal
/// ([`Status::Unsupported`]), a stop of the budget or the cancel flag
/// ([`Status::Stopped`]), or an internal error ([`Status::Error`]).
///
/// ```
/// use dive_api::symbolic::{SelectError, Status};
///
/// let stopped = SelectError { status: Status::Stopped, reason: "time limit".into() };
/// assert_eq!(stopped.to_string(), "time limit");
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectError {
    /// What kind of failure, with the exit code a result row would carry.
    pub status: Status,
    /// The reason, as a result row reports it.
    pub reason: String,
}

impl std::fmt::Display for SelectError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.reason)
    }
}

impl std::error::Error for SelectError {}

/// The verdict class of a finished check.
pub use dive_symbolic::Status;

/// How a check ended.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Outcome {
    /// The check delivered its rows and ended with this status.
    Done(Status),
    /// `auto` found no finite representation, or its search reached a
    /// state where a partial operator fails, which is Core's evaluation
    /// error. No row was delivered; the caller runs Core on the same model.
    #[non_exhaustive]
    UseCore {
        /// Why no finite representation admits the model, or the partial
        /// operator's reason.
        reason: String,
    },
}

/// The profile a counterexample is replayed in. Each route replays in the
/// profile of its request ([`Replay::of`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Replay {
    /// The TLC profile, seed 0 and fingerprint 0.
    Tlc,
    /// The default profile.
    Default,
    /// The profile, seed and fingerprint index Core reported: the
    /// counterexample of `auto`'s Core run.
    #[non_exhaustive]
    Seeded {
        /// The profile.
        profile: Profile,
        /// The seed.
        seed: u64,
        /// The fingerprint polynomial index.
        fp: usize,
    },
}

impl Replay {
    /// The replay of a route that runs in `profile`.
    ///
    /// ```
    /// use dive_api::symbolic::{Profile, Replay};
    ///
    /// assert_eq!(Replay::of(Profile::Tlc), Replay::Tlc);
    /// assert_eq!(Replay::of(Profile::Default), Replay::Default);
    /// ```
    #[must_use]
    pub const fn of(profile: Profile) -> Self {
        match profile {
            Profile::Tlc => Self::Tlc,
            Profile::Default => Self::Default,
        }
    }

    /// `profile` with the `seed` and fingerprint index `fp` a Core run
    /// reported.
    #[must_use]
    pub const fn seeded(profile: Profile, seed: u64, fp: usize) -> Self {
        Self::Seeded { profile, seed, fp }
    }

    /// The profile replayed in.
    #[must_use]
    pub const fn profile(self) -> Profile {
        match self {
            Self::Tlc => Profile::Tlc,
            Self::Default => Profile::Default,
            Self::Seeded { profile, .. } => profile,
        }
    }
}
