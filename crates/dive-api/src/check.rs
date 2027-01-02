//! Model checking (`dive check`): load, bind and check a specification, and
//! report the result as a versioned JSON document or TLC-style text.

use dive_explore::storage::InitialStates;
use std::path::PathBuf;
use std::sync::{Arc, atomic::AtomicBool};
use std::time::Duration;

use dive_eval::Profile;
use dive_runtime::{CheckOptions, CheckResult, Verdict};
use dive_sema::{Options, SearchPath};
use dive_store::StoreMode;
use serde_json::{Value, json};

use crate::{AnalyzeReport, ConfigReport};

#[path = "candidate_error.rs"]
mod candidate_error;
mod replay;
pub(crate) use replay::confirmed_place;

/// Version of ordinary safety JSON documents produced by [`CheckReport::to_json`].
pub const CHECK_SCHEMA_VERSION: u32 = crate::REPORT_SCHEMA_VERSION;

/// Version of temporal JSON documents, shared with all public reports.
/// Temporal claims require their actual final or prefix execution facts.
pub const TEMPORAL_CHECK_SCHEMA_VERSION: u32 = crate::REPORT_SCHEMA_VERSION;

/// Historical native exit codes, selected by `dive check --exit-codes native`
/// and the dive profile's [`CheckReport::exit_code`]. The CLI default uses TLC's
/// deciding status independently of evaluator profile (`EC.ExitStatus`: 0,
/// 10–14, 75–77, 150, 151, 255). Codes below marked "both" keep their meaning.
pub mod exit {
    /// No error found.
    pub const SUCCESS: u8 = 0;
    /// The specification or configuration was rejected, or TLC's binding
    /// of the model failed (dive profile; TLC's 150/151 under `--compat=tlc`).
    pub const REJECTED: u8 = 1;
    /// A malformed command line or unreadable input (both).
    pub const USAGE: u8 = 2;
    /// dive refused, naming the feature, or hit a resource limit; no verdict
    /// (both).
    pub const UNSUPPORTED: u8 = 3;
    /// An internal error in dive; no verdict (both).
    pub const INTERNAL: u8 = 4;
    /// The run's budget (`--time-limit`, `--max-memory`) ran out; no verdict
    /// (both).
    pub const STOPPED: u8 = 5;
    /// An invariant, property, action property or postcondition is violated.
    pub const VIOLATION: u8 = 10;
    /// A deadlock was reached.
    pub const DEADLOCK: u8 = 11;
    /// An assumption is false or failed to evaluate.
    pub const ASSUMPTION: u8 = 12;
    /// Evaluation failed: an error, a failed `Assert`, an overflow, an
    /// incompletely specified state.
    pub const EVALUATION: u8 = 13;
}

/// Process status conventions, independently of evaluator semantics.
///
/// `dive check` selects [`Self::Tlc`] by default. Existing
/// [`CheckReport::exit_code`] callers retain their profile's historical status;
/// select explicitly with [`CheckReport::exit_code_for`].
///
/// ```
/// use dive_api::{CheckReport, ExitConvention};
/// fn process_status(report: &CheckReport) -> u8 {
///     report.exit_code_for(ExitConvention::Tlc)
/// }
/// # let _ = process_status;
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ExitConvention {
    /// Historical native statuses, including violation 10 and rejection 1.
    Native,
    /// The existing deciding TLC error-class status, without changing evaluation.
    Tlc,
}

impl ExitConvention {
    /// The CLI spelling reported in `options.exit_codes`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Native => "native",
            Self::Tlc => "tlc",
        }
    }
}

/// The store `dive check` uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[non_exhaustive]
pub enum Store {
    /// Fingerprints (the default, as in TLC).
    #[default]
    Fingerprint,
    /// Full states (`--store exact`): an exhaustive result with no
    /// fingerprint-collision caveat.
    Exact,
}

/// A run-budget setting: the profile's default, no limit, or an
/// explicit value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum BudgetSetting<T> {
    /// The profile's default: for the time limit none in both profiles, as in
    /// TLC; for memory [`dive_runtime::budget::default_memory`] in both.
    #[default]
    Default,
    /// No limit (`none`).
    Unlimited,
    /// This limit.
    Explicit(T),
}

impl<T: Copy> BudgetSetting<T> {
    pub(crate) fn resolve(self, default: Option<T>) -> (Option<T>, &'static str) {
        match self {
            Self::Default => (default, if default.is_some() { "default" } else { "none" }),
            Self::Unlimited => (None, "none"),
            Self::Explicit(value) => (Some(value), "explicit"),
        }
    }
}

/// Temporal checking strategy for a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[non_exhaustive]
pub enum TemporalMode {
    /// Ordinary checking. Eligible temporal requests use bounded final analysis
    /// in the TLC profile and deterministic completed-level checks in the dive
    /// profile.
    #[default]
    Ordinary,
    /// Search every configured temporal property at each due completed level.
    /// Any independently validated counterexample can decide the run.
    PeriodicAll,
}

/// What to check and how.
#[derive(Clone, Debug, Default)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent public checking options retain their boolean API"
)]
pub struct CheckRequest {
    /// Opt-in authenticated native pure-safety workers. None is TLC-equivalent.
    /// Requires explicit Core, seed and fingerprint; secret bytes never enter reports.
    ///
    /// ```no_run
    /// use dive_api::{CheckRequest, DistributedOptions, check_file};
    /// let request = CheckRequest {
    ///     file: "Counter.tla".into(), seed: Some(0), fp: Some(0),
    ///     distributed: Some(DistributedOptions::new(
    ///         vec!["127.0.0.1:7801".parse()?, "127.0.0.1:7802".parse()?],
    ///         "worker.key".into(),
    ///     )),
    ///     ..CheckRequest::default()
    /// };
    /// let report = check_file(&request)?;
    /// println!("{}", report.to_json());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub distributed: Option<crate::DistributedOptions>,
    /// Explicit producer-only Core debugger capability. None is the ordinary
    /// TLC-equivalent setting; use `debug::Session` for a managed session.
    pub debugger: Option<Arc<dyn dive_core::debug::Observer>>,
    /// `--source-coverage`: native source-expression work. Core does not
    /// implement it, so `true` is a named refusal.
    pub source_coverage: bool,
    /// `--coverage 0`: TLC's logical action-context costs. Core does not
    /// implement them, so `true` is a named refusal.
    pub tlc_coverage: bool,
    /// Explicit spec host categories, default-empty in both profiles: a
    /// specification gets host access only when it is granted.
    /// The first slice supports source-binding environment and TXT/UTF-8 reads.
    pub host_access: crate::HostAccess,
    /// Explicit bounded transient disk seen-state route. None keeps the memory
    /// reference; disk uses reported inline fallback and is not a total-RAM budget.
    pub seen_disk: Option<dive_runtime::SeenOptions>,
    /// Opt-in encoded frontier budget per current/next queue, in bytes. This
    /// does not bound seen sets, candidates, traces, graphs or process memory.
    pub frontier_memory_bytes: Option<usize>,
    /// Store independent DAG chunks on disk for ordinary fingerprint safety.
    /// This allows value reclamation between committed expansion batches.
    pub independent_frontier: bool,
    /// Parent directory for private transient frontier spill files. Requires
    /// [`Self::frontier_memory_bytes`] or [`Self::independent_frontier`].
    pub frontier_directory: Option<PathBuf>,
    /// Encoded candidate bytes per worker for explicit Core pure safety BFS.
    /// Zero forces disk. This excludes active evaluator roots, codec scratch,
    /// accepted Store values and whole-process memory.
    pub candidate_memory_bytes: Option<usize>,
    /// Parent directory for private candidate files; requires a candidate budget.
    pub candidate_directory: Option<PathBuf>,
    /// Opt-in completed-level measured Store-byte trigger under pure Core safety.
    /// Zero forces every boundary. This is not a live-root or process-memory cap.
    /// The TLC-equivalent setting is None. Recovery-only is supported.
    pub store_compact_bytes: Option<usize>,
    /// Separate retained predecessor-record capacity budget for safety BFS.
    /// Zero spills immediately; omitted preserves the in-memory counterpart.
    /// Reconstruction buffers and all other search storage are outside it.
    pub predecessor_memory_bytes: Option<usize>,
    /// Parent of private transient log directories. Requires a budget; omitted
    /// uses the system temporary directory. Files are removed before certification.
    pub predecessor_directory: Option<PathBuf>,
    /// The root module file.
    pub file: PathBuf,
    /// The configuration; `<file stem>.cfg` beside it by default, as in TLC.
    pub config: Option<PathBuf>,
    /// The predicates that stand in for the configuration's (`--init`,
    /// `--next`).
    pub predicates: dive_config::Predicates,
    /// Module directories searched before the standard modules.
    pub library_paths: Vec<PathBuf>,
    /// Module directories searched after the standard modules.
    pub module_paths: Vec<PathBuf>,
    /// `--compat=tlc`.
    pub compat_tlc: bool,
    /// Whole-run symmetry/liveness policy; `Unreduced` in both profiles when
    /// omitted. TLC-equivalent: `Tlc`, refused for quotient temporal checking.
    pub symmetry_liveness: Option<dive_model::SymmetryLiveness>,
    /// `--action-composition off|tlc|tla`; `None` is the profile's
    /// setting: `tla` by default, `off` under `--compat=tlc` (TLC without
    /// `-Dtlc2.tool.impl.Tool.cdot=true`).
    pub action_composition: Option<dive_eval::ActionComposition>,
    /// The store.
    pub store: Store,
    /// `--seed`; a fresh seed otherwise (always reported).
    pub seed: Option<i64>,
    /// `--java-time`: the value of `TLC!JavaTime` for the whole run, at most
    /// [`dive_eval::JAVA_TIME_MAX`]. `None` reads the clock once at start-up
    /// (D-054). Always reported, so `--seed` with `--java-time` replays a run.
    pub java_time: Option<u32>,
    /// `--core-sample N` (`--engine core`): after the search, compare the
    /// successors of `N` sampled expanded states with the dive-eval
    /// evaluator's. Diagnostic
    /// only: every result is unchanged. `None` samples nothing.
    pub core_sample: Option<usize>,
    /// `--fp`; TLC picks one at random under `--compat=tlc`, dive uses 0.
    pub fp: Option<usize>,
    /// `--workers`; `None` is the profile's default (TLC's 1 under
    /// `--compat=tlc`, the available parallelism otherwise).
    pub workers: Option<usize>,
    /// TLC's `-deadlock`: do not check for deadlock.
    pub no_deadlock: bool,
    /// `--sequential`: every level inline with one logical worker, as
    /// sequential mode does. Results are identical.
    pub sequential: bool,
    /// Test-only chaos scheduling (`--chaos SEED`, or `DIVE_CHAOS`); see
    /// `dive_runtime::CheckOptions::chaos`. Results must be identical.
    pub chaos: Option<u64>,
    /// Temporal checking strategy. `Ordinary` selects final analysis for
    /// eligible TLC-profile temporal roles and deterministic completed-level
    /// checks for eligible dive-profile roles. Unsupported combinations retain
    /// named refusals.
    pub temporal: TemporalMode,
    /// CLI-internal: refuse the model's temporal properties instead of
    /// checking them, appending this text to the refusal. The `dive` CLI sets
    /// it for strategies it accepts but Core does not implement, such as
    /// `--lncheck final --lasso short`. A model without temporal properties
    /// is checked as usual. Not part of the supported API.
    #[doc(hidden)]
    pub temporal_refusal: Option<String>,
    /// Completed-level schedule for ordinary dive-profile temporal checking
    /// (TLC checks only at the end). The default is the documented [`PeriodicSchedule::DEFAULT`];
    /// Ordinary TLC-profile requests ignore it. `PeriodicAll` uses it in either profile.
    pub periodic: PeriodicSchedule,
    /// `--time-limit`: wall-clock time for the whole check.
    pub time_limit: BudgetSetting<std::time::Duration>,
    /// Cooperative cancellation after loading. Share a flag with the caller
    /// and set it to `true` until the check returns. The report records a
    /// cancellation as `stopped` with no model verdict.
    ///
    /// ```no_run
    /// use std::sync::{Arc, atomic::AtomicBool};
    /// let canceled = Arc::new(AtomicBool::new(false));
    /// let request = dive_api::CheckRequest {
    ///     file: "Counter.tla".into(),
    ///     cancel: Some(canceled.clone()),
    ///     ..dive_api::CheckRequest::default()
    /// };
    /// // Another thread can set `canceled` while `check_file` runs.
    /// let report = dive_api::check_file(&request)?;
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub cancel: Option<Arc<AtomicBool>>,
    /// Test-only: the time limit counts from this point of the run instead
    /// of from the start (the end of start-up, the end of `Init`, or the
    /// first temporal atom evaluation), so a phase-specific budget test
    /// cannot expire in an earlier phase when its runner is descheduled.
    /// Not part of the supported API.
    #[doc(hidden)]
    pub hold_time_until: Option<dive_runtime::budget::HoldPoint>,
    /// Test-only: the most elements visited, for one that decides, of a set
    /// too large to enumerate. Not part of the supported API.
    #[doc(hidden)]
    pub search_limit: Option<u64>,
    /// `--max-memory`: the whole process's resident-memory
    /// ceiling, in bytes. A set built by any check in the process must fit the
    /// limits of all the checks that run at that time.
    pub max_memory: BudgetSetting<u64>,
    /// Maximum admitted distinct in-model identities; `None` is TLC-equivalent.
    pub max_states: Option<u64>,
    /// Maximum BFS discovery depth (Init is depth one); `None` is TLC-equivalent.
    pub max_depth: Option<u64>,
}

/// Completed-level schedule for ordinary dive-profile temporal checking.
pub use dive_liveness::analyze::periodic::Schedule as PeriodicSchedule;

/// The phase a check ended in.
#[derive(Debug)]
enum Phase {
    /// Resource exhaustion observed before model binding begins.
    BudgetStopped(dive_runtime::budget::Stopped),
    /// The specification was rejected by the front end.
    SpecRejected(Box<AnalyzeReport>),
    /// The configuration was rejected.
    ConfigRejected(Box<ConfigReport>),
    /// The specification could not be lowered (a refusal).
    Unlowered(String),
    /// The checker ran.
    Checked(Box<CheckResult>),
    /// Independently validated bounded temporal analysis.
    Temporal(Box<crate::temporal::Report>),
    /// No temporal verdict: a refusal, limit, evaluation or internal failure.
    TemporalError(Box<crate::temporal::Failure>),
}

/// The outcome of `dive check`.
#[derive(Debug)]
pub struct CheckReport {
    checkpoint_request: Option<dive_runtime::checkpoint::Request>,
    checkpoint_receipt: Option<dive_runtime::checkpoint::Receipt>,
    file: String,
    config: String,
    profile: Profile,
    opts: CheckOptions,
    seed_given: bool,
    /// Where the run's `JavaTime` came from: `flag` or `clock`.
    java_time_source: &'static str,
    /// The `JavaTime` counterexample documents record: the run's, when the
    /// specification uses `JavaTime`.
    recorded_java_time: Option<u32>,
    symmetry_liveness_explicit: bool,
    /// The requested `--action-composition`; Core runs `tlc` with the TLA+
    /// meaning and reports the request beside the setting it ran.
    composition_requested: Option<dive_eval::ActionComposition>,
    fp_given: bool,
    workers_requested: usize,
    /// Where the time and memory limits came from: `default`, `explicit`
    /// or `none`.
    budget_sources: (&'static str, &'static str),
    memory_requested_source: &'static str,
    memory_samples: Option<dive_runtime::budget::MemorySamples>,
    temporal_mode: TemporalMode,
    temporal_configuration: crate::temporal::Configuration,
    phase: Phase,
    /// The core engine's run, when `--engine=core` ran the check.
    core: Option<Box<crate::core_engine::CoreRun>>,
    /// Untrusted original source context captured while this run owns the IR.
    next_error_endpoint: Option<dive_trace::NextStateEndpoint>,
    /// The error's place and source, where the claim that needs no order is
    /// the one the validator confirmed.
    error_endpoint: Option<dive_trace::ErrorEndpoint>,
    /// Untrusted candidate-site observation; fresh replay proves its identities.
    candidate_error_endpoint: Option<dive_trace::CandidateStateEndpoint>,
    view_error_endpoint: Option<dive_trace::ViewSourceEndpoint>,
    /// Observed partial candidate captured while its original IR is owned.
    partial_terminal_endpoint: Option<dive_trace::PartialNextEndpoint>,
    /// The independently confirmed witness of a temporal property's error on
    /// an initial state (#1716).
    initial_temporal_witness: Option<Value>,
    /// Why a `VIEW` quotient was not certified, when the temporal check ran
    /// on the concrete graph instead.
    view_liveness: Option<String>,
    /// What independent replay of the reported finite counterexample found.
    replay: Option<replay::Replay>,
    /// Where the expression is whose error ended temporal checking.
    temporal_error_position: Option<String>,
    /// The definition of that expression, when it has no domain.
    temporal_error_hint: Option<String>,
}

/// Names the first coordinator option that distributed safety does not admit,
/// before the model, configuration or key file is read.
fn distributed_refusal(req: &CheckRequest, checkpoint: bool) -> Option<String> {
    let missing = if req.seed.is_none() {
        Some("--seed")
    } else if req.fp.is_none() {
        Some("--fp")
    } else {
        None
    };
    if let Some(flag) = missing {
        return Some(format!(
            "distributed safety without an explicit {flag} is not implemented; give the same {flag} to the coordinator and every worker"
        ));
    }
    let feature = if checkpoint {
        "checkpoint or recovery"
    } else if req.core_sample.is_some() {
        "--core-sample"
    } else if !req.host_access.is_empty() {
        "spec host-access grants"
    } else if req.sequential {
        "--sequential"
    } else if req.chaos.is_some() {
        "chaos scheduling"
    } else if req.source_coverage {
        "source coverage"
    } else if req.seen_disk.is_some() {
        "disk-backed seen storage"
    } else if req.candidate_memory_bytes.is_some() {
        "candidate spill"
    } else {
        return None;
    };
    Some(format!(
        "distributed safety with {feature} is not implemented"
    ))
}

fn admit_storage_request(req: &CheckRequest) -> Result<(), crate::ApiError> {
    if req.independent_frontier
        && (req.store != Store::Fingerprint
            || req.frontier_memory_bytes.is_some_and(|bytes| bytes != 0)
            || req.core_sample.is_some()
            || req.distributed.is_some()
            || req.debugger.is_some()
            || req.seen_disk.is_some()
            || req.candidate_memory_bytes.is_some())
    {
        return Err(crate::ApiError::Unsupported {
            feature: "independent frontier requires ordinary fingerprint safety, immediate frontier spill and resident candidates and membership".into(),
        });
    }
    if req.store_compact_bytes.is_some() && req.core_sample.is_some() {
        return Err(crate::ApiError::Unsupported {
            feature: "Store reclamation with temporal capture or sampling".into(),
        });
    }
    if let Some(disk) = &req.seen_disk {
        if disk.partitioned
            && (req.store != Store::Fingerprint || req.candidate_memory_bytes.is_some())
        {
            return Err(crate::ApiError::Unsupported { feature: "partitioned membership requires fingerprint safety with resident candidate payloads".into() });
        }
        disk.validate().map_err(|error| crate::ApiError::Rejected {
            message: error.to_string(),
        })?;
    }
    if req.candidate_directory.is_some() && req.candidate_memory_bytes.is_none() {
        return Err(crate::ApiError::Rejected {
            message: "DIVE-A0102: candidate_directory requires candidate_memory_bytes".into(),
        });
    }
    if req.frontier_directory.is_some()
        && req.frontier_memory_bytes.is_none()
        && !req.independent_frontier
    {
        return Err(crate::ApiError::Rejected {
            message: "DIVE-A0100: frontier_directory requires frontier_memory_bytes".into(),
        });
    }
    if req.predecessor_directory.is_some() && req.predecessor_memory_bytes.is_none() {
        return Err(crate::ApiError::Rejected {
            message: "DIVE-A0101: predecessor directory requires predecessor memory budget".into(),
        });
    }
    Ok(())
}

/// Loads, binds and checks the request with the compiled Core. What Core
/// does not implement is an `unsupported` verdict naming it.
///
/// ```no_run
/// use dive_api::{CheckRequest, check_file};
/// let req = CheckRequest { file: "Spec.tla".into(), ..CheckRequest::default() };
/// let report = check_file(&req).unwrap();
/// println!("{}", report.to_json()["engine"]);
/// ```
///
/// # Errors
/// [`crate::ApiError`] if the root file or the configuration cannot be read.
pub fn check_file(req: &CheckRequest) -> Result<CheckReport, crate::ApiError> {
    check_file_in(req, None, FileMode::Ordinary, None, InitialStates::All)
}

/// Checks with Core under explicit strategy switches, as
/// `DIVE_CORE_OPT` gives them (for example `-memo,-delta-hash`); the
/// environment variable is ignored. Every switch must leave every result
/// unchanged.
///
/// # Errors
/// As [`check_file`].
pub fn check_file_core_opts(
    req: &CheckRequest,
    switches: &str,
) -> Result<CheckReport, crate::ApiError> {
    check_file_in(
        req,
        None,
        FileMode::Ordinary,
        Some(switches),
        InitialStates::All,
    )
}

/// Loads and checks files with TLC's configuration-first input error priority.
///
/// Used by the `dive tlc` and `tlc` checking entrypoints after resolving their
/// filenames. Unlike [`check_file`], this reads and parses the configuration
/// before analyzing the module: an unreadable or malformed configuration wins
/// when both inputs are invalid. Request defaults and path spellings are unchanged.
///
/// ```no_run
/// use dive_api::{CheckRequest, check_file_tlc_inputs};
/// let request = CheckRequest {
///     file: "Counter.tla".into(),
///     compat_tlc: true,
///     ..CheckRequest::default()
/// };
/// let report = check_file_tlc_inputs(&request)?;
/// # Ok::<(), dive_api::ApiError>(())
/// ```
///
/// # Errors
/// [`crate::ApiError`] if the configuration or root file cannot be read.
pub fn check_file_tlc_inputs(req: &CheckRequest) -> Result<CheckReport, crate::ApiError> {
    check_file_in(req, None, FileMode::ConfigFirst, None, InitialStates::All)
}

/// Runs the native pure-safety checkpoint/recovery slice. It refuses
/// temporal combinations before loading files. Existing frontier/predecessor
/// budgets configure transient storage; native archive work is separately bounded
/// and excluded from both budgets. Recovery uses
/// saved seed/fingerprint defaults when not explicitly supplied; profile/store
/// and all semantic options must match. Actual workers are reported separately.
///
/// ```no_run
/// use dive_api::{CheckRequest, check_file_checkpoint, checkpoint};
/// let model = CheckRequest { file: "Counter.tla".into(), ..CheckRequest::default() };
/// let native = checkpoint::Request {
///     path: "counter.cp".into(),
///     action: checkpoint::Action::PauseAfterLevels(2),
///     counters: checkpoint::Counters::Tlc,
///     config_source_sha256: None,
/// };
/// let report = check_file_checkpoint(&model, &native)?;
/// assert_eq!(report.to_json()["options"]["checkpoint"]["action"], "pause");
/// # Ok::<(), dive_api::ApiError>(())
/// ```
///
/// # Errors
/// File I/O or malformed native request/metadata, without a model verdict.
pub fn check_file_checkpoint(
    req: &CheckRequest,
    checkpoint: &dive_runtime::checkpoint::Request,
) -> Result<CheckReport, crate::ApiError> {
    check_file_in(
        req,
        Some(checkpoint),
        FileMode::Ordinary,
        None,
        InitialStates::All,
    )
}

/// Which configuration semantics a file check needs.
#[derive(Clone, Copy)]
pub(crate) enum FileMode {
    Ordinary,
    ConfigFirst,
    /// Only the competing-failure search for an unreduced symbolic proof.
    PropertyProof,
    /// Private confirmation of a reached symbolic assertion (D-066).
    SilentAssertion,
}

pub(crate) fn check_file_in(
    req: &CheckRequest,
    checkpoint: Option<&dive_runtime::checkpoint::Request>,
    mode: FileMode,
    core_switches: Option<&str>,
    initial_states: InitialStates,
) -> Result<CheckReport, crate::ApiError> {
    // Core's successor generation nests on the stack up to its depth limit
    // (#1654), so the check runs on a thread with the stack it needs rather
    // than the caller's.
    // A thread that cannot be created leaves the check on the caller's
    // stack, with no generation budget, as before.
    std::thread::scope(|scope| {
        match dive_core::spawn_worker(scope, || {
            check_file_on_stack(req, checkpoint, mode, core_switches, initial_states)
        }) {
            Ok(thread) => thread
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            Err(_) => check_file_on_stack(req, checkpoint, mode, core_switches, initial_states),
        }
    })
}

#[allow(
    clippy::too_many_lines,
    reason = "single ordered loader dispatch for ordinary and native recovery admission"
)]
fn check_file_on_stack(
    req: &CheckRequest,
    checkpoint: Option<&dive_runtime::checkpoint::Request>,
    mode: FileMode,
    core_switches: Option<&str>,
    initial_states: InitialStates,
) -> Result<CheckReport, crate::ApiError> {
    if req.debugger.is_some() {
        let feature = if req.store_compact_bytes.is_some() {
            Some("compiled debugger with Store reclamation is not implemented")
        } else if req.tlc_coverage {
            Some("compiled debugger with TLC logical coverage is not implemented")
        } else if req.source_coverage {
            Some("compiled debugger with native source coverage is not implemented")
        } else if req.distributed.is_some() {
            Some("compiled debugger with distributed safety checking is not implemented")
        } else {
            None
        };
        if let Some(feature) = feature {
            return Err(crate::ApiError::Unsupported {
                feature: feature.into(),
            });
        }
    }
    admit_storage_request(req)?;
    if checkpoint.is_some() && req.seen_disk.as_ref().is_some_and(|s| s.partitioned) {
        return Err(crate::ApiError::Unsupported {
            feature: "partitioned membership with checkpoint or recovery".into(),
        });
    }
    if req.independent_frontier && checkpoint.is_some() {
        return Err(crate::ApiError::Unsupported {
            feature: "independent frontier with checkpoint or recovery".into(),
        });
    }
    if req.debugger.is_some()
        && (checkpoint.is_some() || req.temporal_refusal.is_some() || req.core_sample.is_some())
    {
        return Err(crate::ApiError::Unsupported { feature: "compiled debugger requires explicit Core ordinary safety checking without coverage, sampling or checkpoint".into() });
    }
    if req.distributed.is_some() && req.store_compact_bytes.is_some() {
        return Err(crate::ApiError::Unsupported {
            feature: "distributed safety with Store reclamation is not implemented".into(),
        });
    }
    if req.distributed.is_some() && req.tlc_coverage {
        return Err(crate::ApiError::Unsupported {
            feature: "distributed safety with TLC logical coverage is not implemented".into(),
        });
    }
    if req.distributed.is_some()
        && let Some(feature) = distributed_refusal(req, checkpoint.is_some())
    {
        return Err(crate::ApiError::Unsupported { feature });
    }
    if req.store_compact_bytes.is_some()
        && checkpoint
            .is_some_and(|request| request.action != dive_runtime::checkpoint::Action::Recover)
    {
        return Err(crate::ApiError::Unsupported {
            feature: "Store reclamation with checkpoint pause (discovery residency is unsupported)"
                .into(),
        });
    }
    if req.source_coverage && req.tlc_coverage {
        return Err(crate::ApiError::Unsupported {
            feature: "request native source work or TLC logical coverage separately".into(),
        });
    }
    if req.source_coverage || req.tlc_coverage {
        return Err(crate::ApiError::Unsupported { feature: "source coverage and TLC logical coverage (--source-coverage, --coverage) are not implemented on Core".into() });
    }
    if !req.host_access.is_empty() {
        return Err(crate::ApiError::Unsupported {
            feature: "external inputs (--allow-io, IOUtils/IOEnv) are not implemented on Core, nor with temporal checking or checkpoint/recovery"
                .into(),
        });
    }
    let profile = if req.compat_tlc {
        Profile::Tlc
    } else {
        Profile::Dive
    };
    let recovered_defaults = if let Some(request) = checkpoint
        && request.action == dive_runtime::checkpoint::Action::Recover
    {
        let defaults = crate::core_checkpoint::metadata(&request.path).map_err(|message| {
            crate::ApiError::Rejected {
                message: format!("DIVE-S0400: {message}"),
            }
        })?;
        Some(defaults)
    } else {
        None
    };
    let seed = req
        .seed
        .or(recovered_defaults.map(|p| p.0))
        .unwrap_or_else(dive_stdlib::random::fresh_seed);
    let fp = req
        .fp
        .or(recovered_defaults.map(|p| p.1))
        .unwrap_or_else(|| {
            if req.compat_tlc {
                // TLC: a random polynomial per run unless `-fp` is given
                // (`TLC.java`); reported either way.
                usize::try_from(seed.unsigned_abs() % 131).unwrap_or(0)
            } else {
                0
            }
        });
    let workers_requested = req.workers.unwrap_or_else(|| {
        if req.compat_tlc {
            1
        } else {
            std::thread::available_parallelism().map_or(1, std::num::NonZero::get)
        }
    });
    let mut opts = if req.compat_tlc {
        CheckOptions::tlc(fp, seed)
    } else {
        let mut o = CheckOptions::dive(seed);
        o.fp_index = fp;
        o
    };
    opts.java_time = Some(
        req.java_time
            .unwrap_or_else(dive_stdlib::host::java_time_now),
    );
    opts.eval.host_access = req.host_access;
    if !req.host_access.is_empty() {
        opts.inputs = Some(Arc::new(dive_stdlib::inputs::LiveInputs::new(
            req.host_access,
        )));
    }
    opts.store = match req.store {
        Store::Fingerprint => StoreMode::Fingerprint,
        Store::Exact => StoreMode::Exact,
    };
    opts.no_deadlock = req.no_deadlock;
    if let Some(policy) = req.symmetry_liveness {
        opts.symmetry_liveness = policy;
    }
    if let Some(mode) = req.action_composition {
        // Core composes actions only with their TLA+ meaning. A request for
        // TLC's accounting runs that meaning and says so in the report's
        // options; TLC's composition intermediates are a documented gap (D-022).
        opts.eval.action_composition = crate::core_engine::core_composition(mode);
    }
    opts.seen_disk.clone_from(&req.seen_disk);
    opts.independent_frontier = req.independent_frontier;
    opts.frontier_memory_bytes = req
        .frontier_memory_bytes
        .or(req.independent_frontier.then_some(0));
    opts.frontier_directory.clone_from(&req.frontier_directory);
    opts.candidate_memory_bytes = req.candidate_memory_bytes;
    opts.store_compact_bytes = req.store_compact_bytes;
    opts.candidate_directory
        .clone_from(&req.candidate_directory);
    opts.workers = workers_requested;
    opts.sequential = req.sequential;
    opts.chaos = req.chaos;
    if let Some(limit) = req.search_limit {
        opts.eval.search_limit = limit;
    }
    opts.predecessor_memory_bytes = req.predecessor_memory_bytes;
    opts.max_states = req.max_states;
    opts.max_depth = req.max_depth;
    opts.predecessor_directory
        .clone_from(&req.predecessor_directory);
    let (time, time_source) = req.time_limit.resolve(None);
    let memory_resolution = resolve_memory(req.max_memory, dive_runtime::budget::default_memory);
    let memory_requested_source = match req.max_memory {
        BudgetSetting::Default => "default",
        BudgetSetting::Explicit(_) => "explicit",
        BudgetSetting::Unlimited => "none",
    };
    let (memory, memory_source) = memory_resolution.unwrap_or((None, "unavailable"));
    opts.budget = dive_runtime::budget::Budget::new(time, memory).with_cancel(req.cancel.clone());
    if let Some(point) = req.hold_time_until {
        opts.budget = opts.budget.hold_time_until(point);
    }
    let cfg_path = req
        .config
        .clone()
        .unwrap_or_else(|| req.file.with_extension("cfg"));
    let mut report = CheckReport {
        checkpoint_request: checkpoint.cloned(),
        checkpoint_receipt: None,
        file: req.file.display().to_string(),
        config: cfg_path.display().to_string(),
        profile,
        opts,
        seed_given: req.seed.is_some(),
        java_time_source: if req.java_time.is_some() {
            "flag"
        } else {
            "clock"
        },
        recorded_java_time: None,
        symmetry_liveness_explicit: req.symmetry_liveness.is_some(),
        composition_requested: req.action_composition,
        fp_given: req.fp.is_some(),
        workers_requested,
        budget_sources: (time_source, memory_source),
        memory_requested_source,
        memory_samples: None,
        temporal_mode: req.temporal,
        temporal_configuration: crate::temporal::file_configuration(),
        phase: Phase::Unlowered(String::new()),
        core: None,
        next_error_endpoint: None,
        error_endpoint: None,
        candidate_error_endpoint: None,
        view_error_endpoint: None,
        partial_terminal_endpoint: None,
        initial_temporal_witness: None,
        view_liveness: None,
        replay: None,
        temporal_error_position: None,
        temporal_error_hint: None,
    };
    // TLC's Spec constructor parses ModelConfig before creating SpecProcessor
    // (tlaplus 94d0c50). Keep the file API's existing module-first order.
    let config = if matches!(mode, FileMode::ConfigFirst) {
        let cfg = crate::config::parse_config_file_in(&cfg_path, profile, &req.predicates)?;
        if !cfg.accepted() {
            report.phase = Phase::ConfigRejected(Box::new(cfg));
            return Ok(report);
        }
        Some(cfg)
    } else {
        None
    };
    let search = Options {
        search: SearchPath {
            library_paths: req.library_paths.clone(),
            after_standard: req.module_paths.clone(),
        },
        ..Options::default()
    };
    let analysis =
        dive_sema::analyze_file(&req.file, &search).map_err(|error| crate::ApiError::Io {
            path: report.file.clone(),
            error,
        })?;
    if !analysis.accepted() {
        report.phase = Phase::SpecRejected(Box::new(AnalyzeReport::from_analysis(
            report.file.clone(),
            analysis,
        )));
        return Ok(report);
    }
    let cfg = match config {
        Some(cfg) => cfg,
        None => crate::config::parse_config_file_in(&cfg_path, profile, &req.predicates)?,
    };
    let Some(mut model) = cfg.config().cloned() else {
        report.phase = Phase::ConfigRejected(Box::new(cfg));
        return Ok(report);
    };
    if matches!(mode, FileMode::PropertyProof) {
        // The symbolic binder has checked the symmetry declaration.
        // Its proof retains every labeling. Quotienting here could hide
        // the very violation whose position we are checking (D-075).
        model.symmetry = None;
    }
    let ir = match dive_ir::lower(&analysis) {
        Ok(ir) => Arc::new(ir),
        Err(e) => {
            report.phase = Phase::Unlowered(format!("lowering the specification: {e}"));
            return Ok(report);
        }
    };
    if !req.predicates.is_empty() {
        let bytes = std::fs::read(&cfg_path).map_err(|error| crate::ApiError::Io {
            path: report.config.clone(),
            error,
        })?;
        if let Some(feature) =
            crate::config::dropped_fairness(&ir, &bytes, &req.predicates, profile)
        {
            return Err(crate::ApiError::Unsupported { feature });
        }
    }
    report.recorded_java_time = dive_model::reads_java_time(&ir, &model)
        .then_some(report.opts.java_time)
        .flatten();
    // One clock and one ceiling for every stage of the check itself; loading,
    // parsing and lowering above are not budgeted.
    memory_resolution.map_err(crate::ApiError::BudgetMeasurement)?;
    let checking_started = std::time::Instant::now();
    let (mut watchdog, armed) =
        dive_runtime::budget::arm(&report.opts).map_err(|error| match error {
            dive_runtime::budget::StartError::Measurement(error) => {
                crate::ApiError::BudgetMeasurement(error)
            }
            error => crate::ApiError::BudgetStartup(error),
        })?;
    let armed = armed.into_owned();
    // Let Core report a permanently unsupported option through its normal route.
    report.phase = if let Some(exhausted) = armed
        .budget
        .poll()
        .map_err(crate::ApiError::BudgetMeasurement)?
        && crate::core_engine::option_refusal(&armed, profile == Profile::Tlc).is_none()
    {
        Phase::BudgetStopped(exhausted.during(dive_runtime::budget::Phase::Startup))
    } else if let Some(request) = checkpoint {
        let mut request = request.clone();
        request.config_source_sha256 = Some(dive_runtime::checkpoint::config_source_hash(
            cfg.source_bytes(),
        ));
        let (native, run) =
            crate::core_checkpoint::check(&ir, &model, &armed, &request, profile == Profile::Tlc);
        report.core = Some(Box::new(run));
        report.checkpoint_receipt = native.receipt;
        Phase::Checked(Box::new(native.check))
    } else {
        let config_hash = dive_runtime::checkpoint::config_source_hash(cfg.source_bytes());
        let core = |model: &dive_config::ModelConfig, options: &CheckOptions| {
            crate::core_engine::check(
                &ir,
                model,
                options,
                req.compat_tlc,
                core_switches,
                req.core_sample,
                matches!(mode, FileMode::SilentAssertion),
                core_route(req, options, initial_states),
                req.distributed
                    .as_ref()
                    .map(|options| (options, config_hash.as_str())),
                req.debugger.as_ref(),
            )
        };
        let (mut result, mut run) = core(&model, &armed);
        if let Some(reason) = uncertified_view(&model, &result) {
            // The VIEW is TLC's reduction, not part of the specification:
            // its quotient is not certified, so the property is checked on
            // the concrete graph, within the run's budget and a state cap.
            let mut concrete = model.clone();
            concrete.view = None;
            let capped = CheckOptions {
                max_states: Some(armed.max_states.unwrap_or(VIEW_FALLBACK_STATES)),
                ..armed.clone()
            };
            let (fallback, fallback_run) = core(&concrete, &capped);
            if decided(&fallback) || internal_error(&fallback) {
                (result, run) = (fallback, fallback_run);
                report.view_liveness = Some(view_reason(reason, &result));
            } else if let crate::core_engine::CoreOutcome::Checked(refused) = &mut result
                && let Verdict::Unsupported { feature } = &mut refused.verdict
            {
                use std::fmt::Write as _;
                let _ = match refusal(&fallback) {
                    Some(reason) => write!(feature, "; without the VIEW: {reason}"),
                    None => write!(
                        feature,
                        "; the concrete graph did not finish within the run's budget or {} states",
                        capped.max_states.unwrap_or(VIEW_FALLBACK_STATES)
                    ),
                };
            }
        }
        if let Some(endpoint) = run.confirmed.take() {
            report.error_endpoint = Some(endpoint);
            report.replay = Some(replay::Replay::Valid);
        }
        report.core = Some(Box::new(run));
        result.into()
    };
    let reduced = model.view.is_some() || model.symmetry.is_some();
    // A result from the concrete graph is certified without the VIEW, as
    // it was found (D-058).
    let mut model = if report.view_liveness.is_some() {
        let mut concrete = model.clone();
        concrete.view = None;
        concrete
    } else {
        model
    };
    if report.core.is_some() {
        report.temporal_configuration = crate::temporal::core_file_configuration();
    }
    // A refused temporal strategy: name it in Core's temporal refusal.
    if report.core.is_some()
        && let Some(reason) = &req.temporal_refusal
        && let Phase::Checked(result) = &mut report.phase
        && let Verdict::Unsupported { feature } = &mut result.verdict
        && feature.contains("temporal properties (liveness checking)")
    {
        feature.push_str("; ");
        feature.push_str(reason);
    }
    #[cfg(test)]
    let ir = crate::core_temporal::resource_tests::planted(&ir);
    armed
        .budget
        .release_held_time(dive_runtime::budget::HoldPoint::Replay);
    if let Phase::Checked(result) = &mut report.phase {
        certify_next_receiver(&ir, &model, &armed, result);
    }
    if let Phase::Checked(result) = &report.phase
        && let Verdict::EvaluationError {
            site: dive_runtime::ErrorSite::Next,
            cause,
            reported,
            code,
            verified,
            ..
        } = &result.verdict
    {
        // A default-profile `unspecified-value` error (ADR 0172, D-062)
        // carries Core's general class, which the word claims too, so the
        // independent replay must establish it.
        let unspecified = profile != Profile::Tlc
            && cause.is_eval()
            && cause.message().starts_with("unspecified-value: ");
        report.next_error_endpoint =
            if (*verified && cause.exception_kind().is_some()) || unspecified {
                dive_trace::NextStateEndpoint::from_ordered_error(&ir, cause, *reported, *code)
            } else {
                dive_trace::NextStateEndpoint::from_error(&ir, cause)
            };
    }
    if let Phase::Checked(result) = &report.phase
        && let Verdict::EvaluationError {
            site,
            cause,
            reported,
            code,
            verified: true,
            ..
        } = &result.verdict
        && matches!(
            (cause.exception_kind(), *code),
            (Some(dive_eval::ExceptionKind::ToolRuntime), 2103)
                | (
                    Some(dive_eval::ExceptionKind::EvalException),
                    2132 | 2179 | 2178
                )
        )
        // The ordered replay starts from a step. An error on an initial state
        // has none, and ordinary validation decides it below.
        && result.counterexample.as_ref().is_some_and(|word| word.states.len() > 1)
    {
        let site = match site {
            dive_runtime::ErrorSite::Constraint => Some(dive_trace::CandidateErrorSite::Constraint),
            dive_runtime::ErrorSite::ActionConstraint => {
                Some(dive_trace::CandidateErrorSite::ActionConstraint)
            }
            dive_runtime::ErrorSite::ImpliedAction => {
                Some(dive_trace::CandidateErrorSite::ImpliedAction)
            }
            _ => None,
        };
        if let Some(site) = site {
            report.candidate_error_endpoint =
                dive_trace::CandidateStateEndpoint::from_error(&ir, cause, site, *reported, *code);
        }
    }
    if let Phase::Checked(result) = &report.phase
        && let Verdict::EvaluationError {
            site: dive_runtime::ErrorSite::View,
            cause,
            reported,
            code,
            verified: true,
            ..
        } = &result.verdict
        && matches!(
            (cause.exception_kind(), *code),
            (Some(dive_eval::ExceptionKind::ToolRuntime), 2103)
                | (
                    Some(dive_eval::ExceptionKind::EvalException),
                    2132 | 2179 | 2178
                )
        )
        && result.counterexample.is_some()
    {
        report.view_error_endpoint =
            dive_trace::ViewSourceEndpoint::from_error(&ir, cause, *reported, *code);
    }
    // A `SYMMETRY` that the search did not apply says nothing about its trace.
    if let Phase::Checked(result) = &report.phase
        && let Some(used) = &result.symmetry_use
        && used.unreduced.is_some()
    {
        model.symmetry = None;
    }
    candidate_error::certify(&mut report, &ir, &model, &armed);
    candidate_error::certify_view(&mut report, &ir, &model, &armed);
    candidate_error::certify_invariant(&mut report, &ir, &model, &armed);
    candidate_error::certify_initial_temporal(&mut report, &ir, &model, &armed);
    if let Phase::Checked(result) = &report.phase
        && let Verdict::NotCompletelySpecified {
            initial,
            initial_candidate,
            ..
        } = &result.verdict
        && let Some(partial) = if *initial {
            initial_candidate.as_ref()
        } else {
            result
                .counterexample
                .as_ref()
                .and_then(|cx| cx.states.last())
                .and_then(|state| state.partial.as_ref())
        }
    {
        let mut assignments = serde_json::Map::new();
        let mut unassigned = Vec::new();
        let mut encodable = true;
        for (name, value) in result.var_names.iter().zip(&partial.values) {
            if *initial && !matches!(armed.budget.poll(), Ok(None)) {
                encodable = false;
                break;
            }
            if let Some(value) = value {
                // Init evidence must not force compound/deferred diagnostics
                // after the actual controlled deciding event. Scalars retain
                // the report's existing primitive serialization units.
                if *initial && (value.as_set().is_some() || value.as_fcn().is_some()) {
                    encodable = false;
                    break;
                }
                if let Ok(value) = dive_trace::value_json::to_json(value, report.opts.eval.ctx) {
                    assignments.insert(name.clone(), value);
                } else {
                    encodable = false;
                    break;
                }
            } else {
                unassigned.push(name.clone());
            }
        }
        if encodable && partial.values.len() == result.var_names.len() {
            report.partial_terminal_endpoint = if *initial {
                dive_trace::PartialStateEndpoint::from_initial_candidate(
                    &ir,
                    partial.expression,
                    assignments,
                    unassigned,
                )
            } else {
                dive_trace::PartialStateEndpoint::from_candidate(
                    &ir,
                    partial.expression,
                    assignments,
                    unassigned,
                )
            };
        }
    }
    if report.partial_terminal_endpoint.is_none()
        && let Phase::Checked(result) = &mut report.phase
        && matches!(
            result.verdict,
            Verdict::NotCompletelySpecified { initial: true, .. }
        )
    {
        result.notes.push("Init partial error witness remains unconfirmed: its observed source/bindings were unavailable, its compound assignment encoding is unsupported, or the controlling budget stopped evidence capture.".into());
    }
    replay::confirm_error(&mut report, &ir, &model, &armed, !reduced);
    if initial_states != InitialStates::All {
        certify_cold_safety_word(&mut report, &ir, &model, &armed, &|reason| {
            format!("independent cold fair safety replay: {reason}")
        });
    }
    // A reported later Next error under temporal properties needs a word
    // dive-trace confirms; otherwise it keeps the named refusal (D-053).
    if let Phase::Checked(result) = &report.phase
        && result
            .notes
            .iter()
            .any(|note| crate::core_temporal::later_next_error_note(note))
    {
        let refusal = if matches!(result.verdict, Verdict::NotCompletelySpecified { .. }) {
            crate::core_temporal::LATER_INCOMPLETE_SUCCESSOR_REFUSAL
        } else {
            crate::core_temporal::LATER_NEXT_ERROR_REFUSAL
        };
        certify_cold_safety_word(&mut report, &ir, &model, &armed, &|_| refusal.to_owned());
        if let Phase::Checked(result) = &mut report.phase
            && matches!(result.verdict, Verdict::Unsupported { .. })
        {
            result
                .notes
                .retain(|note| !crate::core_temporal::later_next_error_note(note));
            result.tlc_prints_stats = false;
        }
    }
    certify_register_word(&mut report, &ir, &model, &armed);
    replay::settle(&mut report, &ir, &model, &armed);
    report.stop_over_limit(&armed.budget, checking_started.elapsed());
    if let Some(watchdog) = &mut watchdog {
        let finished = watchdog.finish();
        report.finish_budget(finished, checking_started.elapsed());
    }
    report.memory_samples = armed.budget.memory_samples();
    drop(watchdog);
    match &mut report.phase {
        Phase::Checked(result) => dive_runtime::locate_error(result, &ir),
        Phase::TemporalError(failure) => {
            let error = temporal_evaluation(failure);
            report.temporal_error_position =
                error.and_then(|error| dive_runtime::position(error, &ir));
            report.temporal_error_hint =
                error.and_then(|error| dive_runtime::unbounded_hint(error, &ir));
        }
        _ => {}
    }
    Ok(report)
}

/// Cold search owns the independent check of any earlier finite safety word,
/// as well as the temporal words certified by the native liveness path.
fn certify_cold_safety_word(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    refusal: &dyn Fn(&str) -> String,
) {
    let Some(validation) = independent_check(report, ir, config, options) else {
        return;
    };
    let Phase::Checked(result) = &mut report.phase else {
        return;
    };
    if let Err(reason) = validation {
        result.counterexample = None;
        result.diagnostic_witness = None;
        report.partial_terminal_endpoint = None;
        result.verdict = stopped_in_validation(options).unwrap_or_else(|| Verdict::Unsupported {
            feature: refusal(&reason),
        });
    }
}

/// The stop of a run whose budget ran out during an independent validation
/// that did not finish.
fn stopped_in_validation(options: &CheckOptions) -> Option<Verdict> {
    match options.budget.poll() {
        Ok(None) => None,
        Ok(Some(exhausted)) => Some(Verdict::Stopped(Box::new(
            exhausted.during(dive_runtime::budget::Phase::Validation),
        ))),
        Err(error) => Some(Verdict::BudgetMeasurement { error }),
    }
}

/// The independent validator's check of the reported finite counterexample
/// on a freshly bound model: `None` without one.
fn independent_check(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) -> Option<Result<(), String>> {
    match &report.replay {
        Some(replay::Replay::Valid) => return Some(Ok(())),
        // The verdict is an internal error already.
        Some(_) => return None,
        None => {}
    }
    let document = replay::document(report, options)?;
    let checked = document.and_then(|value| {
        let control = dive_runtime::budget::EvaluationControl::new(
            &options.budget,
            dive_runtime::budget::Phase::Validation,
        )
        .map_err(|error| error.to_string())?;
        match replay::validate(&value, ir, config, options, None, control)? {
            replay::Read::Report(dive_trace::Validation::Valid) => Ok(()),
            replay::Read::Report(invalid) => Err(invalid.to_string()),
            replay::Read::Fault(bug) => Err(bug),
        }
    });
    if checked.is_ok() {
        report.replay = Some(replay::Replay::Valid);
    }
    Some(checked)
}

/// A Core run with TLC registers that does not end in success reports its
/// counterexample only once the independent validator accepts it, which it
/// does for registers that are only written after start-up, and for those that
/// `ASSUME`s wrote and a single-candidate `Init` read. Anything else keeps the
/// named refusal.
fn certify_register_word(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) {
    let Some(run) = report.core.as_ref().filter(|run| run.registers) else {
        return;
    };
    let changes = run.register_changes;
    let checked = independent_check(report, ir, config, options).unwrap_or_else(|| {
        let claims = matches!(&report.phase, Phase::Checked(result) if matches!(
            result.verdict,
            Verdict::InvariantViolated { .. }
                | Verdict::PropertyViolatedInitially { .. }
                | Verdict::ActionPropertyViolated { .. }
                | Verdict::Deadlock
        ));
        if changes && claims {
            Err("the run has no counterexample".to_owned())
        } else {
            Ok(())
        }
    });
    let Err(reason) = checked else {
        return;
    };
    let Phase::Checked(result) = &mut report.phase else {
        return;
    };
    result.counterexample = None;
    result.diagnostic_witness = None;
    report.partial_terminal_endpoint = None;
    result.verdict = stopped_in_validation(options).unwrap_or_else(|| Verdict::Unsupported {
        feature: format!(
            "TLCSet or TLCGet in a run that does not end in success, whose counterexample the independent validator does not accept: {reason} (M1 core)"
        ),
    });
}

/// Select the ordinary profile schedule or an explicit all-property prefix search.
/// A refused temporal strategy has no route.
fn core_route(
    req: &CheckRequest,
    options: &CheckOptions,
    initial_states: InitialStates,
) -> Option<crate::core_temporal::Route> {
    req.temporal_refusal.is_none().then(|| {
        (options.profile == dive_eval::Profile::Dive || req.temporal == TemporalMode::PeriodicAll)
            .then_some((req.periodic, req.temporal, initial_states))
    })
}

/// The most distinct states the concrete graph may reach when a `VIEW`
/// quotient is not certified for temporal checking, unless `--max-states`
/// sets the bound.
pub(crate) const VIEW_FALLBACK_STATES: u64 = 1_000_000;

/// Why a check under `model`'s `VIEW` refused: its quotient is not
/// certified.
fn uncertified_view(
    model: &dive_config::ModelConfig,
    outcome: &crate::core_engine::CoreOutcome,
) -> Option<String> {
    let crate::core_engine::CoreOutcome::Checked(result) = outcome else {
        return None;
    };
    let Verdict::Unsupported { feature } = &result.verdict else {
        return None;
    };
    model.view.as_ref()?;
    feature
        .strip_prefix(crate::core_temporal::VIEW_TEMPORAL)
        .unwrap_or(feature)
        .strip_prefix(crate::core_temporal::VIEW_UNCERTIFIED)
        .and_then(|reason| reason.strip_suffix(" (core)"))
        .map(str::to_owned)
}

/// The `reason` of [`uncertified_view`] for the report of `outcome`, the check
/// without the `VIEW`. One that did not apply the model's `SYMMETRY` does not
/// say that the reduction stood in the way.
fn view_reason(reason: String, outcome: &crate::core_engine::CoreOutcome) -> String {
    match outcome {
        crate::core_engine::CoreOutcome::Checked(result)
            if reason == crate::core_engine::VIEW_WITH_SYMMETRY
                && result
                    .symmetry_use
                    .as_ref()
                    .is_some_and(|used| used.unreduced.is_some()) =>
        {
            "the VIEW certificate is not tried for a model that declares SYMMETRY".to_owned()
        }
        _ => reason,
    }
}

/// Whether a core run reached a verdict, not a refusal, a stop or an error.
fn decided(outcome: &crate::core_engine::CoreOutcome) -> bool {
    match outcome {
        crate::core_engine::CoreOutcome::Checked(result) => result.verdict.is_verdict(),
        crate::core_engine::CoreOutcome::Temporal(report) => report.decided(),
        crate::core_engine::CoreOutcome::TemporalFailure(_) => false,
    }
}

/// Why a core run refused the model, not that it stopped at a limit.
fn refusal(outcome: &crate::core_engine::CoreOutcome) -> Option<String> {
    match outcome {
        crate::core_engine::CoreOutcome::Checked(result) => match &result.verdict {
            Verdict::Unsupported { feature } => Some(feature.clone()),
            _ => None,
        },
        crate::core_engine::CoreOutcome::Temporal(_) => None,
        crate::core_engine::CoreOutcome::TemporalFailure(failure) => {
            (temporal_failure_kind(failure) == "unsupported").then(|| failure.to_string())
        }
    }
}

/// Whether a core run ended in a bug in dive, which no other result hides.
fn internal_error(outcome: &crate::core_engine::CoreOutcome) -> bool {
    match outcome {
        crate::core_engine::CoreOutcome::Checked(result) => {
            matches!(result.verdict, Verdict::InternalError { .. })
        }
        crate::core_engine::CoreOutcome::Temporal(_) => false,
        crate::core_engine::CoreOutcome::TemporalFailure(failure) => {
            temporal_failure_kind(failure) == "internal-error"
        }
    }
}

impl From<crate::core_engine::CoreOutcome> for Phase {
    fn from(outcome: crate::core_engine::CoreOutcome) -> Self {
        match outcome {
            crate::core_engine::CoreOutcome::Checked(r) => Self::Checked(r),
            crate::core_engine::CoreOutcome::Temporal(r) => Self::Temporal(r),
            crate::core_engine::CoreOutcome::TemporalFailure(f) => Self::TemporalError(f),
        }
    }
}

pub(crate) fn resolve_memory(
    setting: BudgetSetting<u64>,
    default: impl FnOnce() -> Option<u64>,
) -> Result<(Option<u64>, &'static str), dive_runtime::budget::MeasurementError> {
    match setting {
        BudgetSetting::Default => default()
            .filter(|bytes| *bytes != 0)
            .map(|bytes| (Some(bytes), "default"))
            .ok_or_else(dive_runtime::budget::MeasurementError::default_ceiling_unavailable),
        BudgetSetting::Explicit(bytes) => Ok((Some(bytes), "explicit")),
        BudgetSetting::Unlimited => Ok((None, "none")),
    }
}

/// Admit a diagnostic wrapper only after fresh source-bound word validation.
/// The producer's typed receiver observation is a request, never a certificate.
fn certify_next_receiver(
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    result: &mut CheckResult,
) {
    let Verdict::EvaluationError {
        site: dive_runtime::ErrorSite::Next,
        cause,
        reported,
        verified: false,
        ..
    } = &result.verdict
    else {
        return;
    };
    if !cause.value_method().is_some_and(|receiver| {
        receiver.method() == dive_eval::ValueMethod::FunctionMaterialize
            && receiver.source().is_none()
    }) {
        return;
    }
    let Some(path) = result
        .counterexample
        .as_ref()
        .filter(|path| path.states.len() == 1)
    else {
        return;
    };
    let Some(endpoint) =
        dive_trace::NextStateEndpoint::from_ordered_error(ir, cause, *reported, 2147)
    else {
        return;
    };
    let request = trace_doc(
        result,
        &path.states,
        options.eval.ctx,
        Endpoints {
            next: Some(&endpoint),
            ..Endpoints::default()
        },
    )
    .and_then(|value| dive_trace::TraceDoc::from_json(&value));
    let Ok(document) = request else {
        return;
    };
    let control = match dive_runtime::budget::EvaluationControl::new(
        &options.budget,
        dive_runtime::budget::Phase::Validation,
    ) {
        Ok(control) => control,
        Err(error) => {
            result
                .notes
                .push(format!("Next receiver proof refused: {error}"));
            return;
        }
    };
    let recipe = dive_model::Recipe::new(
        ir.clone(),
        config.clone(),
        options.eval,
        options.no_deadlock,
    )
    .with_symmetry_liveness(options.symmetry_liveness);
    let session = dive_trace::Session::new(recipe, None).with_java_time(options.java_time);
    let checked = session.read_controlled(&document, control);
    let bug = match &checked {
        Ok((report, _)) => report.bug().map(str::to_owned),
        Err(error) => error.is_fault().then(|| error.to_string()),
    };
    if let Some(bug) = bug {
        result.verdict = Verdict::InternalError {
            message: format!(
                "the search reported an evaluation error, but independent validation of its trace failed: {bug}"
            ),
        };
        result.tlc_prints_stats = false;
        return;
    }
    match checked {
        Ok((report, _)) if report.validation == dive_trace::Validation::Valid => {
            if let Verdict::EvaluationError { code, name, verified, .. } = &mut result.verdict {
                *code = 2147;
                *name = "TLC_FINGERPRINT_EXCEPTION";
                *verified = true;
            }
        }
        Ok((report, _)) => result.notes.push(format!(
            "Next function receiver diagnostic lifetime remains unproved: {}",
            report.validation
        )),
        Err(error) => result.notes.push(format!(
            "Next function receiver diagnostic proof stopped; the original cause, class and counts are retained: {error}"
        )),
    }
}

impl CheckReport {
    fn endpoints(&self) -> Endpoints<'_> {
        Endpoints {
            next: self.next_error_endpoint.as_ref(),
            partial: self.partial_terminal_endpoint.as_ref(),
            candidate: self.candidate_error_endpoint.as_ref(),
            view: self.view_error_endpoint.as_ref(),
            error: self.error_endpoint.as_ref(),
        }
    }

    /// A run that ends because a set does not fit the memory limit stopped
    /// there: a larger limit can answer it.
    fn stop_over_limit(&mut self, budget: &dive_runtime::budget::Budget, elapsed: Duration) {
        use dive_runtime::budget::Phase as Stage;
        match &mut self.phase {
            Phase::Checked(result) => {
                let Verdict::Unsupported { feature } = &result.verdict else {
                    return;
                };
                let stage = if result.stats.is_some() {
                    Stage::Search
                } else {
                    Stage::Startup
                };
                let Some(stop) = budget.set_over_limit(feature, stage, elapsed) else {
                    return;
                };
                result.verdict = Verdict::Stopped(Box::new(stop));
                result.counterexample = None;
                result.collision = None;
                result.tlc_prints_stats = false;
            }
            Phase::TemporalError(failure) if temporal_failure_kind(failure) == "unsupported" => {
                failure.stop_over_limit(budget, elapsed);
            }
            _ => {}
        }
    }
    fn finish_budget(
        &mut self,
        finished: Result<
            Option<dive_runtime::budget::Exhausted>,
            dive_runtime::budget::MeasurementError,
        >,
        elapsed: Duration,
    ) {
        match &mut self.phase {
            Phase::Checked(result) => {
                result.elapsed = elapsed;
                dive_runtime::budget::finish_result(
                    result,
                    finished,
                    dive_runtime::budget::Phase::Finalization,
                );
            }
            Phase::Temporal(report) => {
                if let Some(failure) = crate::temporal::finish_report(report, finished, elapsed) {
                    self.phase = Phase::TemporalError(Box::new(failure));
                }
            }
            // An earlier genuine error keeps its classification.
            _ => {}
        }
    }
    fn temporal_schema(&self) -> bool {
        matches!(&self.phase, Phase::Temporal(_) | Phase::TemporalError(_))
    }

    fn multiworker_temporal_request(&self) -> bool {
        self.workers_requested > 1
            && !self.opts.sequential
            && self.core.is_some()
            && self.temporal_schema()
    }

    /// The safety checker's result, including a safety stop in final/short
    /// checking. Temporal holds/violations use [`Self::temporal_result`].
    #[must_use]
    pub fn result(&self) -> Option<&CheckResult> {
        match &self.phase {
            Phase::Checked(r) => Some(r),
            _ => None,
        }
    }

    /// Separate original initial-state diagnostic context. This is not a formal
    /// counterexample; its named cause and deciding replay need independent proof.
    #[must_use]
    pub fn diagnostic_witness(&self) -> Option<&dive_runtime::DiagnosticWitness> {
        self.result()
            .and_then(|result| result.diagnostic_witness.as_ref())
    }

    /// The validated temporal result, when final/short checking ran. Safety
    /// stops are exposed through [`Self::result`] instead.
    #[must_use]
    pub fn temporal_result(&self) -> Option<&crate::temporal::Report> {
        if let Phase::Temporal(r) = &self.phase {
            Some(r)
        } else {
            None
        }
    }

    /// The typed temporal failure, when temporal checking stopped without a
    /// verdict: its [`crate::temporal::Error`], stage and available evidence.
    #[must_use]
    pub fn temporal_failure(&self) -> Option<&crate::temporal::Failure> {
        if let Phase::TemporalError(failure) = &self.phase {
            Some(failure)
        } else {
            None
        }
    }

    /// The verdict's name in the JSON document.
    #[must_use]
    pub fn verdict(&self) -> &'static str {
        match &self.phase {
            Phase::BudgetStopped(_) => "stopped",
            Phase::SpecRejected(_) | Phase::ConfigRejected(_) => "rejected",
            Phase::Unlowered(_) => "unsupported",
            Phase::Checked(r) => r.verdict.kind(),
            Phase::Temporal(r) => match r.outcome() {
                crate::temporal::Outcome::NativeHolds(_) => "success",
                crate::temporal::Outcome::NativeViolation(_)
                | crate::temporal::Outcome::NativePrefixViolation(_)
                | crate::temporal::Outcome::NativeBadPrefix(_) => "liveness-violation",
                crate::temporal::Outcome::Safety(_) => "internal-error",
            },
            Phase::TemporalError(e) => temporal_failure_kind(e),
        }
    }

    /// TLC's class for a cfg file the TLC profile's reader rejected.
    ///
    /// `dive-config`'s classes are checked against the pinned TLC's
    /// `ModelConfig` (`crates/dive-config/tests/tlc_oracle.rs`): the same
    /// `EC` code and exit status, 151 for `CFG_*` and 255 for `GENERAL`.
    /// The default profile's reader accepts files TLC rejects, so its
    /// rejections claim no TLC class.
    fn config_tlc_class(&self) -> Option<dive_config::TlcError> {
        match &self.phase {
            Phase::ConfigRejected(c) if self.profile == Profile::Tlc => {
                c.parse().error().and_then(|d| d.tlc)
            }
            _ => None,
        }
    }

    /// The historical API profile's exit code (see [`exit`]).
    ///
    /// This remains native for the dive profile and TLC for the TLC profile.
    /// The CLI's independent default is selected with [`Self::exit_code_for`].
    #[must_use]
    pub fn exit_code(&self) -> u8 {
        self.exit_code_for(if self.profile == Profile::Tlc {
            ExitConvention::Tlc
        } else {
            ExitConvention::Native
        })
    }

    /// Selects a process status without changing the evaluator's profile.
    ///
    /// TLC statuses come from the deciding class, not its reported message.
    /// Refusal/resource 3 and internal error 4 are preserved in both conventions.
    /// This does not establish parity of an unverified class or model result.
    #[must_use]
    pub fn exit_code_for(&self, convention: ExitConvention) -> u8 {
        let tlc = convention == ExitConvention::Tlc;
        match &self.phase {
            Phase::BudgetStopped(_) => exit::STOPPED,
            Phase::SpecRejected(_) => {
                if tlc {
                    150
                } else {
                    exit::REJECTED
                }
            }
            Phase::ConfigRejected(_) => {
                if tlc {
                    self.config_tlc_class().map_or(151, |class| class.exit_code)
                } else {
                    exit::REJECTED
                }
            }
            Phase::Unlowered(_) => exit::UNSUPPORTED,
            Phase::Temporal(r) => match r.outcome() {
                crate::temporal::Outcome::NativeHolds(_) => exit::SUCCESS,
                // TLC records its finite-prefix ending as a behavior safety
                // error (`TLC_INVARIANT_VIOLATED_BEHAVIOR`), exit 12.
                crate::temporal::Outcome::NativeBadPrefix(_) if tlc => 12,
                crate::temporal::Outcome::NativeViolation(_)
                | crate::temporal::Outcome::NativePrefixViolation(_)
                | crate::temporal::Outcome::NativeBadPrefix(_) => {
                    if tlc {
                        13
                    } else {
                        exit::VIOLATION
                    }
                }
                crate::temporal::Outcome::Safety(_) => exit::INTERNAL,
            },
            Phase::TemporalError(e) => match temporal_failure_kind(e) {
                "internal-error" => exit::INTERNAL,
                "stopped" => exit::STOPPED,
                "model-error" => {
                    if tlc {
                        if let crate::temporal::Error::Binding(failure) = e.error() {
                            failure
                                .error
                                .code()
                                .map_or(exit::INTERNAL, dive_runtime::tlc_exit_status)
                        } else {
                            exit::INTERNAL
                        }
                    } else {
                        exit::REJECTED
                    }
                }
                "evaluation-error" => {
                    if tlc {
                        if temporal_startup_tautology(e) {
                            dive_runtime::tlc_exit_status(
                                dive_model::Ec::TlcLiveFormulaTautology.code(),
                            )
                        } else {
                            temporal_evaluation(e).map_or(exit::INTERNAL, |error| {
                                dive_runtime::tlc_exit_status(error.ec().code())
                            })
                        }
                    } else {
                        exit::EVALUATION
                    }
                }
                _ => exit::UNSUPPORTED,
            },
            Phase::Checked(r) => {
                let v = &r.verdict;
                match v {
                    Verdict::Unsupported { .. } | Verdict::ResourceLimit { .. } => {
                        exit::UNSUPPORTED
                    }
                    Verdict::Stopped(_) => exit::STOPPED,
                    Verdict::InternalError { .. } | Verdict::BudgetMeasurement { .. } => {
                        exit::INTERNAL
                    }
                    _ if tlc => v.tlc().map_or(exit::INTERNAL, |c| c.exit),
                    Verdict::Success => exit::SUCCESS,
                    Verdict::InvariantViolated { .. }
                    | Verdict::PropertyViolatedInitially { .. }
                    | Verdict::ActionPropertyViolated { .. }
                    | Verdict::PostconditionFalse { .. } => exit::VIOLATION,
                    Verdict::Deadlock => exit::DEADLOCK,
                    Verdict::AssumptionFalse { .. }
                    | Verdict::EvaluationError {
                        site: dive_runtime::ErrorSite::Assumption,
                        ..
                    } => exit::ASSUMPTION,
                    Verdict::ModelError { .. } => exit::REJECTED,
                    Verdict::EvaluationError { .. } | Verdict::NotCompletelySpecified { .. } => {
                        exit::EVALUATION
                    }
                    _ => exit::INTERNAL,
                }
            }
        }
    }

    fn profile_name(&self) -> &'static str {
        match self.profile {
            Profile::Tlc
                if self.opts.eval.action_composition == dive_eval::ActionComposition::Tla
                    || self.checkpoint_request.as_ref().is_some_and(|r| {
                        r.counters == dive_runtime::checkpoint::Counters::Retain
                    })
                    // TLC has no time limit. A memory ceiling is TLC's
                    // `-Xmx` counterpart, a host resource.
                    || self.budget_sources.0 == "explicit"
                    || self.opts.max_states.is_some() || self.opts.max_depth.is_some()
                    || self.opts.symmetry_liveness != dive_model::SymmetryLiveness::Unreduced =>
            {
                "tlc+overrides"
            }
            Profile::Tlc => "tlc",
            Profile::Dive => "dive",
        }
    }

    fn profile_for_exit_convention(&self, convention: ExitConvention) -> &'static str {
        if self.profile == Profile::Tlc && convention == ExitConvention::Native {
            "tlc+overrides"
        } else {
            self.profile_name()
        }
    }

    /// Reports an explicitly selected physical status and its convention.
    ///
    /// The underlying evaluator settings and deciding class are unchanged.
    /// Native statuses with TLC evaluation are labeled `tlc+overrides`.
    /// [`Self::to_json`] retains its historical API document.
    #[must_use]
    pub fn to_json_with_exit_convention(&self, convention: ExitConvention) -> Value {
        let mut document = self.to_json();
        document["exit_code"] = json!(self.exit_code_for(convention));
        document["options"]["exit_codes"] = json!(convention.as_str());
        document["options"]["semantic_profile"] = json!(if self.profile == Profile::Tlc {
            "tlc"
        } else {
            "dive"
        });
        document["options"]["profile"] = json!(self.profile_for_exit_convention(convention));
        document
    }

    /// Human output with the resolved physical status and compatibility label.
    /// [`Self::render_human`] retains its historical API output.
    #[must_use]
    pub fn render_human_with_exit_convention(&self, convention: ExitConvention) -> String {
        use std::fmt::Write as _;
        let mut output = self.render_human_profile(self.profile_for_exit_convention(convention));
        let _ = writeln!(
            output,
            "Exit codes: {} (process status {})",
            convention.as_str(),
            self.exit_code_for(convention)
        );
        output
    }

    /// TLC warns about reduction on a liveness check (EC 2279). Explain
    /// the risk and what this run did about it, also on a temporal stop.
    fn symmetry_warning(&self) -> Option<&'static str> {
        let symmetry = self.symmetry_liveness()?;
        (self.opts.eval.warnings && symmetry.unreduced()).then_some(
            "Declaring symmetry during liveness checking is dangerous. Symmetry reduction can hide violations. This check is configured to use the full state space.",
        )
    }

    fn symmetry_liveness(&self) -> Option<&dive_model::SymmetryLivenessResolution> {
        match &self.phase {
            Phase::Checked(result) => result.symmetry_liveness.as_ref(),
            Phase::Temporal(report) => report.symmetry_liveness(),
            Phase::TemporalError(failure) => failure.symmetry_liveness(),
            _ => None,
        }
    }

    fn analysis_configuration(&self) -> crate::temporal::Configuration {
        match &self.phase {
            Phase::Temporal(report) => report.configuration(),
            Phase::TemporalError(failure) => failure.configuration(),
            _ => None,
        }
        .unwrap_or(self.temporal_configuration)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one resolved options document retains option sources and storage policies"
    )]
    fn options_json(&self) -> Value {
        let o = &self.opts;
        let e = &o.eval;
        let int = match e.ctx.int_mode {
            dive_value::IntMode::Tlc => "tlc",
            dive_value::IntMode::Big => "big",
        };
        let order = match e.ctx.order {
            dive_value::ValueOrder::Tlc => "tlc",
            dive_value::ValueOrder::Canonical => "canonical",
        };
        let explore = match e.exploration {
            dive_eval::ExplorationOrder::Tlc => "tlc",
            dive_eval::ExplorationOrder::Value => "value",
        };
        let comparisons = match e.comparisons {
            dive_eval::Comparisons::Tlc => "tlc",
            dive_eval::Comparisons::Tla => "tla",
        };
        let fingerprint = (o.store == StoreMode::Fingerprint).then(|| {
            json!({
                "polynomial_index": o.fp_index,
                "polynomial_source": if self.fp_given { "flag" } else if self.checkpoint_request.as_ref().is_some_and(|r| r.action == dive_runtime::checkpoint::Action::Recover) { "checkpoint" } else if self.profile == Profile::Tlc { "random" } else { "default" },
                "scheme": if o.tlc_fingerprints { "tlc" } else { "dive" },
            })
        });
        let mut options = json!({
            "profile": self.profile_name(),
            "symmetry_liveness": o.symmetry_liveness.as_str(),
            "symmetry_liveness_source": if self.symmetry_liveness_explicit { "explicit" } else { "profile-default" },
            "int": int,
            "choose_order": order,
            "explore_order": explore,
            "comparisons": comparisons,
            "warnings": e.warnings,
            "allow_io": e.host_access.names(),
            "action_composition": match e.action_composition {
                dive_eval::ActionComposition::Off => "off",
                dive_eval::ActionComposition::Tlc => "tlc",
                dive_eval::ActionComposition::Tla => "tla",
            },
            "store": o.store.name(),
            "fingerprint": fingerprint,
            "seed": o.seed,
            "seed_source": if self.seed_given { "flag" } else if self.checkpoint_request.as_ref().is_some_and(|r| r.action == dive_runtime::checkpoint::Action::Recover) { "checkpoint" } else { "fresh" },
            "java_time": if self.java_time_source == "flag" { o.java_time } else { self.recorded_java_time },
            "java_time_source": self.java_time_source,
            "deadlock_flag": o.no_deadlock,
            "workers": self.workers_json(),
            "candidate_memory_bytes_per_worker": o.candidate_memory_bytes,
            "store_compact_trigger_bytes": o.store_compact_bytes,
            "candidate_record_bytes_limit": o.candidate_memory_bytes.map(|_| dive_store::spill::MAX_RECORD_BYTES),
            "frontier_memory_bytes_per_queue": o.frontier_memory_bytes,
            "frontier_record_bytes_limit": o.frontier_memory_bytes.map(|_| dive_store::spill::MAX_RECORD_BYTES),
            "frontier_codec_nodes_per_value_limit": o.frontier_memory_bytes.filter(|_| self.core.is_none()).map(|_| dive_value::codec::FRONTIER_MAX_NODES),
            "predecessor_memory_bytes": o.predecessor_memory_bytes,
            "predecessor_path_steps_limit": o.predecessor_memory_bytes.map(|_| dive_store::predecessor::MAX_PATH_STEPS),
            "budget": {
                "time_limit_ms": o.budget.time.map(|t| u64::try_from(t.as_millis()).unwrap_or(u64::MAX)),
                "time_limit_source": self.budget_sources.0,
                "max_memory_bytes": o.budget.memory,
                "max_memory_source": self.budget_sources.1,
                "max_memory_requested_source": self.memory_requested_source,
                "max_states": o.max_states,
                "max_depth": o.max_depth,
                "scope": "the check after loading: evaluator-backed fresh model binding after structural configuration/evaluator construction, safety search, graph capture, temporal analysis and fresh native temporal-candidate validation including its rebinding, and producer ASSUME using existing amortized loop checkpoints; structural binding, independent validation ASSUME, post-binding symmetry preparation, serialization, quiet value/bulk/native units, deferred providers retained by other evaluators and diagnostic reconstruction after a deciding event are not interrupted; legacy TLC/session and standalone validation are not controlled; memory of the whole process",
            },
        });
        if self.composition_requested == Some(dive_eval::ActionComposition::Tlc)
            && e.action_composition != dive_eval::ActionComposition::Tlc
        {
            options["action_composition_requested"] = json!("tlc");
        }
        if let Some(disk) = &o.seen_disk {
            options["seen_disk"] = json!({"entries_limit": disk.limits.entries, "key_bytes_limit": disk.limits.key_bytes, "probe_steps_limit": disk.limits.probe_steps, "summary_pairs_limit": disk.limits.summary_pairs, "directory": disk.directory, "execution": "inline-fallback", "resident_key_collection_bytes": 0, "total_memory_budget": false});
            if disk.partitioned {
                options["seen_disk"] = json!({"entries_limit":disk.limits.entries, "directory":disk.directory, "execution":"partitioned-ordered", "query_window_limit":dive_store::seen::sorted::WINDOW, "total_memory_budget":false});
            }
        }
        if self.temporal_schema() {
            options["lncheck"] = json!(self.temporal_result().map_or_else(
                || if let Phase::TemporalError(failure) = &self.phase {
                    if failure.periodic().is_some() {
                        "deterministic"
                    } else {
                        "final"
                    }
                } else {
                    "final"
                },
                crate::temporal::Report::lncheck
            ));
            if self.temporal_mode == TemporalMode::PeriodicAll {
                options["periodic_properties"] = json!("all");
            }
            options["lasso"] = json!("short");
            options["temporal_bounds"] = temporal_limits_json(self.analysis_configuration());
            options["tlc_exact_temporal"] = json!(false);
        }
        if let Some(request) = &self.checkpoint_request {
            options["checkpoint"] = json!({
                "path": request.path,
                "action": match request.action { dive_runtime::checkpoint::Action::Recover => "recover", dive_runtime::checkpoint::Action::PauseAfterLevels(_) => "pause" },
                "pause_after_levels": match request.action { dive_runtime::checkpoint::Action::PauseAfterLevels(n) => Some(n), dive_runtime::checkpoint::Action::Recover => None },
                "counters": request.counters,
                "max_payload_bytes": dive_runtime::checkpoint::MAX_PAYLOAD_BYTES,
                "max_states": dive_runtime::checkpoint::MAX_STATES,
                // Core has no separate state-image limit, also when the run
                // stops before Core starts (a parse error, say).
                "max_state_bytes": Value::Null,
                "backend": "core",
                "archive_bounds_scope": "archive admission only; ordinary search, Store, codec workspaces and process memory are separate",
                "max_level": dive_runtime::checkpoint::MAX_LEVEL,
                "max_counter": dive_runtime::checkpoint::MAX_COUNTER,
                "trusted_local_archive": true,
                "independent_certificate": false,
                "parallel_recovery": true,
            });
        }
        options
    }

    /// The workers requested and used: `{ requested, used, sequential,
    /// reason, chaos }`. These, with the timings, are the only fields of the
    /// document that may differ between worker counts.
    fn workers_json(&self) -> Value {
        if let Phase::TemporalError(failure) = &self.phase {
            return match failure.workers(self.workers_requested) {
                Some(w) => json!({
                    "requested": w.requested, "used": w.used,
                    "sequential": w.sequential, "reason": w.reason,
                    "chaos": self.opts.chaos,
                }),
                None => json!({
                    "requested": self.workers_requested, "used": null,
                    "sequential": null, "reason": "execution evidence unavailable",
                    "chaos": self.opts.chaos,
                }),
            };
        }
        let w = self
            .result()
            .map(|r| r.workers.clone())
            .or_else(|| {
                self.temporal_result()
                    .and_then(temporal_evidence)
                    .map(|c| c.workers)
            })
            .unwrap_or_else(|| dive_runtime::Workers {
                requested: self.workers_requested,
                used: 0,
                sequential: false,
                reason: Some("no search ran".to_owned()),
            });
        json!({
            "requested": w.requested,
            "used": w.used,
            "sequential": w.sequential,
            "reason": w.reason,
            "chaos": self.opts.chaos,
        })
    }

    /// The workers used, for the human header.
    fn workers_used(&self) -> String {
        match &self.phase {
            Phase::Checked(r) => r.workers.used.to_string(),
            Phase::Temporal(r) => temporal_evidence(r)
                .map_or(0, |c| c.workers.used)
                .to_string(),
            Phase::TemporalError(failure) => failure
                .workers(self.workers_requested)
                .map_or_else(|| "unknown".into(), |w| w.used.to_string()),
            _ => "0".into(),
        }
    }

    /// The JSON document (schema [`CHECK_SCHEMA_VERSION`]). `check_kind` names
    /// the safety or temporal request/report family; it does not assert that
    /// checking ran or that capture completed. Final/short safety failures
    /// retain the temporal family and their actual execution evidence:
    ///
    /// ```text
    /// { "schema_version": 5, "command": "check", "file", "config",
    ///   "verdict": "success" | "invariant-violation" | "property-violation"
    ///            | "action-property-violation" | "deadlock" | "assumption-failure"
    ///            | "postcondition-failure" | "assertion-failure" | "overflow"
    ///            | "evaluation-error" | "incomplete-state" | "model-error"
    ///            | "rejected" | "unsupported" | "resource-limit" | "stopped"
    ///            | "internal-error",
    ///   "property": string | null, "message": string | null,
    ///   "error_site": string | null,
    ///   "cause": { "code", "name", "location": string | null },   (only for an evaluation error or a failed Assert)
    ///   "tlc": { "code", "name", "exit_status", "reported", "verified" } | null,
    ///   "statistics": { "generated", "distinct", "left_on_queue", "depth",
    ///                   "initial_generated", "reported_by_tlc" } | null,
    ///   "counterexample": { "length", "ending": "finite",
    ///                       "states": [ { "index", "label", "action",
    ///                                     "values": { var: TLC JSON }, "text" } ],
    ///                       "trace": dive-trace document | null,
    ///                       "validation": "valid" | "invalid" | "undecided" | null,
    ///                       "validation_reason": string } | null,   (unless valid)
    ///   "diagnostic_witness": { "trace": native-v2 named cause document }, // optional
    ///   "collision": { "store", "scheme", "optimistic", "actual", "assumption" } | null,
    ///   "output": [ string ], "warnings": [ { "code", "message" } ],
    ///   "diagnostics": [ ... ], "notes": [ string ],
    ///   "initial_property_error": { "property": string | null, "fairness": string | null,
    ///                "cause": { "code", "name", "location" } },   (only beside another result)
    ///   "unevaluated_properties": [ { "property": string,
    ///                "cause": { "code", "name", "location" } | null } ],   (only beside a violated temporal property)
    ///   "stopped": { "resource": "time" | "memory" | "states" | "depth", "limit", "observed", "elapsed_ms",
    ///                "unit": "ms" | "bytes" | "states" | "levels", "phase", "hint" }   (only when stopped),
    ///   "options": { "profile", "int", "choose_order", "explore_order",
    ///                "comparisons", "warnings", "store", "fingerprint",
    ///                "seed", "seed_source", "java_time", "java_time_source", "deadlock_flag",
    ///                "budget": { "time_limit_ms", "time_limit_source",
    ///                            "max_memory_bytes", "max_memory_source", "max_states", "max_depth", "scope" },
    ///                "workers": { "requested", "used", "sequential", "reason",
    ///                             "chaos" } },
    ///   "elapsed_ms" }
    /// ```
    ///
    /// `tlc` is how TLC classifies the result: `code` decides TLC's exit
    /// status, and `reported` is the code of the error message TLC prints
    /// first (an invariant that fails to evaluate is reported as
    /// `TLC_INVARIANT_EVALUATION_FAILED`, for example); `verified: false`
    /// means dive does not yet reproduce TLC's error class at that site and
    /// does not claim it. `reported_by_tlc` is false where TLC prints no statistics
    /// (a stop while generating initial states). Explicit final-only schema 5
    /// also declares the schedule/selection, fixed entry/work bounds and actual
    /// failure stage. Periodic traces include all configured property names and
    /// a stuttering ending or one-based lasso target; independent replay precedes
    /// any private-certified temporal violation.
    #[must_use]
    #[allow(clippy::too_many_lines, reason = "one document")]
    pub fn to_json(&self) -> Value {
        let mut doc = json!({
            "schema_version": CHECK_SCHEMA_VERSION,
            "check_kind": if self.temporal_schema() { "temporal" } else { "safety" },
            "command": "check",
            "file": self.file,
            "config": self.config,
            "verdict": self.verdict(),
            "property": Value::Null,
            "message": Value::Null,
            "error_site": Value::Null,
            "tlc": Value::Null,
            "statistics": Value::Null,
            "counterexample": Value::Null,
            "collision": Value::Null,
            "frontier_storage": Value::Null,
            "output": [],
            "warnings": [],
            "diagnostics": [],
            "notes": [],
            "options": self.options_json(),
            "symmetry_liveness": self.symmetry_liveness().map(symmetry_liveness_json),
            "elapsed_ms": 0,
        });
        if let Some(inputs) = &self.opts.inputs {
            doc["external_inputs"] = crate::host_inputs::inputs_json(&inputs.recorded());
        }
        if let Phase::Checked(result) = &self.phase
            && let Some(symmetry) = &result.symmetry_use
        {
            doc["symmetry_use"] = json!({
                "declared": symmetry.declared,
                "effective": if symmetry.unreduced.is_some() { "unreduced" } else { "reduced" },
                "reason": symmetry.unreduced,
            });
        }
        if let Some(reason) = &self.view_liveness {
            doc["view_liveness"] = json!({"effective": "concrete", "uncertified": reason});
        }
        let samples = self.memory_samples.unwrap_or_default();
        doc["resources"] = json!({"memory": {
            "metric": if cfg!(target_os = "linux") { "rss+swap" } else if cfg!(target_os = "macos") { "rss" } else { "unavailable" },
            "status": if self.opts.budget.memory.is_none() { if self.budget_sources.1 == "unavailable" { "unavailable" } else { "disabled" } } else if samples.unavailable.is_some() { "unavailable" } else if self.memory_samples.is_some() { "sampled" } else { "not-started" },
            "samples": samples.count, "observed_max_bytes": samples.maximum,
            "initial_sampled": samples.initial, "final_sampled": samples.final_sample,
            "unavailable_at": samples.unavailable.map(dive_runtime::budget::SamplePoint::name),
            "scope": "sampled process memory, not an allocation-time hard cap or a measurement of the true peak; excursions between observations are possible"
        }});
        match &self.phase {
            Phase::BudgetStopped(stopped) => {
                doc["message"] = json!(stopped.to_string());
                doc["stopped"] = stopped_json(stopped);
                doc["elapsed_ms"] = json!(stopped.elapsed_ms);
                doc["resources"]["checking_started"] = json!(false);
                if self.temporal_schema() {
                    doc["execution"] = json!({"stage": "check-startup", "capture_completed": false, "started": false});
                }
            }
            Phase::SpecRejected(a) => {
                doc["diagnostics"] = a.to_json()["diagnostics"].clone();
                // TLC reports every spec SANY rejects, in its parse or its
                // semantic phase, as `TLC_PARSING_FAILED` (3002), exit 150.
                // Verified against captured runs of the pinned TLC: harness
                // fixtures `ParseError` and `SemanticError`, and the goldens
                // of the probes `M1Syntax` (a syntax error) and `M2Undefined`
                // (an undefined name) in `conformance/corpus/probes/`. Like
                // every other verdict's class, it is reported in both
                // profiles.
                doc["tlc"] = json!({"code": 3002, "name": "TLC_PARSING_FAILED", "exit_status": 150, "verified": true});
            }
            Phase::ConfigRejected(c) => {
                // Under `--compat=tlc`, TLC's class of the first error
                // (`config_tlc_class`); the default reader can reject what
                // TLC reads (D-052), so it claims none.
                doc["diagnostics"] = c.to_json()["diagnostics"].clone();
                if let Some(class) = self.config_tlc_class() {
                    doc["tlc"] = json!({
                        "code": class.code,
                        "name": class.name,
                        "exit_status": class.exit_code,
                        "verified": true,
                    });
                }
            }
            Phase::Unlowered(why) => doc["message"] = Value::from(why.as_str()),
            Phase::Temporal(r) => {
                temporal_json(&mut doc, r, self.opts.tlc_fingerprints);
                let violation = matches!(
                    r.outcome(),
                    crate::temporal::Outcome::NativeViolation(_)
                        | crate::temporal::Outcome::NativePrefixViolation(_)
                );
                let bad_prefix =
                    matches!(r.outcome(), crate::temporal::Outcome::NativeBadPrefix(_));
                doc["execution"]["exhausted"] =
                    json!(!bad_prefix && r.periodic().is_none_or(|checks| checks.exhausted));
                doc["tlc"] = if bad_prefix {
                    json!({"code":2116,"name":"TLC_TEMPORAL_PROPERTY_VIOLATED","exit_status":12,"verified":true})
                } else if violation {
                    json!({"code":2116,"name":"TLC_TEMPORAL_PROPERTY_VIOLATED","exit_status":13,"verified":true})
                } else {
                    json!({"code":2193,"name":"TLC_SUCCESS","exit_status":0,"verified":true})
                };
            }
            Phase::TemporalError(e) => {
                if let Some(progress) = e.validation_progress() {
                    doc["resources"]["validation"] = json!({
                        "checks_passed": progress.checks_passed,
                        "state": progress.state,
                        "check": progress.check.map(dive_trace::Check::name),
                    });
                }
                doc["message"] = json!(e.to_string());
                doc["diagnostics"] = json!([crate::diagnostics::temporal_failure(e)]);
                doc["execution"] =
                    json!({"stage": e.stage().name(), "capture_completed": e.capture_completed()});
                if e.stage() == crate::temporal::Stage::Binding
                    && e.exploration().is_none()
                    && !matches!(e.error(), crate::temporal::Error::Binding(_))
                {
                    doc["resources"]["checking_started"] = json!(false);
                }
                if let Some(checks) = e.periodic() {
                    doc["periodic"] = periodic_json(checks);
                }
                doc["elapsed_ms"] =
                    json!(u64::try_from(e.elapsed().as_millis()).unwrap_or(u64::MAX));
                if let crate::temporal::Error::Binding(failure) = e.error()
                    && let Some(class) = Verdict::from(&failure.error).tlc()
                {
                    doc["tlc"] = json!({
                        "code": class.code,
                        "name": class.name,
                        "exit_status": class.exit,
                        "reported": class.reported,
                        "verified": class.verified,
                    });
                } else if temporal_startup_tautology(e) {
                    let class = dive_model::Ec::TlcLiveFormulaTautology;
                    doc["tlc"] = json!({
                        "code": class.code(), "name": class.name(),
                        "reported": class.code(), "verified": true,
                        "exit_status": dive_runtime::tlc_exit_status(class.code()),
                    });
                } else if let Some(error) = temporal_evaluation(e) {
                    let code = error.ec().code();
                    doc["tlc"] = json!({
                        "code": code,
                        "name": error.ec().name(),
                        "exit_status": dive_runtime::tlc_exit_status(code),
                        "verified": if e.capture_row_error().is_some() { true } else if temporal_action_evaluation(e).is_some() {
                            error.ec() == dive_eval::Ec::General && !error.is_eval_exception()
                        } else { error.ec() == dive_eval::Ec::ExpectedValue },
                    });
                }
                if temporal_failure_kind(e) == "evaluation-error" {
                    let tautology = dive_model::Ec::TlcLiveFormulaTautology;
                    let (code, name) = temporal_evaluation(e).map_or(
                        (tautology.code(), tautology.name()),
                        |error| {
                            let code = error.ec().code();
                            (code, dive_runtime::eval_code_name(code))
                        },
                    );
                    doc["cause"] = json!({"code": code, "name": name, "location": self.temporal_error_position});
                }
                if temporal_action_evaluation(e).is_some() {
                    doc["error_site"] = json!("temporal-action");
                }
                if let crate::temporal::Error::Analysis(
                    dive_liveness::analyze::AnalysisError::Stopped(stopped),
                ) = e.error()
                {
                    doc["stopped"] = stopped_json(stopped);
                }
                if let Some(capture) = e.exploration() {
                    temporal_evidence_json(&mut doc, capture, self.opts.tlc_fingerprints);
                    doc["notes"] = json!([
                        "Temporal checking failed; capture_completed records whether these actual exploration statistics describe completion. No temporal verdict was produced."
                    ]);
                } else {
                    doc["warnings"] = json!(
                        e.binding_output()
                            .iter()
                            .filter_map(|m| {
                                if let dive_model::Message::Warning { code, message } = m {
                                    Some(json!({"code": code.code(), "message": message}))
                                } else {
                                    None
                                }
                            })
                            .collect::<Vec<_>>()
                    );
                    doc["output"] = json!(
                        e.binding_output()
                            .iter()
                            .filter_map(|m| match m {
                                dive_model::Message::Print(text) => Some(text.clone()),
                                dive_model::Message::Warning { .. } => None,
                            })
                            .collect::<Vec<_>>()
                    );
                }
                if let Some((error, document, _)) = e.capture_row_error() {
                    doc["message"] = json!(error.to_string());
                    doc["error_site"] =
                        json!(if e.state_evaluation().is_some_and(|state| state.site()
                            == dive_liveness::analyze::StateEvaluationSite::CaptureSourceRow)
                        {
                            "temporal-source-row"
                        } else {
                            "temporal-state-row"
                        });
                    doc["tlc"]["reported"] = json!(error.ec().code());
                    doc["statistics"]["reported_by_tlc"] = json!(true);
                    doc["counterexample"] = json!({
                        "length": document.states.len(), "ending": "finite",
                        "states": document.states.iter().enumerate().map(|(i, values)| json!({"index":i+1,"label": if i==0 {Some("<Initial predicate>")} else {None},"action":null,"values":values,"text":null})).collect::<Vec<_>>(),
                        "trace": document.to_json(), "validation": "valid",
                    });
                    doc["notes"] = json!([
                        "The finite behavior and first ordered temporal demand error were independently reconstructed and validated on a fresh source-bound runtime. No BFS counters, lasso or violated-property claim is certified by endpoint validation."
                    ]);
                }
                if let Some(hint) = &self.temporal_error_hint {
                    if let Some(notes) = doc["notes"].as_array_mut() {
                        notes.push(json!(hint));
                    } else {
                        doc["notes"] = json!([hint]);
                    }
                }
            }
            Phase::Checked(r) => {
                if let Some(storage) = &r.seen {
                    let facts = |s: dive_store::seen::Stats| json!({ "physical_entries": s.physical_entries, "expected_disk_bytes": s.disk_bytes, "resident_key_collection_bytes": s.resident_key_bytes, "poisoned": s.poisoned, "cleanup_completed": s.cleanup_completed });
                    doc["seen_storage"] = json!({
                        "mode": "fallible-disk", "admitted_keys": storage.admitted_keys,
                        "scope": "seen-key/offset collections only; supplied keys, state values, frontiers, predecessors, candidates, traces, graphs, OS page cache and native archives are outside these bounds",
                        "before_cleanup": storage.before_cleanup.map(facts), "after_cleanup": storage.after_cleanup.map(facts),
                        "first_failure": storage.first_failure.as_ref().map(|failure| json!({"phase": failure.phase.name(), "operation": failure.error.operation.name(), "code": failure.error.code(), "message": failure.error.message, "cleanup_failure": failure.error.cleanup_failure, "generated": failure.generated, "predecessor": failure.predecessor, "successor_ordinal": failure.successor_ordinal})),
                        "deciding_event_before_failure": storage.deciding_event_before_failure.as_ref().map(dive_runtime::Verdict::kind),
                        "replay": storage.replay.as_ref().map(|r| json!({"original_error": r.original_error.kind(), "predecessor": r.predecessor, "stopped_successor_ordinal": r.stopped_successor_ordinal, "generated": r.generated, "admitted_keys": r.admitted_keys, "queued": r.queued, "unproved_print_output": r.unproved_print_output, "halted_by": r.halted_by.as_ref().map(dive_runtime::Verdict::kind)})),
                        "crash_durable": false, "checkpoint_import_supported": false,
                        "checkpoint_key_reconstitution": self.core.is_some() && self.checkpoint_request.is_some(),
                    });
                    let event = storage.deciding_event_before_failure.as_ref();
                    if let Some(property) = event.and_then(Verdict::property) {
                        doc["seen_storage"]["deciding_property_before_failure"] = json!(property);
                    }
                    if let Some(gap) = storage.audited_fingerprint_gap {
                        doc["seen_storage"]["native_fingerprint_min_gap"] = json!(gap);
                    }
                }
                doc["frontier_storage"] = json!({
                    "mode": match (r.frontier.memory_bytes_per_queue, self.opts.independent_frontier) {
                        (None, _) => "memory-reference",
                        (Some(_), true) => "independent-chunks",
                        (Some(_), false) => "encoded-spill",
                    },
                    "scope": if self.opts.independent_frontier {
                        "encoded disk queues only. Partial chunk roots, decoded pairs, codec scratch, file cache and other search memory are outside this count"
                    } else if self.core.is_some() && r.frontier.memory_bytes_per_queue.is_some() {
                        "encoded current and next frontier capacities observed at queue operations only; retained live Store, decoded chunks, seen sets, candidates, arenas, traces, allocator workspace and native archives are not measured or bounded"
                    } else { "encoded current and next frontier queues only; legacy value-frontier heap, candidates, seen sets, traces, graphs and native archive work are not measured or bounded" },
                    "memory_bytes_per_queue": r.frontier.memory_bytes_per_queue,
                    "max_record_bytes": r.frontier.max_record_bytes,
                    "max_codec_nodes_per_value": r.frontier.memory_bytes_per_queue.filter(|_| self.core.is_none()).map(|_| dive_value::codec::FRONTIER_MAX_NODES),
                    "peak_retained_bytes": r.frontier.peak_retained_bytes,
                    "retained_bytes": r.frontier.retained_bytes,
                    "committed_spill_bytes": r.frontier.spilled_bytes,
                    "write_accounting_complete": r.frontier.failures.is_empty(),
                    "failures": r.frontier.failures,
                    "search_event_before_storage_failure": r.frontier.deciding_event_before_failure,
                });
                if let Some(property) = &r.frontier.deciding_property_before_failure {
                    doc["frontier_storage"]["search_property_before_storage_failure"] =
                        json!(property);
                }
                if self.opts.predecessor_memory_bytes.is_some() {
                    let p = &r.predecessor;
                    doc["predecessor_storage"] = json!({
                        "scope": "predecessor-record-capacity-only",
                        "retained_bytes_before_cleanup": p.storage.retained_bytes,
                        "peak_retained_bytes": p.storage.peak_retained_bytes,
                        "confirmed_write_bytes": p.storage.written_bytes,
                        "committed_records": p.storage.records,
                        "spilled": p.storage.spilled,
                        "write_accounting_complete": p.failures.is_empty(),
                        "cleanup_completed": p.cleanup_completed,
                        "failures": p.failures,
                        "deciding_event_before_failure": p.deciding_event_before_failure,
                        "excludes": ["seen-set", "frontiers", "candidate-vectors", "graphs", "reconstructed-paths", "decoded-states", "allocator-workspace", "native-archive-work"]
                    });
                    if let Some(property) = &p.deciding_property_before_failure {
                        doc["predecessor_storage"]["deciding_property_before_failure"] =
                            json!(property);
                    }
                }
                let ctx = self.opts.eval.ctx;
                let v = &r.verdict;
                doc["property"] = v.property().map_or(Value::Null, Value::from);
                doc["message"] = match v {
                    Verdict::AssumptionFalse { message, .. }
                    | Verdict::EvaluationError { message, .. }
                    | Verdict::ModelError { message, .. }
                    | Verdict::PostconditionFalse { message, .. }
                    | Verdict::NotCompletelySpecified { message, .. }
                    | Verdict::ResourceLimit { message }
                    | Verdict::InternalError { message } => Value::from(message.as_str()),
                    Verdict::Unsupported { feature } => Value::from(feature.as_str()),
                    Verdict::Stopped(stopped) => Value::from(stopped.to_string()),
                    Verdict::BudgetMeasurement { error } => Value::from(error.to_string()),
                    _ => Value::Null,
                };
                if let Verdict::BudgetMeasurement { error } = v {
                    doc["diagnostics"] = json!([{"code": dive_runtime::budget::MEASUREMENT_FAILURE_CODE, "message": error.to_string(), "cause": error.to_string(), "span": null, "help": crate::diagnostics::explain(dive_runtime::budget::MEASUREMENT_FAILURE_CODE).map(|entry| entry.remediation)}]);
                }
                if let Verdict::Stopped(stopped) = v {
                    doc["stopped"] = stopped_json(stopped);
                }
                if let Verdict::EvaluationError { site, cause, .. } = v {
                    doc["error_site"] = Value::from(site.name());
                    doc["cause"] = json!({
                        "code": cause.ec().code(),
                        "name": dive_runtime::eval_code_name(cause.ec().code()),
                        "location": r.error_position,
                    });
                }
                if let Some(c) = v.tlc() {
                    doc["tlc"] = json!({
                        "code": c.code,
                        "name": c.name,
                        "exit_status": c.exit,
                        "reported": c.reported,
                        "verified": c.verified,
                    });
                }
                if let Some(s) = &r.stats {
                    doc["statistics"] = json!({
                        "generated": s.generated,
                        "distinct": s.distinct,
                        "left_on_queue": s.left_on_queue,
                        "depth": s.depth,
                        "initial_generated": s.initial_generated,
                        // A stop's statistics are progress, not TLC's report.
                        "reported_by_tlc": r.tlc_prints_stats
                            && !matches!(r.verdict, Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. }),
                    });
                }
                if let Some(cx) = &r.counterexample {
                    let states: Vec<Value> = cx
                        .states
                        .iter()
                        .enumerate()
                        .map(|(i, s)| {
                            let values: serde_json::Map<String, Value> = r
                                .tlc_var_order
                                .iter()
                                .filter_map(|&k| {
                                    let name = r.var_names.get(k)?.clone();
                                    let v = s.values.get(k)?;
                                    let j = dive_value::json::to_tlc_json_exact(v, ctx)
                                        .ok()
                                        .and_then(|t| serde_json::from_str(&t).ok())
                                        .unwrap_or(Value::Null);
                                    Some((name, j))
                                })
                                .collect();
                            json!({
                                "index": i + 1,
                                "label": s.label,
                                "action": s.action,
                                "values": values,
                                "text": dive_runtime::format_trace_state(r, s, ctx),
                            })
                        })
                        .collect();
                    // A refuted trace names the ending the search claimed,
                    // which the verdict no longer does.
                    let transported = if let Some(
                        replay::Replay::Contradicted { trace, .. }
                        | replay::Replay::Broken { trace, .. },
                    ) = &self.replay
                    {
                        Ok(trace.clone())
                    } else {
                        trace_doc(r, &cx.states, ctx, self.endpoints())
                    };
                    doc["counterexample"] = json!({
                        "length": states.len(),
                        "ending": "finite",
                        "states": states,
                        "trace": transported.unwrap_or(Value::Null),
                        "validation": self.replay.as_ref().map(replay::Replay::name),
                    });
                    if let Some(reason) = self.replay.as_ref().and_then(replay::Replay::reason) {
                        doc["counterexample"]["validation_reason"] = Value::from(reason);
                    }
                }
                if let Some(witness) = &self.initial_temporal_witness {
                    doc["error_witness"] = witness.clone();
                } else if let Some(witness) = &r.diagnostic_witness {
                    let transported = trace_doc(r, witness.states(), ctx, Endpoints::default());
                    doc["diagnostic_witness"] =
                        json!({"trace": transported.unwrap_or(Value::Null)});
                }
                if matches!(
                    r.verdict,
                    Verdict::NotCompletelySpecified { initial: true, .. }
                ) && let Some(endpoint) = &self.partial_terminal_endpoint
                {
                    let witness = dive_trace::TraceDoc {
                        variables: r.var_names.clone(),
                        states: Vec::new(),
                        labels: Vec::new(),
                        ending: Some(dive_trace::Ending::PartialInit {
                            endpoint: endpoint.clone(),
                        }),
                        length: Some(1),
                        source: dive_trace::Source::Dive,
                        properties: Vec::new(),
                        occurrence: None,
                        concrete_closure: false,
                        shift: None,
                        trace_number: None,
                        view_closure: false,
                        unevaluated: Vec::new(),
                        simulation: false,
                        witnesses: Vec::new(),
                        draws: Vec::new(),
                        startup_draws: Vec::new(),
                        ending_draws: Vec::new(),
                        run: None,
                        java_time: None,
                    };
                    doc["error_witness"] = witness.to_json();
                }
                if let Some(c) = &r.collision {
                    doc["collision"] = json!({
                        "store": "fingerprint",
                        "scheme": if r.tlc_fingerprints { "tlc" } else { "dive" },
                        "optimistic": c.optimistic,
                        "actual": c.actual,
                        "assumption": "fingerprints behave as random 64-bit values (TLC's assumption too)",
                    });
                }
                doc["output"] = json!(r.output);
                doc["warnings"] = r
                    .warnings
                    .iter()
                    .map(|(c, m)| json!({"code": c, "message": m}))
                    .collect();
                doc["notes"] = json!(r.notes);
                if let Some(error) = &r.initial_property_error {
                    doc["initial_property_error"] = initial_property_error_json(error);
                }
                doc["elapsed_ms"] = json!(u64::try_from(r.elapsed.as_millis()).unwrap_or(u64::MAX));
            }
        }
        if self.checkpoint_request.is_some() {
            doc["checkpoint"] = json!(self.checkpoint_receipt);
        }
        let measurement_failure = match &self.phase {
            Phase::Checked(result) => matches!(result.verdict, Verdict::BudgetMeasurement { .. }),
            Phase::TemporalError(failure) => {
                matches!(
                    failure.error(),
                    crate::temporal::Error::Analysis(
                        dive_liveness::analyze::AnalysisError::BudgetMeasurement(_)
                    )
                ) || matches!(failure.error(), crate::temporal::Error::Analysis(dive_liveness::analyze::AnalysisError::Exploration(result)) if matches!(result.verdict, Verdict::BudgetMeasurement { .. }))
            }
            _ => false,
        };
        if (self.verdict() == "stopped" || measurement_failure) && doc["statistics"].is_object() {
            doc["statistics"]["exhaustive"] = json!(false);
        }
        if let Some(core) = &self.core {
            doc["engine"] = json!("core");
            doc["core"] = json!({"disabled": core.opts, "metrics": core.metrics});
            if self.multiworker_temporal_request() {
                doc["core"]["temporal_workers"] = json!({
                    "width_applies_to": "source-expansion",
                    "serial_phases": ["initial-states", "ordered-commit", "temporal-analysis", "trace-validation"],
                    "reason": TEMPORAL_SERIAL_REASON,
                });
            }
            if !core.sample.is_null() {
                doc["core"]["sample"] = core.sample.clone();
            }
        }
        // A temporal check that fell back to the concrete graph closed its
        // loop on concrete state equality, which the validator then checks
        // under the configuration's VIEW as without it (D-058).
        if self.view_liveness.is_some()
            && let Some(trace) = doc
                .pointer_mut("/counterexample/trace")
                .and_then(Value::as_object_mut)
        {
            trace.insert("closure".to_owned(), json!("concrete"));
        }
        // Every exported trace document records the run's JavaTime, so the
        // independent validator replays it without `--java-time` (D-054).
        if let Some(time) = self.recorded_java_time {
            for pointer in [
                "/counterexample/trace",
                "/diagnostic_witness/trace",
                "/error_witness",
            ] {
                if let Some(trace) = doc.pointer_mut(pointer).and_then(Value::as_object_mut) {
                    trace.insert("java_time".to_owned(), json!(time));
                }
            }
        }
        if let Some(message) = self.symmetry_warning()
            && let Some(warnings) = doc["warnings"].as_array_mut()
        {
            warnings.push(json!({"code": 2279, "message": message}));
        }
        doc
    }

    /// The TLC-style text report (see `dive_runtime::render_human`), preceded
    /// by the run's options and the `Print` output.
    #[must_use]
    pub fn render_human(&self) -> String {
        self.render_human_profile(self.profile_name())
    }

    #[allow(clippy::too_many_lines, reason = "one complete human check report")]
    fn render_human_profile(&self, profile: &str) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        let o = &self.opts;
        let fp = if o.store == StoreMode::Fingerprint {
            format!(" (fp {})", o.fp_index)
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "dive check {}: profile {}, store {}{fp}, seed {}, {} worker(s) requested, {} used",
            self.file,
            profile,
            o.store.name(),
            o.seed,
            self.workers_requested,
            self.workers_used()
        );
        if let Some(time) = self.recorded_java_time {
            let _ = writeln!(
                out,
                "JavaTime {time} for the whole run (replay with --java-time {time})."
            );
        }
        if self.multiworker_temporal_request() {
            out.push_str("Worker width applies to source expansion. Initial states, ordered commits, temporal analysis and trace validation each use one thread when run.\n");
            let _ = writeln!(out, "Reason: {TEMPORAL_SERIAL_REASON}.");
        }
        if !o.eval.host_access.is_empty() {
            let _ = writeln!(
                out,
                "External inputs: explicit {} grants; recorded source-binding values are assumptions.",
                o.eval.host_access.names().join(",")
            );
        }
        // As in the JSON report, binder warnings precede the symmetry warning.
        let symmetry_warning = self
            .symmetry_warning()
            .map_or_else(String::new, |text| format!("Warning: {text}\n"));
        if let Some(symmetry) = self.symmetry_liveness()
            && symmetry.unreduced()
        {
            let _ = writeln!(
                out,
                "Declared SYMMETRY {}; whole-run policy unreduced (no symmetry reduction); actual progress follows.",
                symmetry.declared().unwrap_or_default()
            );
        }
        if let Phase::Checked(r) = &self.phase
            && let Some(why) = &r.workers.reason
        {
            let _ = writeln!(out, "{why}");
        }
        if let Some(request) = &self.checkpoint_request {
            let _ = writeln!(
                out,
                "native checkpoint: {}; trusted local archive, not an independent certificate",
                match request.action {
                    dive_runtime::checkpoint::Action::PauseAfterLevels(n) =>
                        format!("pause after {n} levels"),
                    dive_runtime::checkpoint::Action::Recover => "recover".to_owned(),
                }
            );
            if let Some(receipt) = &self.checkpoint_receipt {
                let _ = writeln!(
                    out,
                    "{}: {} discoveries, {} queued, next level{}",
                    receipt.status, receipt.discovered, receipt.queued, receipt.next_level
                );
            }
        }
        match &self.phase {
            Phase::BudgetStopped(stopped) => {
                let _ = writeln!(out, "{stopped}; no verdict produced");
            }
            Phase::SpecRejected(a) => out.push_str(&a.render_human()),
            Phase::ConfigRejected(c) => out.push_str(&c.render_human()),
            Phase::Unlowered(why) => {
                let _ = writeln!(out, "unsupported: {why}; no verdict produced");
            }
            Phase::Temporal(r) => {
                out.push_str(&temporal_human(r, &symmetry_warning, o.eval.ctx));
            }
            Phase::TemporalError(e) => {
                let kind = temporal_failure_kind(e);
                let headline = format!("{kind}: {e}; no verdict produced");
                let _ = writeln!(out, "{headline}");
                if let Some(position) = &self.temporal_error_position
                    && kind == "evaluation-error"
                    && !headline.contains(position)
                {
                    let _ = writeln!(out, "The error occurred at {position}.");
                }
                if let Some(hint) = &self.temporal_error_hint {
                    let _ = writeln!(out, "{hint}");
                }
                let _ = writeln!(out, "Execution stage: {}", e.stage().name());
                if let Some(explanation) = crate::diagnostics::explain(e.error().code()) {
                    let _ = writeln!(out, "Help: {}", explanation.remediation);
                }
                if let Some(capture) = e.exploration() {
                    for (_, warning) in &capture.warnings {
                        let _ = writeln!(out, "Warning: {warning}");
                    }
                    for line in &capture.output {
                        let _ = writeln!(out, "{line}");
                    }
                    let stats = &capture.stats;
                    let completion = match e.capture_completed() {
                        Some(true) => "completed",
                        Some(false) => "incomplete",
                        None => "completion unknown",
                    };
                    let _ = writeln!(
                        out,
                        "Capture {completion}: {} generated, {} distinct, depth {}; no temporal verdict.",
                        stats.generated, stats.distinct, stats.depth
                    );
                } else if !matches!(e.error(), crate::temporal::Error::Binding(_)) {
                    for message in e.binding_output() {
                        match message {
                            dive_model::Message::Print(text) => {
                                let _ = writeln!(out, "{text}");
                            }
                            dive_model::Message::Warning { message, .. } => {
                                let _ = writeln!(out, "Warning: {message}");
                            }
                        }
                    }
                }
                out.push_str(&symmetry_warning);
                if let Some(result) = e.capture_row_result()
                    && let Some(path) = &result.counterexample
                {
                    let _ = writeln!(out, "Error: The behavior up to this point is:");
                    out.push_str(&dive_runtime::render_behavior(
                        result,
                        &path.states,
                        o.eval.ctx,
                    ));
                }
            }
            Phase::Checked(r) => {
                for (_, w) in &r.warnings {
                    let _ = writeln!(out, "Warning: {w}");
                }
                out.push_str(&symmetry_warning);
                for line in &r.output {
                    let _ = writeln!(out, "{line}");
                }
                out.push_str(&dive_runtime::render_human(r, o.eval.ctx));
            }
        }
        out
    }
}

/// The source descriptors of a reported error, each for one trace ending.
#[derive(Clone, Copy, Default)]
struct Endpoints<'a> {
    next: Option<&'a dive_trace::NextStateEndpoint>,
    partial: Option<&'a dive_trace::PartialNextEndpoint>,
    candidate: Option<&'a dive_trace::CandidateStateEndpoint>,
    view: Option<&'a dive_trace::ViewSourceEndpoint>,
    /// Takes precedence: it is set only when it is the claim the validator
    /// confirms.
    error: Option<&'a dive_trace::ErrorEndpoint>,
}

/// The counterexample in `dive-trace`'s format, the
/// document the independent validator reads: `dive
/// validate-trace` and the conformance harness take it from
/// `counterexample.trace`. `null` when a value has no JSON form or the
/// verdict has no ending the format names.
fn trace_doc(
    r: &dive_runtime::CheckResult,
    recorded: &[dive_runtime::TraceState],
    ctx: dive_value::Ctx,
    endpoints: Endpoints<'_>,
) -> Result<Value, String> {
    let mut doc = trace_header(r, recorded.len(), ctx, endpoints)?;
    let partial = matches!(doc.ending, Some(dive_trace::Ending::PartialNext { .. }));
    for (i, s) in recorded.iter().enumerate() {
        if s.partial.is_some() {
            if i + 1 != recorded.len() || !partial {
                return Err("partial bindings must be a separate final terminal descriptor".into());
            }
            continue;
        }
        let state = trace_state(r, i, s, ctx)?;
        doc.states.push(state.values);
        doc.draws.push(state.draws);
        doc.labels.push(state.label);
    }
    if doc.draws.iter().all(Vec::is_empty) {
        doc.draws.clear();
    }
    Ok(doc.to_json())
}

/// State `index` of a counterexample in the form [`trace_doc`] records.
fn trace_state(
    r: &dive_runtime::CheckResult,
    index: usize,
    s: &dive_runtime::TraceState,
    ctx: dive_value::Ctx,
) -> Result<dive_trace::stream::Streamed, String> {
    let mut values = serde_json::Map::new();
    for (k, name) in r.var_names.iter().enumerate() {
        let Some(v) = s.values.get(k) else {
            return Err("counterexample has an unassigned variable".into());
        };
        values.insert(name.clone(), dive_trace::value_json::to_json(v, ctx)?);
    }
    let action = s.action.as_ref().filter(|_| index != 0);
    Ok(dive_trace::stream::Streamed {
        values,
        label: action.map(|name| dive_trace::Label {
            name: name.clone(),
            location: Some(s.label.clone()),
        }),
        witnesses: Vec::new(),
        draws: s
            .draws
            .iter()
            .map(|v| dive_trace::value_json::to_json(v, ctx))
            .collect::<Result<Vec<_>, _>>()?,
    })
}

/// [`trace_doc`]'s document without its states: its ending, its length and
/// the names of its variables.
#[allow(
    clippy::too_many_lines,
    reason = "one document literal for every checking ending"
)]
fn trace_header(
    r: &dive_runtime::CheckResult,
    length: usize,
    ctx: dive_value::Ctx,
    endpoints: Endpoints<'_>,
) -> Result<dive_trace::TraceDoc, String> {
    use dive_runtime::Verdict as V;
    use dive_trace::Ending;
    let Endpoints {
        next: next_endpoint,
        partial: partial_endpoint,
        candidate: candidate_endpoint,
        view: view_endpoint,
        error: error_endpoint,
    } = endpoints;
    let claim = r
        .counterexample
        .as_ref()
        .and_then(|word| word.violates.as_ref());
    let ending = match &r.verdict {
        V::EvaluationError {
            site: dive_runtime::ErrorSite::InitialTemporal,
            ..
        } if claim.is_some() => match claim.ok_or("missing violated predicate")? {
            first if first.invariant => Ending::Invariant(first.name.clone()),
            first => Ending::Property(first.name.clone()),
        },
        V::InvariantViolated { property, .. } => Ending::Invariant(property.clone()),
        V::PropertyViolatedInitially { property } | V::ActionPropertyViolated { property } => {
            Ending::Property(property.clone())
        }
        V::Deadlock => Ending::Deadlock,
        V::NotCompletelySpecified { initial: false, .. } if partial_endpoint.is_some() => {
            Ending::PartialNext {
                endpoint: partial_endpoint
                    .cloned()
                    .ok_or("missing partial Next source")?,
            }
        }
        // A named word preserves its original cause. The independent reader
        // must separately prove the initial2147/2102 diagnostic relationship;
        // the successor2111 relationship retains its existing checks. A
        // successor word names its invariant whether or not the deciding class
        // is verified: the word's claim is the original cause, which
        // `certify_invariant` checks before the report is published.
        V::EvaluationError {
            site: dive_runtime::ErrorSite::Invariant,
            code,
            reported,
            verified,
            invariant: Some(name),
            cause,
            ..
        } if (*verified && *reported == 2102 && *code == 2147)
            || (*reported == 2111
                && (matches!(*code, 2111 | 2103) || *code == cause.ec().code())) =>
        {
            Ending::InvariantError {
                name: name.clone(),
                ec: cause.ec().name().to_owned(),
            }
        }
        V::EvaluationError { cause, .. } if error_endpoint.is_some() => Ending::EvaluationError {
            ec: cause.ec().name().to_owned(),
            endpoint: error_endpoint.cloned().ok_or("missing error source")?,
        },
        V::EvaluationError {
            site: dive_runtime::ErrorSite::Next,
            cause,
            ..
        } if next_endpoint.is_some() => Ending::NextStateError {
            ec: cause.ec().name().to_owned(),
            endpoint: next_endpoint.cloned().ok_or("missing Next error source")?,
        },
        V::EvaluationError { cause, .. } if view_endpoint.is_some() => Ending::ViewSourceError {
            ec: cause.ec().name().to_owned(),
            endpoint: view_endpoint.cloned().ok_or("missing VIEW source")?,
        },
        V::EvaluationError { cause, .. } if candidate_endpoint.is_some() => {
            Ending::CandidateStateError {
                ec: cause.ec().name().to_owned(),
                endpoint: candidate_endpoint
                    .cloned()
                    .ok_or("missing candidate source")?,
            }
        }
        V::EvaluationError { cause, .. } => {
            if cause.ec() == dive_eval::Ec::AssertFailed {
                Ending::Assertion
            } else {
                Ending::Error {
                    ec: Some(cause.ec().name().to_owned()),
                }
            }
        }
        _ => return Err("verdict has no supported trace ending".into()),
    };
    let ending_draws = match (&ending, &r.counterexample) {
        (Ending::Deadlock, Some(counterexample)) => counterexample
            .ending_draws
            .iter()
            .map(|action| {
                action
                    .iter()
                    .map(|v| dive_trace::value_json::to_json(v, ctx))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?,
        _ => Vec::new(),
    };
    Ok(dive_trace::TraceDoc {
        variables: r.var_names.clone(),
        states: Vec::new(),
        labels: Vec::new(),
        occurrence: r.occurrence.filter(|_| {
            matches!(
                ending,
                Ending::Invariant(_) | Ending::Property(_) | Ending::InvariantError { .. }
            )
        }),
        ending: Some(ending),
        length: Some(length),
        source: dive_trace::Source::Dive,
        properties: Vec::new(),
        concrete_closure: false,
        shift: None,
        trace_number: None,
        view_closure: false,
        unevaluated: Vec::new(),
        simulation: false,
        witnesses: Vec::new(),
        draws: Vec::new(),
        startup_draws: Vec::new(),
        ending_draws,
        run: None,
        java_time: None,
    })
}

/// The `stopped` block of a run its budget stopped.
pub(crate) fn stopped_json(stopped: &dive_runtime::budget::Stopped) -> Value {
    json!({
        "resource": stopped.resource.name(),
        "limit": stopped.limit,
        "observed": stopped.observed,
        "elapsed_ms": stopped.elapsed_ms,
        "unit": stopped.resource.unit(),
        "phase": stopped.phase.name(),
        "hint": stopped.hint(),
    })
}

fn temporal_planning_evaluation(error: &crate::temporal::Error) -> Option<&dive_eval::EvalError> {
    match error {
        crate::temporal::Error::Analysis(dive_liveness::analyze::AnalysisError::Planning(
            dive_liveness::plan::PlanningError::Evaluation { error, .. },
        )) => Some(error),
        _ => None,
    }
}

fn temporal_action_evaluation(failure: &crate::temporal::Failure) -> Option<&dive_eval::EvalError> {
    let action = failure.action_evaluation()?;
    // TLC combines negated claims before simplification; this backend still
    // analyzes them separately. Do not invent a verified error for an action
    // that a different property could eliminate from the combined formula.
    let cause = action.core_cause()?;
    (action.properties() == 1
        && action.direct_operand()
        && cause.class() == dive_eval::ErrorClass::Eval
        && cause.ec() == dive_eval::Ec::General
        && !cause.is_eval_exception())
    .then_some(cause)
}

fn temporal_evaluation(failure: &crate::temporal::Failure) -> Option<&dive_eval::EvalError> {
    failure
        .capture_row_error()
        .map(|(cause, _, _)| cause)
        .or_else(|| temporal_action_evaluation(failure))
        .or_else(|| temporal_planning_evaluation(failure.error()))
}

fn temporal_startup_tautology(failure: &crate::temporal::Failure) -> bool {
    match failure.error() {
        crate::temporal::Error::Analysis(
            dive_liveness::analyze::AnalysisError::StartupTautology { .. },
        ) => true,
        // An empty bounded `\A` property is TLC's same start-up tautology,
        // found while the binder splits the property (#1789).
        crate::temporal::Error::Binding(failure) => {
            failure.error.code() == Some(dive_model::Ec::TlcLiveFormulaTautology.code())
        }
        _ => false,
    }
}

pub(crate) fn temporal_failure_kind(failure: &crate::temporal::Failure) -> &'static str {
    use crate::temporal::Error;
    use dive_liveness::analyze::AnalysisError;
    use dive_liveness::formula::FormulaError;
    use dive_liveness::plan::PlanningError;
    use dive_liveness::product::ProductError;
    if matches!(failure.error(), Error::Analysis(AnalysisError::Stopped(_))) {
        return "stopped";
    }
    if temporal_startup_tautology(failure) || failure.capture_row_error().is_some() {
        return "evaluation-error";
    }
    if failure.is_bug() {
        return "internal-error";
    }
    if let Some(action) = failure.action_evaluation() {
        return match action.cause().class() {
            dive_eval::ErrorClass::Eval if temporal_action_evaluation(failure).is_some() => {
                "evaluation-error"
            }
            dive_eval::ErrorClass::Eval | dive_eval::ErrorClass::Unsupported => "unsupported",
            dive_eval::ErrorClass::ResourceLimit => "resource-limit",
            dive_eval::ErrorClass::Bug | dive_eval::ErrorClass::Interrupted => "internal-error",
        };
    }
    match failure.error() {
        Error::Analysis(AnalysisError::Exploration(result))
            if matches!(result.verdict, Verdict::BudgetMeasurement { .. }) =>
        {
            "internal-error"
        }
        Error::Analysis(AnalysisError::Planning(PlanningError::Evaluation { .. })) => {
            "evaluation-error"
        }
        Error::NativeValidation { report, .. }
        | Error::Validation { report, .. }
        | Error::PrefixValidation { report, .. }
        | Error::EndpointValidation { report }
            if matches!(report.validation, dive_trace::Validation::Invalid(_)) =>
        {
            "internal-error"
        }
        Error::Thread(_)
        | Error::Document(_)
        | Error::Analysis(
            AnalysisError::Inconsistent(_)
            | AnalysisError::CaptureThread(_)
            | AnalysisError::BudgetStartup(_)
            | AnalysisError::BudgetMeasurement(_)
            | AnalysisError::Tableau(FormulaError::Reference(_))
            | AnalysisError::Planning(PlanningError::Formula {
                error: FormulaError::Reference(_),
                ..
            }),
        ) => "internal-error",
        Error::Binding(f) => match f.error.kind {
            dive_model::ErrorKind::Bug => "internal-error",
            dive_model::ErrorKind::Tlc(_) | dive_model::ErrorKind::Eval { .. } => "model-error",
            dive_model::ErrorKind::Unsupported { .. } => "unsupported",
        },
        Error::ValidationResource(_)
        | Error::Analysis(
            AnalysisError::Product(ProductError::Limit(_))
            | AnalysisError::Limit(_)
            | AnalysisError::Tableau(FormulaError::Limit(_))
            | AnalysisError::Planning(PlanningError::Formula {
                error: FormulaError::Limit(_),
                ..
            }),
        ) => "resource-limit",
        _ => "unsupported",
    }
}

fn temporal_native_complete(
    report: &crate::temporal::Report,
) -> Option<&dive_runtime::capture::CompleteEvidence> {
    match report.outcome() {
        crate::temporal::Outcome::NativeHolds(evidence) => Some(evidence),
        crate::temporal::Outcome::NativeViolation(word) => Some(word.evidence()),
        _ => None,
    }
}

fn producer_facts(
    result: &CheckResult,
    stats: dive_runtime::Stats,
) -> dive_liveness::analyze::ExplorationEvidence {
    dive_liveness::analyze::ExplorationEvidence {
        stats,
        workers: result.workers.clone(),
        collision: result.collision.clone(),
        output: result.output.clone(),
        warnings: result.warnings.clone(),
    }
}

fn temporal_evidence(
    report: &crate::temporal::Report,
) -> Option<dive_liveness::analyze::ExplorationEvidence> {
    if let Some(complete) = temporal_native_complete(report) {
        return Some(producer_facts(complete.safety_result(), complete.stats()));
    }
    match report.outcome() {
        crate::temporal::Outcome::NativePrefixViolation(word) => Some(producer_facts(
            word.evidence().safety_result(),
            word.evidence().stats(),
        )),
        crate::temporal::Outcome::NativeBadPrefix(prefix) => {
            Some(producer_facts(prefix.safety_result(), prefix.stats()))
        }
        _ => None,
    }
}

/// The store of the exploration behind a temporal report.
fn temporal_store(report: &crate::temporal::Report) -> Option<dive_store::StoreMode> {
    if let Some(complete) = temporal_native_complete(report) {
        return Some(complete.safety_result().store);
    }
    match report.outcome() {
        crate::temporal::Outcome::NativePrefixViolation(word) => {
            Some(word.evidence().safety_result().store)
        }
        crate::temporal::Outcome::NativeBadPrefix(prefix) => Some(prefix.safety_result().store),
        _ => None,
    }
}

fn temporal_word(report: &crate::temporal::Report) -> Option<(&str, &dive_trace::TraceDoc, usize)> {
    match report.outcome() {
        crate::temporal::Outcome::NativeViolation(word) => Some((
            &word.word().target_property,
            word.document(),
            word.word().back_to,
        )),
        crate::temporal::Outcome::NativePrefixViolation(word) => Some((
            &word.word().target_property,
            word.document(),
            word.word().back_to,
        )),
        crate::temporal::Outcome::NativeHolds(_)
        | crate::temporal::Outcome::NativeBadPrefix(_)
        | crate::temporal::Outcome::Safety(_) => None,
    }
}

fn periodic_json(checks: dive_liveness::analyze::periodic::Checks) -> Value {
    json!({"min_states": checks.schedule.min_states,
        "growth_factor": checks.schedule.growth_factor,
        "prefix_checks": checks.prefixes, "last_level": checks.last_level, "last_size": checks.last_size,
        "exhausted": checks.exhausted, "final_check": checks.final_check,
        "bounds_scope": "capture cumulative; label and product per property per check; no total-run work or byte cap"})
}

/// Why a multi-worker temporal check on Core runs its serial phases on one
/// thread: `core.temporal_workers.reason` and the human header.
const TEMPORAL_SERIAL_REASON: &str = "one thread evaluates Init and commits graph rows in discovery order, so every width gives the one-worker graph; temporal analysis and trace validation are single-threaded";

const TEMPORAL_NOTE: &str = "Bounded short-lasso analysis: TLC-exact lasso selection and periodic timing are not claimed. Only independently validated periodic counterexamples are returned; prefix statistics describe the actual committed boundary.";

fn temporal_evidence_json(
    doc: &mut Value,
    capture: &dive_liveness::analyze::ExplorationEvidence,
    tlc_fingerprints: bool,
) {
    let s = &capture.stats;
    doc["statistics"] = json!({
        "generated": s.generated, "distinct": s.distinct,
        "left_on_queue": s.left_on_queue, "depth": s.depth,
        "initial_generated": s.initial_generated, "reported_by_tlc": false,
    });
    doc["output"] = json!(capture.output);
    doc["warnings"] = json!(
        capture
            .warnings
            .iter()
            .map(|(code, message)| { json!({"code": code, "message": message}) })
            .collect::<Vec<_>>()
    );
    if let Some(collision) = &capture.collision {
        doc["collision"] = json!({
            "store": "fingerprint", "scheme": if tlc_fingerprints {"tlc"} else {"dive"},
            "optimistic": collision.optimistic, "actual": collision.actual,
            "assumption": "fingerprints behave as random 64-bit values (TLC's assumption too)",
        });
    }
}

/// A property without an answer beside a violated one, with TLC's code and the
/// position of its error when it is one of the specification.
pub(crate) fn unevaluated_json(property: &str, cause: Option<&(u32, String)>) -> Value {
    json!({
        "property": property,
        "cause": cause.map(|(code, location)| json!({
            "code": code,
            "name": dive_runtime::eval_code_name(*code),
            "location": location,
        })),
    })
}

/// A property or a fairness condition without a value on an initial state,
/// which the report's notes describe.
fn initial_property_error_json(error: &dive_runtime::InitialPropertyError) -> Value {
    json!({
        "property": error.property,
        "fairness": error.fairness,
        "cause": {
            "code": error.code,
            "name": dive_runtime::eval_code_name(error.code),
            "location": error.location,
        },
    })
}

fn temporal_json(doc: &mut Value, report: &crate::temporal::Report, tlc_fingerprints: bool) {
    let Some(evidence) = temporal_evidence(report) else {
        doc["verdict"] = json!("internal-error");
        doc["message"] = json!("safety stop was not routed through the safety report");
        return;
    };
    let complete = temporal_native_complete(report).is_some();
    doc["execution"] = json!({"stage": if complete {"complete"} else {"prefix"}, "capture_completed": complete, "exhausted": complete});
    if let crate::temporal::Outcome::NativeBadPrefix(prefix) = report.outcome() {
        doc["execution"]["stage"] = json!("capture");
        let document = prefix.document();
        doc["property"] = json!(prefix.property());
        doc["properties"] = json!([prefix.property()]);
        doc["counterexample"] = json!({
            "length": document.states.len(), "ending": "bad-prefix", "back_to": null,
            "states": document.states.iter().enumerate().map(|(i,s)| json!({"index":i+1,"label":null,"action":null,"values":s})).collect::<Vec<_>>(),
            "trace": document.to_json(), "validation": "valid",
        });
    }
    if let crate::temporal::Outcome::NativePrefixViolation(word) = report.outcome() {
        doc["execution"]["level"] = json!(word.evidence().level());
    }
    if let Some(checks) = report.periodic() {
        doc["periodic"] = periodic_json(checks);
    }
    temporal_evidence_json(doc, &evidence, tlc_fingerprints);
    let mut notes = vec![TEMPORAL_NOTE];
    if let Some(error) = report.initial_property_error() {
        notes.push(&error.note);
        doc["initial_property_error"] = initial_property_error_json(error);
    }
    if !report.unevaluated().is_empty() {
        notes.extend(report.unevaluated().iter().map(|open| open.note.as_str()));
        doc["unevaluated_properties"] = report
            .unevaluated()
            .iter()
            .map(|open| unevaluated_json(&open.property, open.cause.as_ref()))
            .collect();
    }
    notes.extend(report.missing_part());
    doc["notes"] = json!(notes);
    doc["elapsed_ms"] = json!(u64::try_from(report.elapsed().as_millis()).unwrap_or(u64::MAX));
    if let Some((_, document, back_to)) = temporal_word(report) {
        doc["property"] = json!(crate::behavior::property_names(&document.properties));
        doc["properties"] = json!(document.properties);
        // A loop closing on the VIEW lists its closing successor last,
        // outside the loop ([`dive_trace::TraceDoc::view_closure`]).
        let (positions, closing) = if document.view_closure {
            document
                .states
                .split_last()
                .map_or((&document.states[..], None), |(c, rest)| (rest, Some(c)))
        } else {
            (&document.states[..], None)
        };
        doc["counterexample"] = json!({
            "length": positions.len(), "ending": "lasso", "back_to": back_to + 1,
            "states": positions.iter().enumerate().map(|(i,s)| json!({"index":i+1,"label":null,"action":null,"values":s})).collect::<Vec<_>>(),
            "trace": document.to_json(), "validation": "valid",
        });
        if let Some(closing) = closing {
            doc["counterexample"]["closing"] = json!({"values": closing, "view_of": back_to + 1});
        }
    }
}

/// The states of a liveness counterexample, or nothing for another outcome.
fn lasso_text(report: &crate::temporal::Report, ctx: dive_value::Ctx) -> String {
    let lasso = |result: &CheckResult,
                 word: &dive_liveness::analyze::periodic::external::NativeWord,
                 steps: &[crate::behavior::Step]| {
        crate::behavior::lasso(
            result,
            &word.states,
            steps,
            word.back_to,
            word.view_closing.as_ref(),
            ctx,
        )
    };
    match report.outcome() {
        crate::temporal::Outcome::NativeViolation(found) => lasso(
            found.evidence().safety_result(),
            found.word(),
            found.steps(),
        ),
        crate::temporal::Outcome::NativePrefixViolation(found) => lasso(
            found.evidence().safety_result(),
            found.word(),
            found.steps(),
        ),
        _ => String::new(),
    }
}

fn temporal_human(
    report: &crate::temporal::Report,
    symmetry_warning: &str,
    ctx: dive_value::Ctx,
) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let Some(complete) = temporal_evidence(report) else {
        return "internal-error: unrouted temporal safety stop; no verdict produced\n".to_owned();
    };
    for (_, warning) in &complete.warnings {
        let _ = writeln!(out, "Warning: {warning}");
    }
    out.push_str(symmetry_warning);
    for line in &complete.output {
        let _ = writeln!(out, "{line}");
    }
    if let Some(reason) = &complete.workers.reason {
        let _ = writeln!(out, "{reason}");
    }
    if matches!(report.outcome(), crate::temporal::Outcome::NativeHolds(_)) {
        let _ = writeln!(
            out,
            "Complete final temporal analysis: no error has been found."
        );
    } else if let Some((_, document, _)) = temporal_word(report) {
        let _ = writeln!(
            out,
            "{}",
            crate::behavior::temporal_headline(&document.properties)
        );
        let _ = writeln!(out, "Independently validated counterexample:");
        out.push_str(&lasso_text(report, ctx));
    } else if let crate::temporal::Outcome::NativeBadPrefix(prefix) = report.outcome() {
        let _ = writeln!(out, "Temporal property {} was violated.", prefix.property());
        let _ = writeln!(
            out,
            "Independently validated finite counterexample; every extension violates the property:"
        );
        out.push_str(&crate::behavior::finite(
            prefix.safety_result(),
            prefix.states(),
            prefix.steps(),
            ctx,
        ));
    }
    if let Some(checks) = report.periodic() {
        let _ = writeln!(
            out,
            "Deterministic liveness: {} prefix checks, final check {}, exhausted {}.",
            checks.prefixes, checks.final_check, checks.exhausted
        );
    }
    let s = &complete.stats;
    let _ = writeln!(
        out,
        "{} states generated, {} distinct states, depth {}.",
        s.generated, s.distinct, s.depth
    );
    // The store, not the absence of collision figures, decides the claim:
    // Core computes no collision probability for temporal runs (ADR 0158).
    match (temporal_store(report), &complete.collision) {
        (Some(dive_store::StoreMode::Exact), _) => {
            let _ = writeln!(out, "Exact full-state storage.");
        }
        (_, Some(c)) => {
            let _ = writeln!(
                out,
                "Fingerprint collision probability (random 64-bit assumption): optimistic {}, actual {}.",
                c.optimistic,
                c.actual.as_deref().unwrap_or("not reported")
            );
        }
        (_, None) => {
            let _ = writeln!(
                out,
                "Fingerprint storage (64-bit); collision probability not computed."
            );
        }
    }
    let _ = writeln!(out, "{TEMPORAL_NOTE}");
    if let Some(error) = report.initial_property_error() {
        let _ = writeln!(out, "note: {}", error.note);
    }
    for open in report.unevaluated() {
        let _ = writeln!(out, "note: {}", open.note);
    }
    if let Some(note) = report.missing_part() {
        let _ = writeln!(out, "note: {note}");
    }
    out
}

pub(crate) fn temporal_limits_json(configuration: crate::temporal::Configuration) -> Value {
    use dive_liveness::analyze::GraphLabelPolicy;
    use dive_liveness::product::AcceptancePolicy;
    let limits = configuration.limits;
    let graph_labels = match configuration.graph_labels {
        GraphLabelPolicy::Cells(cells) => json!({"kind": "cells", "cells": cells}),
        GraphLabelPolicy::NoCellLimit => json!({"kind": "run-budgets"}),
    };
    let (acceptance, bytes, work) = match configuration.acceptance {
        AcceptancePolicy::Cells => (
            json!({"kind": "cells", "cells": limits.product.acceptance_cells}),
            None,
            None,
        ),
        AcceptancePolicy::Buffers { bytes, work } => (
            json!({"kind": "buffers", "bytes": bytes, "materialization_work": work}),
            Some(bytes),
            Some(work),
        ),
    };
    json!({
        "kind": "entry-work-counts-and-acceptance-buffers", "states": limits.capture.states,
        "edges": limits.capture.edges, "generated": limits.capture.generated,
        "successors_per_unit": limits.capture.successors_per_unit,
        "max_expansion_units": dive_runtime::capture::MAX_EXPANSION_UNITS,
        "properties": limits.properties,
        "cell_limits": {
            "graph_labels": graph_labels,
            "attribution_rows": {"kind": "cells", "cells": limits.atom_cells},
            "word_truth": {"kind": "cells", "cells": limits.atom_cells},
        },
        "formula_nodes": limits.formula.formula_nodes,
        "tableau_nodes": limits.formula.tableau_nodes,
        "formula_steps": limits.formula.expansion_steps,
        "product_vertices": limits.product.vertices,
        "product_edges": limits.product.edges,
        "acceptance_buffer_bytes": bytes,
        "acceptance_materialization_work": work,
        "acceptance_policy": acceptance,
        "total_memory_budget": false,
        "product_steps": limits.product.steps,
    })
}

#[cfg(test)]
#[allow(clippy::expect_used, clippy::panic, reason = "test assertions")]
mod evidence_controls {
    use super::*;

    /// A Core report for `source` and `cfg` under `--compat=tlc`, from files
    /// in a fresh directory.
    fn core_check(source: &str, cfg: &str, req: CheckRequest) -> CheckReport {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let directory = std::env::temp_dir().join(format!(
            "dive-evidence-controls-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&directory).expect("directory");
        let file = directory.join("M.tla");
        std::fs::write(&file, source).expect("module");
        std::fs::write(file.with_extension("cfg"), cfg).expect("configuration");
        let report = check_file_in(
            &CheckRequest {
                file,
                compat_tlc: true,
                seed: Some(0),
                workers: Some(1),
                ..req
            },
            None,
            FileMode::Ordinary,
            None,
            InitialStates::All,
        )
        .expect("report");
        let _ = std::fs::remove_dir_all(&directory);
        report
    }

    #[test]
    fn terminal_sampling_preserves_completed_progress_without_a_proof() {
        let source = "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\nP == []<>(x \\/ ~x)\n====\n";
        for finished in [
            Err(dive_runtime::budget::MeasurementError::unavailable(
                dive_runtime::budget::SamplePoint::Final,
            )),
            Ok(Some(dive_runtime::budget::Exhausted {
                resource: dive_runtime::budget::Resource::Memory,
                limit: 100,
                observed: 101,
                elapsed_ms: 2,
            })),
        ] {
            let mut report = core_check(
                source,
                "INIT Init\nNEXT Next\nPROPERTY P\n",
                CheckRequest::default(),
            );
            assert_eq!(report.verdict(), "success", "{}", report.to_json());
            report.finish_budget(finished, Duration::from_millis(2));
            let json = report.to_json();
            assert_eq!(json["execution"]["stage"], "finalization", "{json}");
            assert_eq!(json["execution"]["capture_completed"], true);
            assert_eq!(json["statistics"]["distinct"], 2);
            assert_eq!(json["statistics"]["generated"], 3);
            assert_eq!(json["statistics"]["depth"], 2);
            assert_eq!(json["statistics"]["exhaustive"], false);
            assert!(json["tlc"].is_null());
            assert!(json["counterexample"].is_null());
            if finished.is_err() {
                assert_eq!(json["verdict"], "internal-error");
                assert_eq!(
                    json["diagnostics"][0]["code"],
                    dive_runtime::budget::MEASUREMENT_FAILURE_CODE
                );
                assert!(json["stopped"].is_null());
            } else {
                assert_eq!(json["verdict"], "stopped");
                assert_eq!(json["stopped"]["phase"], "finalization");
                assert_eq!(json["stopped"]["observed"], 101);
            }
        }
    }

    #[test]
    fn a_safety_measurement_error_has_actionable_help_without_an_invented_span() {
        let mut report = core_check(
            "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
            "INIT Init\nNEXT Next\n",
            CheckRequest::default(),
        );
        assert_eq!(report.verdict(), "success", "{}", report.to_json());
        report.finish_budget(
            Err(dive_runtime::budget::MeasurementError::unavailable(
                dive_runtime::budget::SamplePoint::Final,
            )),
            Duration::from_millis(2),
        );
        let json = report.to_json();
        assert_eq!(json["verdict"], "internal-error");
        assert_eq!(
            json["diagnostics"][0]["code"],
            dive_runtime::budget::MEASUREMENT_FAILURE_CODE
        );
        assert_eq!(json["diagnostics"][0]["cause"], json["message"]);
        assert!(
            json["diagnostics"][0]["help"]
                .as_str()
                .is_some_and(|help| help.contains("--max-memory=none"))
        );
        assert!(json["diagnostics"][0]["span"].is_null());
        assert_eq!(json["statistics"]["exhaustive"], false);
        assert_eq!(report.exit_code(), exit::INTERNAL);
        assert!(json["tlc"].is_null());
        assert!(json["stopped"].is_null());
        assert!(json["counterexample"].is_null());
    }

    #[test]
    fn default_ceiling_resolution_failure_is_distinct_and_never_unlimited() {
        use dive_runtime::budget::{MeasurementKind, SamplePoint};
        let error = resolve_memory(BudgetSetting::Default, || None).expect_err("RAM unknown");
        assert_eq!(error.kind, MeasurementKind::DefaultCeiling);
        assert_eq!(error.point, SamplePoint::Initial);
        assert!(resolve_memory(BudgetSetting::Default, || Some(0)).is_err());
        assert_eq!(
            resolve_memory(BudgetSetting::Explicit(1), || None),
            Ok((Some(1), "explicit"))
        );
        assert_eq!(
            resolve_memory(BudgetSetting::Unlimited, || None),
            Ok((None, "none"))
        );
    }
}

#[cfg(test)]
mod binding_report_controls;
#[cfg(test)]
mod storage_report_tests;

// Explanatory bound metadata only. It never supplies execution or proof facts.
fn symmetry_liveness_json(resolution: &dive_model::SymmetryLivenessResolution) -> Value {
    json!({
        "declared": resolution.declared(),
        "requested": resolution.requested().as_str(),
        "genuine_temporal": resolution.genuine_temporal(),
        "effective": resolution.effective(),
        "scope": if resolution.unreduced() { Some("whole-run") } else { None },
    })
}

#[cfg(test)]
#[allow(
    clippy::expect_used,
    reason = "finite configuration serialization assertions"
)]
mod product_vertex_report_controls {
    use super::*;

    #[test]
    fn actual_scalar_is_reported_without_changing_other_owner_settings() {
        let file = crate::temporal::file_configuration();
        assert_eq!(file.limits.product.vertices, usize::MAX);
        let mut legacy = file;
        legacy.limits = dive_liveness::analyze::Limits::default();
        assert_eq!(legacy.limits.product.vertices, 1_000_000);
        for vertices in [0, 1, 2, 1_000_000, usize::MAX] {
            let mut configured = legacy;
            configured.limits.product.vertices = vertices;
            let actual = temporal_limits_json(configured);
            assert_eq!(actual["product_vertices"], json!(vertices));
            let mut expected = temporal_limits_json(file);
            expected["product_vertices"] = json!(vertices);
            assert_eq!(actual, expected, "only the vertex scalar differs");
        }
    }
}
