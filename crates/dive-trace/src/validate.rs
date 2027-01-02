//! The checks.
//!
//! Every check evaluates a predicate of the model over *given* states with
//! the dive-eval evaluator (`Model::eval`): `Init` as a state predicate on the
//! first state, the next-state relation as an action predicate on each pair
//! of states. Private register-dependent Init delegates to an independent
//! single-candidate operation from empty slots. Whether a state has a
//! successor (a deadlock ending, `ENABLED`, fairness) is the dive-eval
//! evaluator's `ENABLED` search ([`crate::enabled`]).
//!
//! **Random draws.** Borrowed/warmed-model replay refuses them by name
//! ([`RANDOM_UNSUPPORTED`]). Fresh native finite sessions can independently
//! prove bounded `RandomElement` support by rebinding the entire source runtime
//! per alternative. No producer RNG position or cached answer supplies proof.
//! Register reads are also refused ([`REGISTERS_UNSUPPORTED`]): the evaluator
//! may retain values written by off-trace checker evaluations. `TLCSet` of an
//! integer register is evaluated and writes nothing.
//!
//! **Runtime names.** Under TLC's value or exploration order, strings and
//! model values compare by the order in which they were first encountered.
//! Names interned when the model was bound have the same order as in TLC.
//! If decoding the trace or any check interned a name after that
//! ([`Model::has_runtime_names`]), the validator cannot know where TLC
//! placed it, and the result, valid or invalid, becomes
//! [`RUNTIME_NAMES_UNSUPPORTED`].

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use dive_eval::{AssumptionOutcome, ErrorClass, EvalError, Host, HostError, St, StateRef};
use dive_ir::StdOp;
use dive_model::{Model, Pred};
use dive_value::{Ctx, Value};

use crate::State;
use crate::bfs_level::Last;
use crate::format::Ending;
use crate::trace::Trace;

/// Which check failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Check {
    /// The trace's shape: empty, a variable missing or extra, a value that
    /// does not read.
    Shape,
    /// The claimed length differs from the number of states.
    Length,
    /// An `ASSUME` of the specification does not hold.
    Assumption,
    /// The first state does not satisfy the initial predicate.
    Init,
    /// A step does not satisfy the next-state relation.
    Next,
    /// A step's label names an action that does not hold on it.
    Label,
    /// A state that must be in the model violates a `CONSTRAINT`.
    Constraint,
    /// A step that must be in the model violates an `ACTION_CONSTRAINT`.
    ActionConstraint,
    /// An invariant fails before the end, so the search would have stopped
    /// there (or, at the end, an invariant listed before the claimed one
    /// fails).
    Invariant,
    /// An implied initial predicate fails on the first state.
    ImpliedInit,
    /// An action property fails on a step before the end.
    ImpliedAction,
    /// The claimed ending does not hold: the invariant or property is not
    /// violated, or the model has no such invariant or property.
    Ending,
    /// The error stands, but the second evaluation, which TLC makes to print
    /// it, does not end in the error the trace claims for it.
    Diagnostic,
    /// A temporal conjunct of the behavior specification is false.
    Fairness,
    /// A claimed temporal property holds, or a violated property was omitted.
    Temporal,
}

impl Check {
    /// A stable name for reports.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Shape => "shape",
            Self::Length => "length",
            Self::Assumption => "assumption",
            Self::Init => "init",
            Self::Next => "next",
            Self::Label => "label",
            Self::Constraint => "constraint",
            Self::ActionConstraint => "action-constraint",
            Self::Invariant => "invariant",
            Self::ImpliedInit => "implied-init",
            Self::ImpliedAction => "implied-action",
            Self::Ending => "ending",
            Self::Diagnostic => "diagnostic",
            Self::Fairness => "fairness",
            Self::Temporal => "temporal",
        }
    }
}

/// The first check a trace fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    /// The state (0-based) the check is about; for a step, the state it
    /// leads to.
    pub state: usize,
    /// The check.
    pub check: Check,
    /// What failed, precisely enough to file as a bug.
    pub detail: String,
}

const OMITTED: (&str, &str) = ("violated temporal property ", " was omitted");

impl Failure {
    fn omits(property: &str) -> String {
        format!("{}{property}{}", OMITTED.0, OMITTED.1)
    }

    /// The temporal property the trace violates and does not name.
    #[must_use]
    pub fn omitted_property(&self) -> Option<&str> {
        if self.check != Check::Temporal {
            return None;
        }
        self.detail.strip_prefix(OMITTED.0)?.strip_suffix(OMITTED.1)
    }
}

/// What stopped a check of a trace, by the class of the error.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Fault {
    /// A bug the evaluator or the validator reports in itself. The
    /// validation is then no statement about the trace.
    Bug(String),
    /// A set TLC cannot enumerate, so the failed check may still hold.
    NotEnumerable(String),
    /// An evaluation error: an expression the check reads has no value.
    NoValue(String),
    /// An evaluation error in the elements of a set that TLC may never
    /// compute.
    LazyElements(String),
    /// A predicate whose value is not a boolean.
    NotBoolean(String),
}

/// The validator's verdict.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Validation {
    /// Every check passed: the trace is a behavior of the specification and
    /// ends as claimed.
    Valid,
    /// A check failed.
    Invalid(Failure),
    /// Every check that could be made passed, but part of the claim cannot
    /// be checked independently. The text names it. Never a verdict.
    Unsupported(String),
}

impl std::fmt::Display for Validation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Valid => f.write_str("the trace is valid"),
            Self::Invalid(failure) => write!(
                f,
                "the {} check fails at state {}: {}",
                failure.check.name(),
                failure.state + 1,
                failure.detail
            ),
            Self::Unsupported(reason) => f.write_str(reason),
        }
    }
}

impl Validation {
    /// Whether the trace validated.
    #[must_use]
    pub fn is_valid(&self) -> bool {
        matches!(self, Self::Valid)
    }

    /// `valid`, `invalid` or `unsupported`.
    #[must_use]
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Valid => "valid",
            Self::Invalid(_) => "invalid",
            Self::Unsupported(_) => "unsupported",
        }
    }
}

/// The verdict with what the validator noticed along the way.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    /// The verdict.
    pub validation: Validation,
    /// Remarks: labels that could not be checked, how a TLC document was
    /// read. They never change the verdict.
    pub notes: Vec<String>,
    /// The number of states in the trace.
    pub length: usize,
    /// What stopped a check, when it says more than the verdict.
    pub fault: Option<Fault>,
}

impl Report {
    /// The bug the evaluator or the validator reports in itself.
    #[must_use]
    pub fn bug(&self) -> Option<&str> {
        match &self.fault {
            Some(Fault::Bug(text)) => Some(text),
            _ => None,
        }
    }

    /// Whether a check that the validator decided refutes the trace. A word
    /// that does not read back and a check that an error stopped refute
    /// nothing, and the error TLC meets while it prints another one says
    /// nothing about the trace.
    #[must_use]
    pub fn contradicts(&self) -> bool {
        self.fault.is_none()
            && matches!(
                &self.validation,
                Validation::Invalid(failure)
                    if !matches!(failure.check, Check::Shape | Check::Diagnostic)
            )
    }

    /// The evaluation error that stopped the failed check, or the claim that
    /// the last state has no successor.
    #[must_use]
    pub fn no_value(&self) -> Option<&str> {
        match (&self.validation, &self.fault) {
            (
                Validation::Invalid(_),
                Some(Fault::NoValue(text) | Fault::NotEnumerable(text) | Fault::LazyElements(text)),
            ) => Some(text),
            (Validation::Unsupported(reason), Some(Fault::LazyElements(text)))
                if reason == text =>
            {
                Some(text)
            }
            (
                Validation::Unsupported(reason),
                Some(Fault::NoValue(text) | Fault::NotEnumerable(text)),
            ) if reason == DEADLOCK_UNSUPPORTED => Some(text),
            _ => None,
        }
    }

    /// The report of a trace that `error` kept from being checked.
    pub(crate) fn unchecked(error: &EvalError, length: usize) -> Self {
        let text = error.to_string();
        Self {
            fault: (error.class() == ErrorClass::Bug).then(|| Fault::Bug(text.clone())),
            validation: Validation::Unsupported(text),
            notes: Vec::new(),
            length,
        }
    }
}

/// Actual progress before cooperative validation interruption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidationProgress {
    /// Completed checks in this validation invocation, not exploration work.
    pub checks_passed: u64,
    /// Zero-based supplied state position, when known.
    pub state: Option<usize>,
    /// The check that was interrupted, when known.
    pub check: Option<Check>,
}

/// A controlled validation did not produce a validation report.
///
/// The driver interprets the opaque evaluator interruption. This crate knows
/// neither resource budgets nor the authority that requested interruption.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ValidationRunError {
    /// A typed host interruption, never an invalid or unsupported trace.
    Interrupted {
        /// Original evaluator transport, retaining its opaque owner identity.
        error: EvalError,
        /// Actual progress in this invocation.
        progress: ValidationProgress,
    },
    /// Allocation or evaluator resource exhaustion; no validation verdict exists.
    ResourceLimit {
        /// Original resource error, not a semantic capability refusal.
        error: EvalError,
        /// Actual progress before validation could not complete.
        progress: ValidationProgress,
    },
    /// An internal evaluator failure aborted validation, rather than refuting it.
    EvaluationFailure {
        /// Original internal evaluator error.
        error: EvalError,
        /// Work completed before the failure.
        progress: ValidationProgress,
    },
    /// The fresh source binder reported an intrinsic internal binding failure.
    BindingFailure {
        /// Original typed binding error; never parsed from its display text.
        error: dive_model::BindError,
        /// Progress before a private runtime could be constructed.
        progress: ValidationProgress,
    },
    /// The isolated validation thread could not run or did not return.
    ThreadFailure(String),
    /// Another thread owns the evaluator's control registration.
    ControlConflict(dive_eval::HostControlConflict),
}

impl ValidationRunError {
    /// Whether the evaluator or the validator reports a bug in itself.
    #[must_use]
    pub fn is_fault(&self) -> bool {
        match self {
            Self::EvaluationFailure { error, .. } => error.class() == ErrorClass::Bug,
            Self::BindingFailure { .. } => true,
            _ => false,
        }
    }
}

impl std::fmt::Display for ValidationRunError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Interrupted { error, .. }
            | Self::ResourceLimit { error, .. }
            | Self::EvaluationFailure { error, .. } => error.fmt(f),
            Self::BindingFailure { error, .. } => error.fmt(f),
            Self::ThreadFailure(message) => f.write_str(message),
            Self::ControlConflict(error) => error.fmt(f),
        }
    }
}
impl std::error::Error for ValidationRunError {}

/// The reason given for a deadlock ending whose `ENABLED` cannot be decided.
pub const DEADLOCK_UNSUPPORTED: &str = "deadlock: ENABLED of the next-state relation could not be decided on the last state; every other check passed";

/// How the reason begins when a check fails on the elements of a set that TLC
/// may never compute, such as `S \cap T` held by another set.
pub const LAZY_ELEMENTS_UNSUPPORTED: &str =
    "replay cannot compute the elements of a lazily evaluated set";

/// The reason given when the trace or a check created a name after the
/// model was bound, under an order where names compare by encounter.
pub const RUNTIME_NAMES_UNSUPPORTED: &str = "runtime string encounter order: decoding the trace or checking it created a string or model value that was not interned when the model was bound, and its order relative to other names depends on evaluations outside the trace";

/// The reason given for a deadlock ending of a next-state relation that
/// draws, when the trace's recorded draws do not establish it.
pub const DRAWN_DEADLOCK_UNSUPPORTED: &str = "deadlock: the next-state relation draws on the last state, and the trace's recorded draws (`ending_draws`) do not show that it has no successor; every other check passed";

const PATH_LEVEL: &str =
    "TLCGet(\"level\") in a counterexample without a proven BFS discovery level";

/// The reason given when a check draws a random value.
pub const RANDOM_UNSUPPORTED: &str = "a random draw: the value depends on the checking run's stream position, which only the successor generator determines, so the independent validator cannot check it";

/// The reason given when a check accesses search-dependent TLC registers.
pub const REGISTERS_UNSUPPORTED: &str = "TLCGet/TLCSet registers: their contents depend on evaluations outside the trace, so the independent validator cannot read them";

/// Composition outside independent replay's pure, complete, deterministic-tail slice.
pub const COMPOSITION_UNSUPPORTED: &str = "action composition: independent replay requires TLA mode, pure finite complete intermediates and at most one complete tail successor";

/// What stopped a run early.
pub(crate) enum Stop {
    Invalid(Failure),
    Unsupported(String),
    /// A bug the evaluator or the validator reports in itself.
    Fault(String),
    Interrupted {
        error: EvalError,
        state: Option<usize>,
        check: Option<Check>,
    },
    ControlConflict(dive_eval::HostControlConflict),
}

impl Stop {
    /// A check that `error`, worded as `text`, left open.
    fn open(error: &EvalError, text: String) -> Self {
        if error.class() == ErrorClass::Bug {
            Self::Fault(text)
        } else {
            Self::Unsupported(text)
        }
    }

    /// Why a temporal check gave no truth value. A malformed word fails
    /// `check` at `state`.
    fn temporal(error: crate::temporal::TemporalError, state: usize, check: Check) -> Self {
        use crate::temporal::TemporalError;
        match error {
            TemporalError::Invalid(detail) => invalid(state, check, detail),
            TemporalError::Unsupported(detail) => Self::Unsupported(detail),
            TemporalError::Fault(detail) => Self::Fault(detail),
            TemporalError::Interrupted(error) => refused(&error).at(None, check),
        }
    }

    fn at(self, state: Option<usize>, check: Check) -> Self {
        match self {
            Self::Interrupted { error, .. } => Self::Interrupted {
                error,
                state,
                check: Some(check),
            },
            other => other,
        }
    }
}

impl From<Stop> for Validation {
    fn from(s: Stop) -> Self {
        match s {
            Stop::Invalid(f) => Self::Invalid(f),
            Stop::Unsupported(u) | Stop::Fault(u) => Self::Unsupported(u),
            Stop::Interrupted { .. } => Self::Unsupported(
                "the caller interrupted validation; use validate_controlled for typed transport"
                    .into(),
            ),
            Stop::ControlConflict(error) => Self::Unsupported(error.to_string()),
        }
    }
}

/// What the end of the trace must show.
enum Goal {
    Invariant(usize),
    InvariantError(usize, String),
    ImpliedInit(usize),
    ImpliedAction(usize),
    Deadlock,
    /// A behavior that stops at a state with no successor while the model
    /// does not check for deadlock: certified as a deadlock is.
    Terminal,
    Behavior,
    Liveness(&'static str),
    /// The index of the configured property claim the prefix refutes.
    BadPrefix(usize),
    ErrorEnd(&'static str),
    TemporalStateError,
    NextStateError,
}

/// One validation run. `passed` counts the checks passed, in order: the
/// TLC reader uses it to compare interpretations of a lossy document.
enum AssumptionControl {
    Unit,
    Cooperative,
}

/// What says it produced the trace: a search that generates every successor of
/// a state, or a simulation that expands one action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Producer {
    Search,
    Simulation,
}

/// Which finite operation a trusted caller selected; never read from a document.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FiniteScope {
    /// An ordinary checking word: a deadlock has no successor.
    Behavior,
    /// A sampled finite behavior whose every row passed the safety checks.
    Sample,
    /// A simulation deadlock, or a terminal sample: no successor satisfies
    /// the model's constraints, and every row passed the safety checks.
    SampledDeadlock,
    /// A sample whose next step met an evaluation error: every row passed the
    /// safety checks, and generating the last state's successors, or reading
    /// a constraint on one, has no value.
    SampledError,
}

pub(crate) struct Run<'a> {
    model: &'a Model,
    host: Arc<TraceHost>,
    /// The host installed before the run, restored after it.
    inner: Option<Arc<dyn Host>>,
    pub(crate) passed: u64,
    pub(crate) notes: BTreeSet<String>,
    private_init: bool,
    pub(crate) init_incomplete: bool,
    endpoint_prepared: bool,
    endpoint_exception: Option<(EvalError, Option<usize>, Check)>,
    control: Option<Arc<dyn dive_eval::HostControl>>,
    /// Finite-mode replay keeps its existing control during ASSUME checks.
    assumption_control: AssumptionControl,
    /// Trusted operation selection, never read from a serialized document.
    finite_scope: FiniteScope,
    /// The simulation trace's number, or -1 ([`Trace::trace_number`]).
    trace_number: i64,
    /// What produced the trace ([`Trace::simulation`]).
    producer: Producer,
    /// The evaluation error that made the last predicate check fail, if any.
    raised: Option<dive_eval::Ec>,
    /// The bug that stopped a check ([`Report::fault`]).
    pub(crate) fault: Option<Fault>,
    /// The last check that failed without deciding its predicate, and why.
    undecided: Option<(Failure, Fault)>,
    /// The last failed check whose predicate may still have the value the
    /// trace needs: dive cannot decide an operand before the failure.
    unsettled: Option<Failure>,
}

impl<'a> Run<'a> {
    pub(crate) fn new(model: &'a Model) -> Self {
        let inner = model.evaluator.host();
        let host = Arc::new(TraceHost {
            level: AtomicI64::new(0),
            level_watch: AtomicBool::new(false),
            level_read: AtomicBool::new(false),
            inner: inner.clone(),
            drew: Mutex::new(None),
            any: AtomicBool::new(false),
            registers: AtomicBool::new(false),
            composition: AtomicBool::new(false),
            register_used: AtomicBool::new(false),
            startup: AtomicBool::new(false),
            effect: Mutex::new(None),
            private: false,
            run_config: Mutex::new(None),
            cache_domain: next_cache_domain(),
            choices: None,
            predicate_init: AtomicBool::new(false),
            predicate_next: AtomicBool::new(false),
            needs_history: AtomicBool::new(false),
            witnesses: Mutex::new(None),
            inputs: None,
            java_time: inner.as_ref().and_then(|host| host.java_time()),
            stops: SimulationStops::default(),
        });
        model.evaluator.set_host(host.clone());
        Self {
            model,
            host,
            inner,
            passed: 0,
            notes: BTreeSet::new(),
            private_init: false,
            init_incomplete: false,
            endpoint_prepared: false,
            endpoint_exception: None,
            control: None,
            assumption_control: AssumptionControl::Unit,
            finite_scope: FiniteScope::Behavior,
            trace_number: -1,
            producer: Producer::Search,
            raised: None,
            fault: None,
            undecided: None,
            unsettled: None,
        }
    }

    pub(crate) fn private(model: &'a Model, host: Arc<TraceHost>, initial: bool) -> Self {
        let inner = model.evaluator.replace_host(Some(host.clone()));
        let notes = if host.inputs.is_some() {
            BTreeSet::from(["External inputs are explicit assumptions. Fresh source replay verifies their ordered use; it does not authenticate past host contents.".into()])
        } else {
            BTreeSet::new()
        };
        Self {
            model,
            host,
            inner,
            passed: 0,
            notes,
            private_init: initial,
            init_incomplete: false,
            endpoint_prepared: false,
            endpoint_exception: None,
            control: None,
            assumption_control: AssumptionControl::Unit,
            finite_scope: FiniteScope::Behavior,
            trace_number: -1,
            producer: Producer::Search,
            raised: None,
            fault: None,
            undecided: None,
            unsettled: None,
        }
    }

    /// Validates `trace`.
    // Plain document/session callers have a closed result type. Controlled
    // callers bypass this conversion through validate_result, including label,
    // ENABLED/fairness and final refusal handling.
    pub(crate) fn validate(&mut self, trace: &Trace) -> Validation {
        self.validate_result(trace).unwrap_or_else(Validation::from)
    }

    fn validate_result(&mut self, trace: &Trace) -> Result<Validation, Stop> {
        let outcome = match self.run(trace) {
            Ok(None) => Ok(Validation::Valid),
            Ok(Some(why)) => Ok(Validation::Unsupported(why)),
            Err(Stop::Invalid(failure)) => self.failed_check(trace, failure),
            Err(stop) => Err(stop),
        };
        let v = match outcome {
            Ok(v) => v,
            Err(stop @ (Stop::Interrupted { .. } | Stop::ControlConflict(_))) => return Err(stop),
            Err(stop) => self.settled(stop),
        };
        let v = self.refusal().map_or(v, Validation::Unsupported);
        if v == Validation::Valid {
            self.poll(None, None)?;
        }
        Ok(v)
    }

    /// The verdict of a run that `stop` ended, keeping what stopped it.
    pub(crate) fn settled(&mut self, stop: Stop) -> Validation {
        match &stop {
            Stop::Fault(bug) => self.fault = Some(Fault::Bug(bug.clone())),
            Stop::Invalid(failure) => {
                self.fault = self
                    .undecided
                    .take()
                    .filter(|(undecided, _)| undecided == failure)
                    .map(|(_, fault)| fault);
            }
            _ => {}
        }
        stop.into()
    }

    /// What `failure` means for the trace. It refutes the trace, unless the
    /// trace claims to end in an evaluation error and a check of its last
    /// state raises that error. A `CONSTRAINT` that does so proves the
    /// ending. Any other check only keeps the claim from being refuted.
    ///
    /// A check past the first state that reads `TLCGet("level")` evaluated
    /// it at the state's position, so the search must discover the states at
    /// their positions' levels, as for the other endings.
    fn failed_check(&mut self, trace: &Trace, failure: Failure) -> Result<Validation, Stop> {
        let claimed = match &trace.ending {
            Ending::Error { ec } => ec.as_deref(),
            Ending::Assertion => Some(dive_eval::Ec::AssertFailed.name()),
            // TLC computes those elements only where it needs them, so the
            // error does not refute the trace.
            _ if matches!(
                &self.undecided,
                Some((undecided, Fault::LazyElements(_))) if *undecided == failure
            ) =>
            {
                let reason = format!("{LAZY_ELEMENTS_UNSUPPORTED}: {}", failure.detail);
                self.fault = Some(Fault::LazyElements(reason.clone()));
                return Ok(Validation::Unsupported(reason));
            }
            // The search may have decided the operand before the error.
            _ if self.unsettled.as_ref() == Some(&failure) => {
                return Ok(Validation::Unsupported(format!(
                    "a comparison before the error is one the validator cannot decide: {}",
                    failure.detail
                )));
            }
            _ => return Err(Stop::Invalid(failure)),
        };
        let last = trace.states.len() - 1;
        let raised = claimed.is_some() && claimed == self.raised.map(dive_eval::Ec::name);
        // TLC evaluates the constraints and the action properties on every
        // successor, and the invariants only on one it has not recorded.
        let mode = match failure.check {
            Check::Constraint
            | Check::ActionConstraint
            | Check::ImpliedInit
            | Check::ImpliedAction
                if raised =>
            {
                Last::Successor
            }
            Check::Invariant => Last::Checked,
            _ => return Err(Stop::Invalid(failure)),
        };
        if failure.state != last {
            return Err(Stop::Invalid(failure));
        }
        if last > 0 && self.watches_level(trace) && self.host.level_read.load(Ordering::Relaxed) {
            match self.bfs_levels(trace, last, mode) {
                Ok(None) => {}
                Ok(Some(why)) => return Ok(Validation::Unsupported(why)),
                // The search recorded the last state before this step, so it
                // did not check the invariant here. An action property may
                // still raise the error on the step.
                Err(Stop::Invalid(wrong))
                    if mode == Last::Checked
                        && wrong.state == last
                        && !self.model.implied_actions.is_empty() =>
                {
                    return Ok(Validation::Unsupported(
                        "the search reached the last state earlier, so it did not check the invariants again there, and whether an action property raises the claimed error is not decided".to_owned(),
                    ));
                }
                Err(stop) => return Err(stop),
            }
        }
        if !raised {
            return Err(Stop::Invalid(failure));
        }
        Ok(if failure.check == Check::Constraint {
            Validation::Valid
        } else {
            Validation::Unsupported(format!(
                "the {} check of the last state raises the claimed error, but the validator confirms such an error only from a CONSTRAINT",
                failure.check.name()
            ))
        })
    }

    /// Whether a state's position in `trace` stands for its breadth-first
    /// level. A word that simulation produced reads its position as the
    /// level, as TLC's simulator does ([`crate::TraceDoc::simulation`]).
    fn watches_level(&self, trace: &Trace) -> bool {
        self.finite_scope == FiniteScope::Behavior && !trace.simulation
    }

    fn poll(&self, state: Option<usize>, check: Option<Check>) -> Result<(), Stop> {
        if let Some(control) = &self.control {
            control.check().map_err(|interrupted| Stop::Interrupted {
                error: EvalError::interrupted(interrupted),
                state,
                check,
            })?;
        }
        Ok(())
    }

    /// Why the run's verdict cannot stand, whatever it is: a check drew a
    /// random value, accessed registers, or a name was created after binding.
    pub(crate) fn refusal(&self) -> Option<String> {
        if let Some(feature) = self.model.evaluator.external_input_refusal() {
            return Some(feature);
        }
        if self.host.inputs.is_none() && !self.model.evaluator.options().host_access.is_empty() {
            return Some(
                "external inputs require a fresh Session with explicit recorded assumptions".into(),
            );
        }
        if let Some(error) = self
            .host
            .inputs
            .as_ref()
            .and_then(|inputs| inputs.failure())
        {
            return Some(error.message);
        }
        if let Some(reason) = self
            .host
            .choices
            .as_ref()
            .and_then(|choices| choices.refusal())
        {
            return Some(reason);
        }
        if let Some(effect) = self
            .host
            .effect
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
        {
            return Some(effect);
        }
        if self.host.any.load(Ordering::Relaxed) {
            let op = self
                .host
                .drew
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .map_or_else(|| "a random operator".to_owned(), StdOp::qualified_name);
            return Some(format!("{op}: {RANDOM_UNSUPPORTED}"));
        }
        if self.host.registers.load(Ordering::Relaxed) {
            return Some(REGISTERS_UNSUPPORTED.to_owned());
        }
        if self.host.composition.load(Ordering::Relaxed) {
            return Some(COMPOSITION_UNSUPPORTED.to_owned());
        }
        self.model
            .has_runtime_names()
            .then(|| RUNTIME_NAMES_UNSUPPORTED.to_owned())
    }

    #[allow(
        clippy::too_many_lines,
        reason = "every trace check, in the order the search makes them"
    )]
    fn run(&mut self, trace: &Trace) -> Result<Option<String>, Stop> {
        self.poll(None, None)?;
        let m = self.model;
        if trace.simulation {
            self.producer = Producer::Simulation;
        }
        self.trace_number = trace
            .trace_number
            .filter(|_| trace.simulation)
            .and_then(|n| i64::try_from(n).ok())
            .unwrap_or(-1);
        self.host
            .stops
            .simulation
            .store(trace.simulation, Ordering::Relaxed);
        self.host.stops.duration.store(
            trace.simulation && duration_only_chooses_stop(&m.ir),
            Ordering::Relaxed,
        );
        if matches!(
            trace.ending,
            Ending::TemporalStateError { .. }
                | Ending::TableauSuccessorError { .. }
                | Ending::InitialTemporalError { .. }
                | Ending::TemporalSourceError { .. }
                | Ending::NextStateError { .. }
                | Ending::EvaluationError { .. }
                | Ending::ViewSourceError { .. }
                | Ending::CandidateStateError { .. }
                | Ending::PartialNext { .. }
                | Ending::PartialInit { .. }
        ) && (!self.host.private || !self.endpoint_prepared)
        {
            return Err(Stop::Unsupported(
                "temporal error endpoint requires a privately reconstructed source session".into(),
            ));
        }
        let n = trace.states.len();
        if n == 0 {
            return Err(invalid(0, Check::Shape, "the trace has no states"));
        }
        if trace.labels.len() != n {
            return Err(invalid(
                0,
                Check::Shape,
                "the trace has a label list of the wrong length",
            ));
        }
        // A VIEW closure's last state is the closing successor, not a word
        // position ([`crate::TraceDoc::view_closure`]).
        let positions = n - usize::from(trace.view_closure);
        if let Some(len) = trace.length
            && len != positions
        {
            return Err(invalid(
                n - 1,
                Check::Length,
                format!("the trace claims {len} states but has {positions}"),
            ));
        }
        if let Some(claim) = self.trace_number_beyond_run(trace) {
            return Err(invalid(0, Check::Shape, claim));
        }
        if trace.properties.is_empty() && !trace.unevaluated.is_empty() {
            return Err(invalid(
                0,
                Check::Shape,
                "unevaluated temporal properties need one that the word violates",
            ));
        }
        if trace.view_closure {
            let fits = m.view.is_some()
                && !trace.properties.is_empty()
                && matches!(trace.ending, Ending::Lasso { back_to } if back_to + 2 <= n);
            if !fits {
                return Err(invalid(
                    n - 1,
                    Check::Shape,
                    "a VIEW closure needs a VIEW, named temporal properties and a lasso whose loop ends before the closing state",
                ));
            }
        }
        let vars = m.ir.vars().len();
        for (k, s) in trace.states.iter().enumerate() {
            if k.is_multiple_of(1024) {
                self.poll(Some(k), Some(Check::Shape))?;
            }
            if s.len() != vars || s.iter().any(Option::is_none) {
                return Err(invalid(
                    k,
                    Check::Shape,
                    "the state does not assign every variable",
                ));
            }
            crate::trace::validate_state_names(m, s).map_err(Stop::Unsupported)?;
        }
        let named_lasso = !trace.properties.is_empty();
        if named_lasso {
            self.host.startup.store(false, Ordering::Relaxed);
            // A VIEW closure is closing-state evidence for the VIEW, proved in
            // `periodic_end`; SYMMETRY still needs concrete closure.
            let evidence = trace.concrete_closure
                || trace.shift.is_some()
                || (trace.view_closure
                    && m.symmetry_reduction.is_none()
                    && (m.symmetry.is_none() || m.unreduced_symmetry_liveness()));
            self.prepare_periodic(&trace.ending, &trace.properties, evidence)?;
            self.unevaluated(trace)?;
            self.host
                .startup
                .store(self.private_init, Ordering::Relaxed);
        }
        self.assumptions()?;
        if self.private_init {
            self.host
                .startup
                .store(self.private_init, Ordering::Relaxed);
        }
        // The candidate endpoint separately regenerates the final row on a
        // fresh terminal runtime. Ordinary checks apply to its source prefix;
        // shape/name/length checks above still cover the entire supplied word.
        let last = if matches!(trace.ending, Ending::CandidateStateError { .. }) {
            n.checked_sub(2).ok_or_else(|| {
                invalid(
                    0,
                    Check::Shape,
                    "candidate error requires a complete source prefix and terminal row",
                )
            })?
        } else {
            n - 1
        };
        let goal = self.goal(trace, last)?;
        let terminal_before_exclusion = matches!(
            goal,
            Goal::Invariant(_)
                | Goal::InvariantError(..)
                | Goal::ImpliedInit(_)
                | Goal::ImpliedAction(_)
                | Goal::ErrorEnd(_)
        );
        // `error_claim` evaluates the claimed check of the last state, and the
        // claim says nothing about its other checks.
        let claimed_check = matches!(
            &trace.ending,
            Ending::EvaluationError { endpoint, .. } if endpoint.place().checks_last_state()
        );
        // A captured graph ends a state's row with a step to itself, which is
        // no step of Next.
        let stuttering_end = matches!(
            &trace.ending,
            Ending::EvaluationError { endpoint, .. }
                if endpoint.place() == crate::ErrorPlace::TemporalStep
        );
        let behavior =
            matches!(goal, Goal::Behavior) && matches!(self.finite_scope, FiniteScope::Behavior);
        let initial_temporal = matches!(trace.ending, Ending::InitialTemporalError { .. });
        // A BFS counterexample's state k is at level k + 1 only if the path
        // is as short as the search's. A check that reads the level past
        // the first state needs that proved (`bfs_levels`).
        let path_level = (self.watches_level(trace)
            && matches!(
                goal,
                Goal::Invariant(_)
                    | Goal::InvariantError(..)
                    | Goal::ImpliedAction(_)
                    | Goal::Deadlock
                    | Goal::NextStateError
                    | Goal::ErrorEnd(_)
            ))
        .then(|| LevelWatch::new(Arc::clone(&self.host)));
        // The invariants, by index, that read the level and are false on the
        // last state of an action-property trace.
        let mut seen_invariants: Vec<usize> = Vec::new();
        for k in 0..=last {
            if k.is_multiple_of(1024) {
                self.poll(Some(k), None)?;
            }
            if let Err(error) = m.evaluator.require_decoded_state_identity(&trace.states[k]) {
                let check = if k == 0 { Check::Init } else { Check::Next };
                return Err(if error.class() == ErrorClass::Eval {
                    invalid(
                        k,
                        check,
                        format!("the state cannot be stored: {}", error.message()),
                    )
                } else {
                    self.evaluation_refusal(&error, Some(k), check)
                });
            }
            if k == 1
                && let Some(watch) = &path_level
            {
                // Init and the first state are at levels 0 and 1 whatever
                // the path.
                watch.reset();
            }
            if let Some(choices) = &self.host.choices {
                choices.prefer(&trace.states[k]);
                choices.set_step(trace.draws.get(k).map(Vec::as_slice));
            }
            self.host
                .set_witnesses(trace.witnesses.get(k).map(Vec::as_slice));
            let here = St::state(trace.states[k].clone());
            let step =
                (k > 0).then(|| St::action(trace.states[k - 1].clone(), trace.states[k].clone()));
            match &step {
                None => {
                    self.seal(!m.init.iter().any(|init| self.foreseen(&init.pred)));
                    // Init uses startup level 0; generated-state predicates
                    // keep the separate Clear context in `here` (level 1).
                    if self.private_init {
                        // Ordered source construction and finite native choices
                        // cannot share startup register authority. The existing
                        // direct scalar domain-membership proof remains a fast path.
                        self.host.startup.store(false, Ordering::Relaxed);
                        let operation = if self.host.register_used.load(Ordering::Relaxed) {
                            self.host.startup.store(true, Ordering::Relaxed);
                            crate::initial::check(
                                m,
                                &trace.states[0],
                                self.control.as_deref(),
                                None,
                            )
                        } else {
                            match crate::initial::random_check(m, &trace.states[0]) {
                                Ok(Some(member)) => Ok(Some(member)),
                                Ok(None) => crate::initial::check(
                                    m,
                                    &trace.states[0],
                                    self.control.as_deref(),
                                    self.host.choices.as_deref(),
                                ),
                                Err(error) => Err(error),
                            }
                        };
                        self.initial_member(operation, &trace.states[0])?;
                    } else {
                        self.initial_predicate(&trace.states[0])?;
                    }
                    self.host.startup.store(false, Ordering::Relaxed);
                    self.host.predicate_init.store(false, Ordering::Relaxed);
                    self.seal(false);
                }
                Some(step) => {
                    if !((named_lasso || (stuttering_end && k == last))
                        && trace.states[k - 1] == trace.states[k])
                    {
                        // Otherwise the implicit full-state stuttering closure.
                        self.next(step, k, "the step into this state")?;
                    }
                    if let Some(label) = &trace.labels[k] {
                        self.label(&label.name, step, k)?;
                    }
                }
            }
            let is_last = k == last;
            if behavior || (claimed_check && is_last) {
                continue;
            }
            let constrained_step = step.as_ref().filter(|_| {
                !((named_lasso || (stuttering_end && k == last))
                    && trace.states[k - 1] == trace.states[k])
            });
            // TLC's simulator checks invariants and step properties on a
            // successor before it reads the constraints, so a constraint
            // without a value there leaves the violation standing.
            let checked_first = is_last
                && trace.simulation
                && matches!(
                    goal,
                    Goal::Invariant(_) | Goal::ImpliedInit(_) | Goal::ImpliedAction(_)
                );
            let admitted = checked_first
                || self.constraints(
                    &here,
                    constrained_step,
                    k,
                    is_last && terminal_before_exclusion,
                )?;
            // Under a VIEW, the search checks invariants only on a successor
            // whose VIEW value it has not recorded. An earlier state of the
            // trace with the same VIEW value was recorded before this step.
            let view_seen = is_last
                && matches!(goal, Goal::ImpliedAction(_))
                && self.view_recorded(trace, k)?;
            match (&goal, is_last) {
                _ if initial_temporal => self.initial_predicates(&here)?,
                (Goal::Invariant(i), true) => {
                    let i = self.meant(&m.invariants, *i, trace, &here, k, Check::Invariant)?;
                    self.claimed(&m.invariants, i, &here, k, Check::Invariant, "invariant")?;
                }
                (Goal::ImpliedAction(_), true) if view_seen => {}
                (Goal::ImpliedAction(_), true) if m.view.is_some() => {
                    // The VIEW value may have been recorded off the trace,
                    // which the validator cannot regenerate (see `bfs_level`).
                    for inv in &m.invariants {
                        if !self.holds(&inv.pred, &here, k, Check::Invariant, None)? {
                            return Err(Stop::Unsupported(format!(
                                "invariant {} is false on the last state, whose VIEW value no earlier state of the trace has; whether the search recorded it before is not decided",
                                inv.name
                            )));
                        }
                        self.passed += 1;
                    }
                }
                (Goal::InvariantError(i, ec), true) => {
                    let i = if trace.occurrence.is_some() {
                        *i
                    } else {
                        self.first_unevaluated(*i, &here, k)?
                    };
                    self.invariant_error(i, ec, &here, k)?;
                    // An invariant evaluation error decides before implied
                    // properties or later invariants are checked.
                    if path_level.as_ref().is_some_and(LevelWatch::read) {
                        drop(path_level);
                        return self.bfs_levels(trace, last, Last::Checked);
                    }
                    return Ok(None);
                }
                (Goal::ImpliedAction(_), true) if path_level.is_some() => {
                    // TLC checks invariants only on a successor it has not
                    // recorded. One that reads the level and fails here
                    // (false, not a Boolean, or an evaluation error) leaves
                    // the trace standing only if this state was recorded
                    // already, which the search proves below, and the
                    // invariant holds at its discovery level.
                    for (index, inv) in m.invariants.iter().enumerate() {
                        let watch = path_level.as_ref();
                        let before = watch.is_some_and(LevelWatch::read);
                        if let Some(watch) = watch {
                            watch.reset();
                        }
                        let holds = self.holds(&inv.pred, &here, k, Check::Invariant, Some(true));
                        let read = watch.is_some_and(LevelWatch::read);
                        if let Some(watch) = watch.filter(|_| before) {
                            watch.mark();
                        }
                        match holds {
                            Ok(true) => self.passed += 1,
                            Ok(false) | Err(Stop::Invalid(_)) if read => {
                                seen_invariants.push(index);
                            }
                            Err(other) => return Err(other),
                            Ok(false) => {
                                return Err(invalid(
                                    k,
                                    Check::Invariant,
                                    format!(
                                        "invariant {} is false here, so the search would have stopped at this state",
                                        inv.name
                                    ),
                                ));
                            }
                        }
                    }
                }
                _ => {
                    for inv in &m.invariants {
                        self.require(&inv.pred, &here, k, Check::Invariant, || {
                            format!("invariant {} is false here, so the search would have stopped at this state", inv.name)
                        })?;
                    }
                }
            }
            match (&goal, &step, is_last) {
                _ if initial_temporal => {}
                (Goal::Invariant(_), _, true) => {}
                (Goal::ImpliedInit(i), None, _) => {
                    let i =
                        self.meant(&m.implied_inits, *i, trace, &here, k, Check::ImpliedInit)?;
                    self.claimed(
                        &m.implied_inits,
                        i,
                        &here,
                        k,
                        Check::ImpliedInit,
                        "property",
                    )?;
                }
                (Goal::ImpliedAction(i), Some(step), true) => {
                    let i =
                        self.meant(&m.implied_actions, *i, trace, step, k, Check::ImpliedAction)?;
                    self.claimed(
                        &m.implied_actions,
                        i,
                        step,
                        k,
                        Check::ImpliedAction,
                        "property",
                    )?;
                }
                (_, None, _) => {
                    for p in &m.implied_inits {
                        self.require(&p.pred, &here, k, Check::ImpliedInit, || {
                            format!("property {} is false in the first state", p.name)
                        })?;
                    }
                }
                (_, Some(step), _) => {
                    // A step the behavior takes without `Next`.
                    let stutters = constrained_step.is_none();
                    for p in &m.implied_actions {
                        if stutters && self.allows_stuttering(&p.pred) {
                            self.passed += 1;
                            continue;
                        }
                        self.require(&p.pred, step, k, Check::ImpliedAction, || {
                            format!("action property {} is false on this step, so the search would have stopped here", p.name)
                        })?;
                    }
                }
            }
            if !admitted && matches!(goal, Goal::ErrorEnd(_)) {
                return Err(invalid(
                    k,
                    Check::Constraint,
                    "the last state is outside the model, so the search does not expand it, and none of its checks raises the claimed error",
                ));
            }
        }
        if named_lasso {
            self.periodic_end(trace)?;
            return Ok(None);
        }
        let path_read = path_level.as_ref().is_some_and(LevelWatch::read);
        drop(path_level);
        if !seen_invariants.is_empty() {
            return self.seen_last(trace, last, &seen_invariants);
        }
        if path_read && matches!(goal, Goal::ErrorEnd(_)) {
            // A wrong level refutes the trace. The ending stays undecided
            // with or without a proof of the levels.
            self.bfs_levels(trace, last, Last::Successor)?;
        }
        let mode = match &goal {
            Goal::Invariant(_) => Some(Last::Checked),
            Goal::ImpliedAction(_) => Some(Last::Successor),
            Goal::NextStateError if claimed_check => Some(Last::Successor),
            Goal::NextStateError => Some(Last::Expanded),
            _ => None,
        };
        if path_read
            && let Some(mode) = mode
            && let Some(why) = self.bfs_levels(trace, last, mode)?
        {
            return Ok(Some(why));
        }
        if let Ending::Lasso { back_to } = trace.ending {
            if trace.shift.is_some() {
                return Err(Stop::Unsupported(
                    "a shifted lasso needs its temporal property claims".into(),
                ));
            }
            if m.view.is_some() && !trace.concrete_closure {
                // TLC closes the loop on the VIEW's value, not the state's:
                // the last state's successor only has the same view as the
                // state it loops to (Examples' MCDistributedReplicatedLog).
                self.notes.insert("VIEW: TLC's loop closes on the view, not the state; the loop step is not checked".to_owned());
            } else {
                let step = St::action(trace.states[last].clone(), trace.states[back_to].clone());
                let what = format!(
                    "the loop from the last state back to state {} (numbered from 1)",
                    back_to + 1
                );
                self.next(&step, last, &what)?;
            }
        }
        if let Goal::BadPrefix(index) = goal {
            self.bad_prefix(index, trace, last)?;
            return Ok(None);
        }
        if self.finite_scope == FiniteScope::SampledError {
            return self.sampled_error(&trace.states[last], last);
        }
        let what = if matches!(goal, Goal::Terminal) {
            "terminal state"
        } else {
            "deadlock"
        };
        // The search out of the last state runs in the trace's worker, where
        // `TLCGet("diameter")` is the trace number: in `ENABLED`, the
        // successor's constraints and `ACTION_CONSTRAINT`s alike.
        let _diameter = matches!(goal, Goal::Deadlock | Goal::Terminal)
            .then(|| DiameterScope::enter(&self.host, self.trace_number));
        Ok(match goal {
            Goal::Deadlock | Goal::Terminal
                if self.finite_scope == FiniteScope::SampledDeadlock
                    && !(m.constraints.is_empty() && m.action_constraints.is_empty()) =>
            {
                return self.sampled_deadlock(&trace.states[last], last, what);
            }
            Goal::Deadlock | Goal::Terminal => {
                let bfs_deadlock =
                    self.finite_scope == FiniteScope::Behavior && matches!(goal, Goal::Deadlock);
                if bfs_deadlock || self.finite_scope == FiniteScope::SampledDeadlock {
                    // The last state is the source: its level, as for a
                    // step out of it. A sampled one's level is its position,
                    // which is the same number.
                    self.host.set_replay_level(last + 1);
                }
                // A path can be longer than the shortest path to its last
                // state. When the successor search reads the level, the
                // position is proved to be the BFS discovery level below.
                let level = (bfs_deadlock && last > 0 && !trace.simulation)
                    .then(|| LevelWatch::new(Arc::clone(&self.host)));
                let drawn = match &m.next {
                    Some(next) => self.drawn_ending(next, &trace.states[last], last, what)?,
                    None => DrawnEnding::Declined,
                };
                if let DrawnEnding::Decided(decided) = drawn {
                    match decided {
                        None if path_read || level.as_ref().is_some_and(LevelWatch::read) => {
                            drop(level);
                            self.bfs_levels(trace, last, Last::Expanded)?
                        }
                        decided => decided,
                    }
                } else if let Some(next) = &m.next {
                    self.seal(true);
                    let successor =
                        crate::enabled::deadlock_successor(m, next, &trace.states[last]).or_else(
                            |e| {
                                if matches!(e, crate::enabled::EnabledError::NotEnumerable(_))
                                    && let Some(found) =
                                        crate::integer::enabled(m, next, &trace.states[last])
                                {
                                    return Ok(found);
                                }
                                Err(e)
                            },
                        );
                    self.seal(false);
                    let read = path_read || level.as_ref().is_some_and(LevelWatch::read);
                    drop(level);
                    match successor {
                        Ok(false) if read => self.bfs_levels(trace, last, Last::Expanded)?,
                        Ok(false) => None,
                        Ok(true) => {
                            return Err(invalid(
                                last,
                                Check::Ending,
                                format!("the claimed {what} has a successor"),
                            ));
                        }
                        Err(e) => {
                            match e {
                                crate::enabled::EnabledError::Interrupted(error) => {
                                    return Err(refused(&error).at(Some(last), Check::Ending));
                                }
                                crate::enabled::EnabledError::Fault(_) => {
                                    return Err(Stop::Fault(e.to_string()));
                                }
                                crate::enabled::EnabledError::NotEnumerable(_) => {
                                    self.fault = Some(Fault::NotEnumerable(e.to_string()));
                                }
                                crate::enabled::EnabledError::Invalid(_) => {
                                    self.fault = Some(Fault::NoValue(e.to_string()));
                                }
                                crate::enabled::EnabledError::Unsupported(_) => {}
                            }
                            self.notes.insert(e.to_string());
                            Some(DEADLOCK_UNSUPPORTED.to_owned())
                        }
                    }
                } else {
                    Some(DEADLOCK_UNSUPPORTED.to_owned())
                }
            }
            // The fallible entrypoint separately reconstructs the program
            // before this path validation and replays it afterward.
            Goal::TemporalStateError
            | Goal::Invariant(_)
            | Goal::InvariantError(..)
            | Goal::ImpliedInit(_)
            | Goal::ImpliedAction(_)
            | Goal::Behavior
            | Goal::BadPrefix(_)
            | Goal::NextStateError => None,
            Goal::Liveness(why) | Goal::ErrorEnd(why) => Some(why.to_owned()),
        })
    }

    /// `concrete`: the producer closed the loop on concrete state equality
    /// ([`crate::TraceDoc::concrete_closure`]); the closing step is then
    /// checked on the concrete states under `VIEW` and `SYMMETRY` as without
    /// them, so neither needs other evidence.
    pub(crate) fn prepare_periodic(
        &mut self,
        ending: &Ending,
        properties: &[String],
        concrete: bool,
    ) -> Result<(), Stop> {
        if !matches!(ending, Ending::Lasso { .. } | Ending::Stuttering) {
            return Err(invalid(
                0,
                Check::Ending,
                "temporal property names require a periodic ending",
            ));
        }
        if !concrete
            && (self.model.view.is_some()
                || self.model.symmetry_reduction.is_some()
                || (self.model.symmetry.is_some() && !self.model.unreduced_symmetry_liveness()))
        {
            return Err(Stop::Unsupported(
                "periodic validation under VIEW or SYMMETRY needs concrete closing-state evidence"
                    .into(),
            ));
        }
        let mut names = BTreeSet::new();
        let mut declared = BTreeSet::new();
        if self
            .model
            .property_claims()
            .iter()
            .any(|p| !declared.insert(&p.name))
        {
            return Err(Stop::Unsupported(
                "split temporal properties with ambiguous repeated names".into(),
            ));
        }
        let mut previous = None;
        for name in properties {
            if name.is_empty() || !names.insert(name) {
                return Err(invalid(
                    0,
                    Check::Ending,
                    "empty or repeated temporal property name",
                ));
            }
            let Some(index) = self
                .model
                .property_claims()
                .iter()
                .position(|p| p.name == *name)
            else {
                return Err(invalid(
                    0,
                    Check::Ending,
                    format!("the model has no temporal property named `{name}`"),
                ));
            };
            if previous.is_some_and(|prior| index <= prior) {
                return Err(invalid(
                    0,
                    Check::Ending,
                    "temporal property names are not in configured order",
                ));
            }
            previous = Some(index);
        }
        let check = |pred: &Pred| {
            crate::temporal::check_periodic_context(self.model, pred).map_err(|error| match error {
                crate::temporal::TemporalError::Interrupted(error) => refused(&error),
                bug @ crate::temporal::TemporalError::Fault(_) => Stop::Fault(bug.to_string()),
                other => Stop::Unsupported(other.to_string()),
            })
        };
        for init in &self.model.init {
            check(&init.pred)?;
        }
        if let Some(next) = &self.model.next {
            check(next)?;
        }
        for p in self
            .model
            .constraints
            .iter()
            .chain(&self.model.action_constraints)
            .chain(&self.model.invariants)
            .chain(&self.model.implied_inits)
            .chain(&self.model.implied_actions)
        {
            check(&p.pred)?;
        }
        for &d in &self.model.assumptions {
            check(&Pred::new(
                self.model.ir.def(d).body,
                self.model.evaluator.scope(d).map_err(|error| {
                    if error.class() == ErrorClass::Interrupted {
                        refused(&error).at(None, Check::Assumption)
                    } else {
                        Stop::open(&error, error.to_string())
                    }
                })?,
            ))?;
        }
        Ok(())
    }

    fn periodic_end(&mut self, trace: &Trace) -> Result<(), Stop> {
        if trace.view_closure {
            return self.view_periodic_end(trace);
        }
        let last = trace.states.len() - 1;
        let back = match trace.ending {
            Ending::Lasso { back_to } => back_to,
            Ending::Stuttering => last,
            _ => return Err(refused(&EvalError::bug("a nonperiodic ending"))),
        };
        let shift_stop = |e| match e {
            crate::temporal::shift::ShiftError::Invalid(why) => invalid(last, Check::Ending, why),
            crate::temporal::shift::ShiftError::Unsupported(why) => Stop::Unsupported(why),
            crate::temporal::shift::ShiftError::Fault(why) => Stop::Fault(why),
        };
        let closing_shift = match (&trace.shift, &trace.ending) {
            (None, _) => None,
            (Some(shift), Ending::Lasso { back_to }) => Some(
                crate::temporal::shift::Closing::new(
                    self.model,
                    &trace.states,
                    *back_to,
                    shift.var,
                    &shift.prefix,
                )
                .map_err(shift_stop)?,
            ),
            (Some(_), _) => {
                return Err(invalid(
                    last,
                    Check::Ending,
                    "a shifted closing needs a lasso ending",
                ));
            }
        };
        let closing = closing_shift
            .as_ref()
            .map_or(&trace.states[back], crate::temporal::shift::Closing::state)
            .clone();
        let stutter = trace.states[last] == closing;
        let step = St::action(trace.states[last].clone(), closing);
        if !stutter {
            self.next(&step, last, "the closing step")?;
            for c in &self.model.action_constraints {
                self.require(&c.pred, &step, last, Check::ActionConstraint, || {
                    format!("ACTION_CONSTRAINT {} is false on the closing step", c.name)
                })?;
            }
        }
        for p in &self.model.implied_actions {
            if stutter && self.allows_stuttering(&p.pred) {
                self.passed += 1;
                continue;
            }
            self.require(&p.pred, &step, last, Check::ImpliedAction, || {
                format!("action property {} is false on the closing step", p.name)
            })?;
        }
        // The closing step passed on the word; now every pass of the loop.
        match closing_shift {
            Some(closing) => {
                let word = closing.prove(self.model).map_err(shift_stop)?;
                self.periodic_properties(
                    trace,
                    back,
                    Some((word.closing(), crate::temporal::LoopProof::Shift(&word))),
                )
            }
            None => self.periodic_properties(trace, back, None),
        }
    }

    /// Whether `pred` is a `[A]_v`, which a step that changes no variable
    /// satisfies whatever `A` and `v` are.
    fn allows_stuttering(&self, pred: &Pred) -> bool {
        matches!(self.model.ir.expr(pred.expr), dive_ir::Expr::StepBox { .. })
    }

    /// Checks the names of the properties that the producer did not evaluate:
    /// each is one of the model's, and not one that the word is to violate.
    fn unevaluated(&self, trace: &Trace) -> Result<(), Stop> {
        let claims = self.model.property_claims();
        for (k, name) in trace.unevaluated.iter().enumerate() {
            let detail = if !claims.iter().any(|claim| claim.name == *name) {
                format!("the model has no temporal property named `{name}`")
            } else if trace.properties.contains(name) {
                format!("temporal property {name} is both violated and not evaluated")
            } else if trace.unevaluated[..k].contains(name) {
                format!("temporal property {name} is twice among those not evaluated")
            } else {
                continue;
            };
            return Err(invalid(0, Check::Ending, detail));
        }
        Ok(())
    }

    /// Whether an earlier state of `trace` than state `k` has state `k`'s
    /// `VIEW` value. Without a `VIEW`, none does.
    fn view_recorded(&self, trace: &Trace, k: usize) -> Result<bool, Stop> {
        let Some(view) = &self.model.view else {
            return Ok(false);
        };
        let ev = &self.model.evaluator;
        let key =
            |s: &State| ev.eval_scoped(&view.pred.scope, view.pred.expr, &St::state(s.clone()));
        let undecided =
            |e: dive_eval::EvalError| Stop::open(&e, format!("evaluating the VIEW: {e}"));
        let here = key(&trace.states[k]).map_err(undecided)?;
        for earlier in &trace.states[..k] {
            let value = key(earlier).map_err(undecided)?;
            if ev.equal_values(&value, &here).map_err(undecided)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The end of a word whose loop closes on the VIEW: its last state is
    /// the closing successor, already checked as an ordinary step. It must
    /// have the loop target's VIEW, the loop must repeat from it
    /// ([`crate::view_cycle`]), and the properties are evaluated with the
    /// last loop step going to it.
    fn view_periodic_end(&mut self, trace: &Trace) -> Result<(), Stop> {
        let n = trace.states.len();
        let Ending::Lasso { back_to } = trace.ending else {
            return Err(refused(&EvalError::bug("a VIEW closure without a lasso")));
        };
        let closing = &trace.states[n - 1];
        let Some(view) = &self.model.view else {
            return Err(refused(&EvalError::bug("a VIEW closure without a VIEW")));
        };
        let ev = &self.model.evaluator;
        let key =
            |s: &State| ev.eval_scoped(&view.pred.scope, view.pred.expr, &St::state(s.clone()));
        let same = (|| {
            let a = key(closing)?;
            let b = key(&trace.states[back_to])?;
            ev.equal_values(&a, &b)
        })()
        .map_err(|e| Stop::open(&e, format!("evaluating the VIEW: {e}")))?;
        if !same {
            return Err(invalid(
                n - 1,
                Check::Ending,
                format!(
                    "the closing state's VIEW is not that of state {} (numbered from 1), where the loop goes back",
                    back_to + 1
                ),
            ));
        }
        let cycle =
            crate::view_cycle::Cycle::prove(self.model, &trace.states[..n - 1], back_to, closing)
                .map_err(|error| Stop::temporal(error, n - 1, Check::Ending))?;
        self.periodic_properties(
            trace,
            back_to,
            Some((closing, crate::temporal::LoopProof::View(&cycle))),
        )
    }

    /// The behavior conjuncts and claimed properties on a periodic word,
    /// with a `VIEW` closing successor and its loop proof when there is one.
    fn periodic_properties(
        &mut self,
        trace: &Trace,
        back: usize,
        view: Option<(&State, crate::temporal::LoopProof<'_>)>,
    ) -> Result<(), Stop> {
        // A conjunct or claim that cannot be decided does not end the replay:
        // a later one can still show that the trace is wrong.
        let mut undecided = None;
        for p in &self.model.temporals {
            let truth = self.temporal_truth(p, trace, back, view);
            match decided(truth, &mut undecided)? {
                Some(true) => self.passed += 1,
                Some(false) => {
                    return Err(invalid(
                        0,
                        Check::Fairness,
                        format!(
                            "behavior temporal conjunct {} is false on this word",
                            p.name
                        ),
                    ));
                }
                None => {}
            }
        }
        for p in self.model.property_claims() {
            if trace.unevaluated.contains(&p.name) {
                continue;
            }
            let truth = self.temporal_truth(p, trace, back, view);
            let Some(holds) = decided(truth, &mut undecided)? else {
                continue;
            };
            let claimed = trace.properties.contains(&p.name);
            if claimed && holds {
                return Err(invalid(
                    0,
                    Check::Temporal,
                    format!("temporal property {} holds on this word", p.name),
                ));
            }
            if !claimed && !holds {
                return Err(invalid(0, Check::Temporal, Failure::omits(&p.name)));
            }
            self.passed += 1;
        }
        self.listed_properties(trace, back, view)?;
        undecided.map_or(Ok(()), |reason| Err(Stop::Unsupported(reason)))
    }

    /// Says what the properties are on the word that its producer lists as not
    /// evaluated. They leave the verdict as it is: the trace claims nothing
    /// about them. A controlled run does not evaluate them. The producer
    /// confirms its word with one first, so that a limit it reaches in these
    /// properties does not take the confirmed word away.
    fn listed_properties(
        &mut self,
        trace: &Trace,
        back: usize,
        view: Option<(&State, crate::temporal::LoopProof<'_>)>,
    ) -> Result<(), Stop> {
        for p in self.model.property_claims() {
            if !trace.unevaluated.contains(&p.name) {
                continue;
            }
            let truth = if self.control.is_some() {
                None
            } else {
                decided(self.temporal_truth(p, trace, back, view), &mut None)?
            };
            let name = &p.name;
            self.notes.insert(match truth {
                Some(false) => format!(
                    "Temporal property {name}, which the trace lists as not evaluated, is false on this word too."
                ),
                Some(true) => format!(
                    "Temporal property {name}, which the trace lists as not evaluated, holds on this word."
                ),
                None => format!(
                    "The trace says nothing about temporal property {name}, which its producer did not evaluate."
                ),
            });
        }
        Ok(())
    }

    /// A `bad-prefix` ending: every state and step passed the safety checks
    /// above; the named claim must be false on every infinite extension.
    fn bad_prefix(&mut self, index: usize, trace: &Trace, last: usize) -> Result<(), Stop> {
        let claim = &self.model.property_claims()[index];
        let (model, states) = (self.model, &trace.states);
        let mut refuted = crate::temporal::refutes_prefix(model, &claim.pred, states);
        if matches!(refuted, Err(crate::temporal::TemporalError::Unsupported(_)))
            && let Ok(true) =
                crate::temporal::refutes_prefix_despite_errors(model, &claim.pred, states)
        {
            self.notes.insert(format!(
                "A part of {} cannot be evaluated on this behavior. Whatever its value, {} is false on every continuation.",
                claim.name, claim.name
            ));
            refuted = Ok(true);
        }
        match refuted {
            Ok(true) => {
                self.passed += 1;
                Ok(())
            }
            Ok(false) => Err(invalid(
                last,
                Check::Temporal,
                format!(
                    "some extension of the prefix may satisfy temporal property {}",
                    claim.name
                ),
            )),
            Err(error) => Err(Stop::temporal(error, last, Check::Temporal)),
        }
    }

    fn temporal_truth(
        &mut self,
        property: &dive_model::Named,
        trace: &Trace,
        back: usize,
        view: Option<(&State, crate::temporal::LoopProof<'_>)>,
    ) -> Result<bool, Stop> {
        // A VIEW closing successor is the word's last state; a shifted one
        // is computed from the word, which ends with the loop.
        let (states, closing, cycle) = match view {
            Some((closing, cycle @ crate::temporal::LoopProof::View(_))) => (
                &trace.states[..trace.states.len() - 1],
                Some(closing),
                Some(cycle),
            ),
            Some((closing, cycle)) => (&trace.states[..], Some(closing), Some(cycle)),
            None => (&trace.states[..], None, None),
        };
        let (model, pred) = (self.model, &property.pred);
        let (truth, missing) =
            crate::temporal::decide_lasso(model, pred, (states, back), (closing, cycle))
                .map_err(|error| Stop::temporal(error, 0, Check::Temporal))?;
        if let Some(error) = missing {
            let place = error.origin().map_or_else(
                || "an unknown position".to_owned(),
                |origin| model.evaluator.location(origin),
            );
            self.notes.insert(format!(
                "A part of {} cannot be evaluated on this word, at {place}: {}. Whatever its value, {} is {} here.",
                property.name,
                error.message(),
                property.name,
                if truth { "true" } else { "false" },
            ));
        }
        Ok(truth)
    }

    fn goal(&self, trace: &Trace, last: usize) -> Result<Goal, Stop> {
        let m = self.model;
        // The numbered check of that name, or the first.
        let find = |list: &[dive_model::Named], name: &str| {
            let number = trace.occurrence.unwrap_or(1);
            let mut same = list.iter().enumerate().filter(|(_, n)| n.name == name);
            same.nth(number.checked_sub(1)?).map(|(i, _)| i)
        };
        let ending = &trace.ending;
        let named = |name: &str| match trace.occurrence {
            None => format!("named `{name}`"),
            Some(n) => format!("number {n} named `{name}`"),
        };
        Ok(match ending {
            Ending::Invariant(name) => Goal::Invariant(find(&m.invariants, name).ok_or_else(|| {
                invalid(last, Check::Ending, format!("the model has no invariant {}", named(name)))
            })?),
            Ending::InvariantError { name, ec } => Goal::InvariantError(
                find(&m.invariants, name).ok_or_else(|| {
                    invalid(last, Check::Ending, format!("the model has no invariant {}", named(name)))
                })?,
                ec.clone(),
            ),
            Ending::Property(name) if last == 0 => {
                Goal::ImpliedInit(find(&m.implied_inits, name).ok_or_else(|| {
                    invalid(
                        last,
                        Check::Ending,
                        format!("the model has no implied initial predicate {}, and a one-state trace cannot violate an action property", named(name)),
                    )
                })?)
            }
            Ending::Property(name) => Goal::ImpliedAction(find(&m.implied_actions, name).ok_or_else(|| {
                invalid(last, Check::Ending, format!("the model has no action property {}", named(name)))
            })?),
            Ending::Deadlock => {
                if !m.settings.check_deadlock {
                    return Err(invalid(
                        last,
                        Check::Ending,
                        "the model does not check for deadlock (CHECK_DEADLOCK FALSE or -deadlock)",
                    ));
                }
                Goal::Deadlock
            }
            Ending::Terminal => {
                if m.settings.check_deadlock {
                    return Err(invalid(
                        last,
                        Check::Ending,
                        "a terminal ending needs deadlock checking off; with it on, a state with no successor is a deadlock",
                    ));
                }
                Goal::Terminal
            }
            Ending::Behavior => Goal::Behavior,
            Ending::TemporalStateError { .. } | Ending::TableauSuccessorError { .. }
            | Ending::InitialTemporalError { .. } => {
                Goal::TemporalStateError
            }
            Ending::NextStateError { .. } | Ending::EvaluationError { .. } | Ending::TemporalSourceError { .. }
                | Ending::ViewSourceError { .. }
                    | Ending::CandidateStateError { .. } | Ending::PartialNext { .. } | Ending::PartialInit { .. } => Goal::NextStateError,
            Ending::Lasso { back_to } => {
                if *back_to > last {
                    return Err(invalid(last, Check::Shape, format!("the lasso loops back to state {back_to}, past the end")));
                }
                Goal::Liveness("liveness: the steps and the loop back (unless noted) were checked, but named temporal-property claims are missing")
            }
            Ending::Stuttering => Goal::Liveness("liveness: the steps were checked, but named temporal-property claims are missing"),
            Ending::BadPrefix(name) => Goal::BadPrefix(find(m.property_claims(), name).ok_or_else(|| {
                invalid(last, Check::Ending, format!("the model has no temporal property named `{name}`"))
            })?),
            Ending::Assertion | Ending::Error { .. } => Goal::ErrorEnd("the steps were checked, but no check of the last state raises the claimed error, and the validator does not evaluate Next for its successors"),
        })
    }

    fn assumptions(&mut self) -> Result<(), Stop> {
        // Binding and ASSUME remain explicit uninterruptible units. This
        // thread-owned frame restores control on every return/unwind without
        // disabling another evaluator or any worker's installed capability.
        let _assumptions = if self.control.is_some()
            && !self.endpoint_prepared
            && matches!(self.assumption_control, AssumptionControl::Unit)
        {
            Some(
                self.model
                    .evaluator
                    .host_control(None)
                    .map_err(Stop::ControlConflict)?,
            )
        } else {
            None
        };
        match self.model.check_assumptions() {
            AssumptionOutcome::AllTrue => {
                self.passed += 1;
                Ok(())
            }
            AssumptionOutcome::False { message, .. } => Err(invalid(0, Check::Assumption, message)),
            AssumptionOutcome::Error { error, message, .. } => match error.class() {
                ErrorClass::Eval => Err(invalid(0, Check::Assumption, message)),
                _ => Err(self.evaluation_refusal(&error, None, Check::Assumption)),
            },
        }
    }

    /// Tells the search whether the check about to run was judged free of
    /// draws ([`crate::choices::Search::seal`]).
    fn seal(&self, sealed: bool) {
        if let Some(choices) = &self.host.choices {
            choices.seal(sealed);
        }
    }

    /// Whether `pred` can draw or otherwise act on the host, by the model's
    /// effects or through a lazy value its context holds.
    fn foreseen(&self, pred: &Pred) -> bool {
        let m = self.model;
        m.ir.node(pred.expr)
            .effects
            .intersects(dive_ir::Effects::IMPURE)
            || m.evaluator.scope_has_effects(&pred.scope)
    }

    fn next(&mut self, step: &St, k: usize, what: &str) -> Result<(), Stop> {
        let Some(next) = &self.model.next else {
            return Err(invalid(
                k,
                Check::Next,
                "the model has no next-state relation, so a trace has one state",
            ));
        };
        self.seal(!self.foreseen(next));
        let result = self.next_step(next, step, k, what);
        self.seal(false);
        result
    }

    /// Whether a register was used before `Init`, by an `ASSUME` or a constant
    /// definition, and `Init` itself reads none. The host refuses a read that
    /// a constant's binding hides.
    fn init_ignores_registers(&self) -> bool {
        let m = self.model;
        self.host.register_used.load(Ordering::Relaxed)
            && !m.init.iter().any(|init| {
                m.ir.node(init.pred.expr)
                    .effects
                    .intersects(dive_ir::Effects::LIVE_TLCGET)
            })
    }

    /// Judges the first state by `operation`, the construction of `Init`, or
    /// by the predicates where the construction gives no answer and registers
    /// are of no matter.
    fn initial_member(
        &mut self,
        operation: Result<Option<bool>, EvalError>,
        state: &State,
    ) -> Result<(), Stop> {
        let undecided = match &operation {
            Ok(member) => member.is_none(),
            Err(error) => error.is_not_enumerable(),
        };
        if undecided && self.init_ignores_registers() {
            return self.initial_predicate(state);
        }
        match operation {
            Ok(Some(true)) => {
                self.passed += 1;
                Ok(())
            }
            Ok(Some(false)) => Err(invalid(
                0,
                Check::Init,
                "the first state is outside the independent Init relation",
            )),
            Ok(None) => {
                self.init_incomplete = !self
                    .host
                    .choices
                    .as_ref()
                    .is_some_and(|choices| choices.drew());
                let error = EvalError::unsupported(crate::initial::UNSUPPORTED);
                Err(self.evaluation_refusal(&error, Some(0), Check::Init))
            }
            Err(error) if error.class() == ErrorClass::Eval => {
                // TLC's Init construction cannot enumerate an infinite set;
                // membership in Init is then decided on the given state by
                // the predicate path (D-040).
                if error.is_not_enumerable() && !self.host.register_used.load(Ordering::Relaxed) {
                    self.init_incomplete = true;
                }
                Err(Stop::Unsupported(format!(
                    "the validator cannot evaluate Init: {error}"
                )))
            }
            Err(error) => Err(self.evaluation_refusal(&error, Some(0), Check::Init)),
        }
    }

    /// Checks each initial predicate on `state`, with registers as after
    /// start-up: a read is refused and a write has no effect.
    fn initial_predicate(&mut self, state: &State) -> Result<(), Stop> {
        let m = self.model;
        self.host.startup.store(false, Ordering::Relaxed);
        self.host.predicate_init.store(true, Ordering::Relaxed);
        let initial = St::initial(state.clone());
        for init in &m.init {
            self.require(&init.pred, &initial, 0, Check::Init, || {
                format!(
                    "the initial predicate {} is false in the first state",
                    m.location(&init.pred)
                )
            })?;
        }
        Ok(())
    }

    fn next_step(&mut self, next: &Pred, step: &St, k: usize, what: &str) -> Result<(), Stop> {
        let m = self.model;
        if let Some(choices) = &self.host.choices
            && m.ir
                .node(next.expr)
                .effects
                .intersects(dive_ir::Effects::IMPURE.union(dive_ir::Effects::OPEN))
        {
            let (StateRef::Vals(source), StateRef::Vals(target)) = (&step.s0, &step.s1) else {
                return Err(Stop::Unsupported(
                    "independent random Next needs complete source/target rows".into(),
                ));
            };
            self.host
                .level
                .store(i64::try_from(k).unwrap_or(i64::MAX), Ordering::Relaxed);
            match crate::initial::next(m, source, target, choices) {
                Ok(Some(true)) => {
                    self.passed += 1;
                    return Ok(());
                }
                Ok(Some(false)) => {
                    return Err(invalid(
                        k,
                        Check::Next,
                        "the step is outside the independent ordered Next relation",
                    ));
                }
                Ok(None) => {}
                Err(error) => return Err(self.evaluation_refusal(&error, Some(k), Check::Next)),
            }
        }
        // Structural decline happens before evaluation. This older predicate
        // path may retain different action LET/argument caches, so it may not
        // grant random support after the independent operation declined.
        self.host.predicate_next.store(true, Ordering::Relaxed);
        let result = self.require(next, step, k, Check::Next, || {
            format!(
                "{what} does not satisfy the next-state relation {}",
                m.location(next)
            )
        });
        self.host.predicate_next.store(false, Ordering::Relaxed);
        if matches!(result, Err(Stop::Invalid(_)))
            && self.raised.is_some()
            && !self.foreseen(next)
            && self.generates(next, step, k)?
        {
            self.passed += 1;
            return Ok(());
        }
        result
    }

    /// Whether generating the successors of the step's source gives its
    /// target. `x' = e` assigns `x'` there, so a disjunct whose value has
    /// another type than the target's is only another successor, while the
    /// comparison in the predicate `Next` raises an error.
    ///
    /// A breadth-first search generates every successor of a state, so an
    /// error ends it before it goes on from there. Simulation expands the one
    /// action it drew: an error in another action says nothing about the
    /// step. If no action gives the target and one of them fails, the step is
    /// neither confirmed nor refuted.
    fn generates(&mut self, next: &Pred, step: &St, k: usize) -> Result<bool, Stop> {
        let m = self.model;
        if self.producer == Producer::Search || m.actions.is_empty() {
            let action = m
                .evaluator
                .predicate_in(
                    &next.scope,
                    next.expr,
                    dive_ir::actions::ActionName::Unnamed,
                    m.init.len(),
                )
                .map_err(|error| self.evaluation_refusal(&error, Some(k), Check::Next))?;
            // The search stops at an error before it reaches the target.
            return Ok(self.action_generates(&action, step, k)?.unwrap_or(false));
        }
        let mut failed = None;
        for action in &m.actions {
            match self.action_generates(action, step, k)? {
                Ok(true) => return Ok(true),
                Ok(false) => {}
                Err(error) => failed = failed.or(Some((action, error))),
            }
        }
        failed.map_or(Ok(false), |(action, error)| {
            Err(Stop::Unsupported(format!(
                "no action of Next gives the step into state {k}, and {} has no value there: {}",
                action.label(),
                error.message()
            )))
        })
    }

    /// Whether `action` generates the step's target from its source, or the
    /// evaluation error that ends the generation before it does.
    fn action_generates(
        &mut self,
        action: &dive_eval::next::Action,
        step: &St,
        k: usize,
    ) -> Result<Result<bool, EvalError>, Stop> {
        let m = self.model;
        let (StateRef::Vals(source), StateRef::Vals(target)) = (&step.s0, &step.s1) else {
            return Ok(Ok(false));
        };
        // The source, state k - 1, is at level k.
        self.host.set_replay_level(k);
        let diameter = self
            .host
            .stops
            .diameter
            .swap(self.trace_number, Ordering::Relaxed);
        let mut found = false;
        let mut stopped = None;
        let outcome = m
            .evaluator
            .next_states(action, source, 0, &mut |successor| {
                if let Err(stop) = self.poll(Some(k), Some(Check::Next)) {
                    stopped = Some(stop);
                    return dive_eval::next::Flow::Stop;
                }
                found = successor.state.iter().eq(target.iter());
                if found {
                    dive_eval::next::Flow::Stop
                } else {
                    dive_eval::next::Flow::Continue
                }
            });
        self.host.stops.diameter.store(diameter, Ordering::Relaxed);
        if let Some(stop) = stopped {
            return Err(stop);
        }
        match outcome {
            Ok(_) => Ok(Ok(found)),
            Err(failed) if failed.error.class() == ErrorClass::Eval => Ok(Err(failed.error)),
            Err(failed) => Err(self.evaluation_refusal(&failed.error, Some(k), Check::Next)),
        }
    }

    /// The label's definition must hold on the step, if it can be checked.
    /// TLC labels a step with the definition its action was split from, and
    /// that action implies the definition's body.
    fn label(&mut self, name: &str, step: &St, k: usize) -> Result<(), Stop> {
        let m = self.model;
        let ev = &m.evaluator;
        let Some(d) = m.ir.root_def(name) else {
            self.notes.insert(format!(
                "label `{name}` names no definition of the root module; not checked"
            ));
            return Ok(());
        };
        let d = ev.redirected(d);
        if !m.ir.def(d).params.is_empty() || ev.is_value_override(d) {
            self.notes.insert(format!(
                "label `{name}` names an operator with parameters; not checked"
            ));
            return Ok(());
        }
        // The step itself was checked against Next with its draws chosen by
        // the search; evaluating the action again would draw anew.
        if self.host.choices.is_some()
            && m.ir
                .node(m.ir.def(d).body)
                .effects
                .intersects(dive_ir::Effects::IMPURE)
        {
            self.notes.insert(format!(
                "label `{name}` draws at random, so it is not evaluated again on its own; not checked"
            ));
            return Ok(());
        }
        let r = ev.eval_def(d, step);
        match r {
            Ok(Value::Bool(true)) => {
                self.passed += 1;
                Ok(())
            }
            Ok(Value::Bool(false)) => Err(invalid(
                k,
                Check::Label,
                format!("the step is labeled `{name}`, but `{name}` is false on it"),
            )),
            Err(error)
                if error.class() == ErrorClass::Bug
                    || (error.class() == ErrorClass::ResourceLimit && self.endpoint_prepared) =>
            {
                Err(self.evaluation_refusal(&error, Some(k), Check::Label))
            }
            Err(error) if error.class() == ErrorClass::Interrupted => {
                Err(refused(&error).at(Some(k), Check::Label))
            }
            _ => {
                self.notes.insert(format!(
                    "label `{name}` could not be evaluated on its own; not checked"
                ));
                Ok(())
            }
        }
    }

    /// The entry the claim is about: `i` when the trace numbers it. Otherwise
    /// the trace gives only a name, as TLC's documents do, and claims that
    /// the check the search stops at has it: the first of that name that
    /// fails at `st`, or `i` when none does. [`Self::claimed`] then requires
    /// every earlier check to hold, so no other entry can be meant.
    fn meant(
        &mut self,
        list: &[dive_model::Named],
        i: usize,
        trace: &Trace,
        st: &St,
        k: usize,
        check: Check,
    ) -> Result<usize, Stop> {
        if trace.occurrence.is_some() {
            return Ok(i);
        }
        for (j, p) in list.iter().enumerate().skip(i) {
            if p.name == list[i].name && !self.holds(&p.pred, st, k, check, Some(false))? {
                return Ok(j);
            }
        }
        Ok(i)
    }

    /// [`Self::meant`] for an evaluation error of the invariant named as
    /// `i` is: the first of that name that has no Boolean value at `st`.
    fn first_unevaluated(&mut self, i: usize, st: &St, k: usize) -> Result<usize, Stop> {
        let m = self.model;
        let list = &m.invariants;
        let mut same = (i..list.len()).filter(|&j| list[j].name == list[i].name);
        if same.clone().count() == 1 {
            return Ok(i);
        }
        self.host
            .level
            .store(i64::try_from(k + 1).unwrap_or(i64::MAX), Ordering::Relaxed);
        for j in same.by_ref() {
            match self.model.eval(&list[j].pred, st) {
                Ok(Value::Bool(_)) => {}
                Err(error) if error.class() != ErrorClass::Eval => {
                    return Err(self.evaluation_refusal(&error, Some(k), Check::Invariant));
                }
                Ok(_) | Err(_) => return Ok(j),
            }
        }
        Ok(i)
    }

    /// The claimed invariant or property: those listed before it hold, it
    /// does not.
    fn claimed(
        &mut self,
        list: &[dive_model::Named],
        i: usize,
        st: &St,
        k: usize,
        check: Check,
        what: &str,
    ) -> Result<(), Stop> {
        for earlier in &list[..i] {
            self.require(&earlier.pred, st, k, check, || {
                format!("{what} {} is also false here and comes first in the configuration, so it would be reported instead of {}", earlier.name, list[i].name)
            })?;
        }
        let p = &list[i];
        if self.holds(&p.pred, st, k, check, Some(false))? {
            return Err(invalid(
                k,
                Check::Ending,
                format!(
                    "{what} {} holds at the end of the trace, so the trace does not violate it",
                    p.name
                ),
            ));
        }
        self.passed += 1;
        Ok(())
    }

    fn require(
        &mut self,
        pred: &Pred,
        st: &St,
        k: usize,
        check: Check,
        detail: impl FnOnce() -> String,
    ) -> Result<(), Stop> {
        if self.holds(pred, st, k, check, Some(true))? {
            self.passed += 1;
            Ok(())
        } else {
            Err(invalid(k, check, detail()))
        }
    }

    /// The checks of an initial state on which a temporal property fails, up to
    /// the first that is false. TLC queues that state too, and evaluates the
    /// temporal properties on it before it reports the violation. Each check
    /// before it still needs a value: an error there ends the check first.
    fn initial_predicates(&mut self, here: &St) -> Result<(), Stop> {
        let m = self.model;
        let invariants = m.invariants.iter().map(|inv| (inv, Check::Invariant));
        let properties = m.implied_inits.iter().map(|p| (p, Check::ImpliedInit));
        for (named, check) in invariants.chain(properties) {
            if !self.holds(&named.pred, here, 0, check, None)? {
                break;
            }
            self.passed += 1;
        }
        Ok(())
    }

    /// The named final invariant raises the claimed underlying error. All
    /// earlier invariants still have to hold, in configuration order.
    fn invariant_error(&mut self, i: usize, ec: &str, st: &St, k: usize) -> Result<(), Stop> {
        let m = self.model;
        for earlier in &m.invariants[..i] {
            self.require(&earlier.pred, st, k, Check::Invariant, || {
                format!(
                    "invariant {} comes before {}, so it would decide first",
                    earlier.name, m.invariants[i].name
                )
            })?;
        }
        let named = &m.invariants[i];
        self.host
            .level
            .store(i64::try_from(k + 1).unwrap_or(i64::MAX), Ordering::Relaxed);
        let actual = match m.eval(&named.pred, st) {
            Err(error) if error.class() == ErrorClass::Eval => error.ec(),
            Err(error) => return Err(self.evaluation_refusal(&error, Some(k), Check::Invariant)),
            // Checking an invariant requires a boolean, so a non-boolean
            // result independently establishes TLC_EXPECTED_VALUE.
            Ok(value) if !matches!(value, Value::Bool(_)) => dive_eval::Ec::ExpectedValue,
            Ok(_) => {
                return Err(invalid(
                    k,
                    Check::Ending,
                    format!(
                        "invariant {} does not raise the claimed evaluation error",
                        named.name
                    ),
                ));
            }
        };
        if actual.name() != ec {
            return Err(invalid(
                k,
                Check::Ending,
                format!(
                    "invariant {} raises {}, not the claimed {ec}",
                    named.name,
                    actual.name()
                ),
            ));
        }
        self.passed += 1;
        Ok(())
    }

    // TLC first evaluates model constraints, stopping at their first false
    // result, then still checks invariants and implied properties on an excluded
    // candidate. A false constraint is admissible only for the last state of a
    // safety ending, or of an error ending while a later check of that state
    // may raise the error; the result says whether the constraints admit the
    // state. An error while
    // evaluating a constraint decides earlier and must never be skipped, even
    // for invariants.
    fn constraints(
        &mut self,
        here: &St,
        step: Option<&St>,
        state: usize,
        allow_excluded: bool,
    ) -> Result<bool, Stop> {
        let needs = (!allow_excluded).then_some(true);
        for constraint in &self.model.constraints {
            if !self.holds(&constraint.pred, here, state, Check::Constraint, needs)? {
                return if allow_excluded {
                    Ok(false)
                } else {
                    Err(invalid(
                        state,
                        Check::Constraint,
                        format!(
                            "CONSTRAINT {} is false; only a checked terminal invariant or property may lie outside the model",
                            constraint.name,
                        ),
                    ))
                };
            }
        }
        if let Some(step) = step {
            for constraint in &self.model.action_constraints {
                if !self.holds(
                    &constraint.pred,
                    step,
                    state,
                    Check::ActionConstraint,
                    needs,
                )? {
                    return if allow_excluded {
                        Ok(false)
                    } else {
                        Err(invalid(
                            state,
                            Check::ActionConstraint,
                            format!(
                                "ACTION_CONSTRAINT {} is false; only a checked terminal invariant or property may lie outside the model",
                                constraint.name,
                            ),
                        ))
                    };
                }
            }
        }
        Ok(true)
    }

    /// A deadlock or terminal state of a next-state relation that draws
    /// ([`crate::choices`]). The last state's successors are generated once,
    /// each random call taking the value the trace records for it, so every
    /// call has one value on every branch. The ending stands when each call
    /// had a recorded value its operator can return, none is left over and
    /// nothing was generated. [`DrawnEnding::Declined`] leaves the ending to
    /// `ENABLED`: the relation does not draw, or no search replays draws.
    fn drawn_ending(
        &mut self,
        next: &Pred,
        state: &crate::State,
        last: usize,
        what: &str,
    ) -> Result<DrawnEnding, Stop> {
        let m = self.model;
        let Some(choices) = self.host.choices.clone() else {
            return Ok(DrawnEnding::Declined);
        };
        if m.actions.is_empty()
            || !m
                .ir
                .node(next.expr)
                .effects
                .intersects(dive_ir::Effects::IMPURE)
        {
            return Ok(DrawnEnding::Declined);
        }
        // The last state is the source: its level, as for a step out of it.
        let level = last.saturating_add(1);
        choices.begin_ending(crate::draw_scope::scopes(m));
        // The calls made before a successor was generated, and an error.
        let mut successor = None;
        let mut error = None;
        for (index, action) in m.actions.iter().enumerate() {
            if let Err(stop) = self.poll(Some(last), Some(Check::Ending)) {
                choices.finish_ending(m.actions.len());
                return Err(stop);
            }
            self.host.set_replay_level(level);
            choices.ending_action(index);
            let mut sink = |_: &dive_eval::next::Successor<'_>| {
                successor = Some(choices.ending_calls());
                dive_eval::next::Flow::Stop
            };
            let outcome = m.evaluator.next_states(action, state, 0, &mut sink);
            if let Err(failed) = outcome {
                error = Some(failed.error);
                break;
            }
            if successor.is_some() {
                break;
            }
        }
        let replayed = choices.finish_ending(m.actions.len());
        let undecided = |run: &mut Self, why: String| {
            run.notes.insert(why);
            Ok(DrawnEnding::Decided(Some(
                DRAWN_DEADLOCK_UNSUPPORTED.to_owned(),
            )))
        };
        if let Some(why) = replayed.failure {
            return undecided(self, format!("Deadlock replay: {why}"));
        }
        if let Some(error) = error {
            return Err(self.evaluation_refusal(&error, Some(last), Check::Ending));
        }
        match successor {
            // No draw was made before it: no result of any call removes it.
            Some(0) => {
                return Err(invalid(
                    last,
                    Check::Ending,
                    format!("the claimed {what} has a successor"),
                ));
            }
            Some(_) => {
                return undecided(
                    self,
                    format!(
                        "Deadlock replay: the claimed {what} has a successor for the recorded draws"
                    ),
                );
            }
            None => {}
        }
        if replayed.leftover {
            return undecided(
                self,
                "Deadlock replay: a recorded draw was not used by any call".to_owned(),
            );
        }
        if m.has_runtime_names() {
            return Ok(DrawnEnding::Decided(Some(
                crate::RUNTIME_NAMES_UNSUPPORTED.to_owned(),
            )));
        }
        if replayed.calls > 0 {
            self.notes.insert(format!("The {what} holds for the draws the trace records for the last state (`ending_draws`); another result of a random operator may allow a step"));
        }
        Ok(DrawnEnding::Decided(None))
    }

    /// A check past the first state, or the deadlock query, read
    /// `TLCGet("level")` at a state's position. The claim stands only if
    /// every state of the trace is discovered by TLC's breadth-first search
    /// at its position's level ([`crate::bfs_level`]); `None` when it is.
    fn bfs_levels(
        &mut self,
        trace: &Trace,
        last: usize,
        mode: Last,
    ) -> Result<Option<String>, Stop> {
        self.poll(Some(last), Some(Check::Ending))?;
        self.host.set_witnesses(None);
        let proof = crate::bfs_level::prove(
            self.model,
            &self.host,
            &trace.states[..=last],
            mode,
            self.control.as_deref(),
        );
        self.host.set_replay_level(last + 1);
        self.bfs_outcome(proof, last)
    }

    /// What a level proof's result means for the trace.
    fn bfs_outcome(
        &mut self,
        proof: Result<crate::bfs_level::Levels, EvalError>,
        last: usize,
    ) -> Result<Option<String>, Stop> {
        match proof {
            Ok(crate::bfs_level::Levels::Proven) => Ok(None),
            Ok(
                crate::bfs_level::Levels::Seen { .. }
                | crate::bfs_level::Levels::New
                | crate::bfs_level::Levels::Excluded,
            ) => Ok(Some(format!(
                "{PATH_LEVEL}: a seen-state proof answered a level proof"
            ))),
            Ok(crate::bfs_level::Levels::Mismatch { state, level }) => Err(invalid(
                state,
                Check::Ending,
                match level {
                    Some(level) => format!(
                        "breadth-first search discovers this state at level {level}, not at its position's level {}, so the trace reads the wrong TLCGet(\"level\")",
                        state + 1
                    ),
                    None => format!(
                        "breadth-first search does not discover this state by level {}, its position's level, so the trace reads the wrong TLCGet(\"level\")",
                        state + 1
                    ),
                },
            )),
            Ok(crate::bfs_level::Levels::Unproven(why)) => Ok(Some(format!("{PATH_LEVEL}: {why}"))),
            Err(error) => Err(self.evaluation_refusal(&error, Some(last), Check::Ending)),
        }
    }

    /// An action-property trace whose last state falsifies the invariants
    /// `falsified` (indices), each of which reads `TLCGet("level")`. TLC
    /// checks invariants only on a successor it has not recorded, so the
    /// trace stands only if breadth-first search recorded the last state no
    /// later than its source's level, through a step the constraints admit,
    /// and every invariant holds on it at that discovery level, where TLC
    /// checked them. A state the search first reaches at the successor's
    /// own level is not accepted: whether TLC recorded it before this step
    /// depends on its queue order. `None` when the trace stands.
    fn seen_last(
        &mut self,
        trace: &Trace,
        last: usize,
        falsified: &[usize],
    ) -> Result<Option<String>, Stop> {
        let m = self.model;
        let names = || {
            falsified
                .iter()
                .map(|&index| m.invariants[index].name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        };
        self.poll(Some(last), Some(Check::Ending))?;
        self.host.set_witnesses(None);
        let proof = crate::bfs_level::prove(
            m,
            &self.host,
            &trace.states[..=last],
            Last::Seen,
            self.control.as_deref(),
        );
        self.host.set_replay_level(last + 1);
        let level = match proof {
            Ok(crate::bfs_level::Levels::Seen { level }) => level,
            Ok(crate::bfs_level::Levels::New) => {
                return Err(invalid(
                    last,
                    Check::Invariant,
                    format!(
                        "invariant {} fails here, and breadth-first search does not record this state before level {}, so TLC would check it and stop at this state",
                        names(),
                        last + 1
                    ),
                ));
            }
            Ok(crate::bfs_level::Levels::Excluded) => {
                return Err(invalid(
                    last,
                    Check::Invariant,
                    format!(
                        "invariant {} fails here, and the constraints exclude the step into this state, so TLC would check it and stop at this state",
                        names()
                    ),
                ));
            }
            Ok(crate::bfs_level::Levels::Proven) => {
                return Ok(Some(format!(
                    "{PATH_LEVEL}: the seen-state proof did not decide"
                )));
            }
            other => return self.bfs_outcome(other, last),
        };
        // TLC checked every invariant when it first recorded the state.
        let here = St::state(trace.states[last].clone());
        for inv in &m.invariants {
            self.host.set_replay_level(level);
            let holds = match m.eval(&inv.pred, &here) {
                Ok(Value::Bool(b)) => b,
                Ok(_) => false,
                Err(e) if e.class() == ErrorClass::Eval => false,
                Err(e) => return Err(self.evaluation_refusal(&e, Some(last), Check::Invariant)),
            };
            if !holds {
                self.host.set_replay_level(last + 1);
                return Err(invalid(
                    last,
                    Check::Invariant,
                    format!(
                        "invariant {} does not hold on this state at level {level}, where breadth-first search first records it, so the search would have stopped there",
                        inv.name
                    ),
                ));
            }
            self.passed += 1;
        }
        self.host.set_replay_level(last + 1);
        Ok(None)
    }

    /// A simulation deadlock. TLC's simulator keeps only the successors that
    /// satisfy every `CONSTRAINT` and then every `ACTION_CONSTRAINT`, stopping
    /// at the first false one (`SimulationWorker.addElement`, `isInModel` and
    /// `isInActions`), and reports a deadlock when none is kept. Every
    /// successor of the last state is regenerated here; the claim stands only
    /// if each one falls outside the model. Constraints see the successor's
    /// level, action constraints and generation the last state's.
    /// A terminal sample (`what` is `terminal state`) is checked the same
    /// way: TLC's simulator ends the trace there when deadlock checking is
    /// off. TLC's simulator also checks invariants and `[][A]_v` parts on
    /// every generated successor before the constraints exclude it, so each
    /// regenerated successor must satisfy them too.
    fn sampled_deadlock(
        &mut self,
        state: &crate::State,
        last: usize,
        what: &str,
    ) -> Result<Option<String>, Stop> {
        let m = self.model;
        if m.next.is_none() || m.actions.is_empty() {
            return Ok(Some(DEADLOCK_UNSUPPORTED.to_owned()));
        }
        let source_level = last.saturating_add(1);
        let mut ordinal = 0u64;
        for action in &m.actions {
            self.poll(Some(last), Some(Check::Ending))?;
            let host = &self.host;
            host.set_replay_level(source_level);
            let mut found = None;
            let mut sink = |candidate: &dive_eval::next::Successor<'_>| {
                if !candidate.complete() {
                    found = Some(Found::Incomplete);
                    return dive_eval::next::Flow::Stop;
                }
                let successor: crate::State = candidate.state.iter().cloned().collect();
                let here = St::state(successor.clone());
                let step = St::action(state.clone(), successor);
                let decision = admitted(m, host, &here, &step, source_level);
                // Generation continues at the last state's level.
                host.set_replay_level(source_level);
                match decision {
                    Ok(false) => dive_eval::next::Flow::Continue,
                    Ok(true) => {
                        found = Some(Found::Inside);
                        dive_eval::next::Flow::Stop
                    }
                    Err(other) => {
                        found = Some(other);
                        dive_eval::next::Flow::Stop
                    }
                }
            };
            let outcome = m.evaluator.next_states(action, state, ordinal, &mut sink);
            match outcome {
                Ok(o) => ordinal = ordinal.saturating_add(o.emitted),
                Err(e) => {
                    return Err(match e.error.class() {
                        ErrorClass::Eval => invalid(
                            last,
                            Check::Ending,
                            format!(
                                "generating a successor of the claimed {what} fails: {}",
                                e.error.message()
                            ),
                        ),
                        _ => self.evaluation_refusal(&e.error, Some(last), Check::Ending),
                    });
                }
            }
            if let Some(found) = found {
                return Err(self.refuted_ending(found, last, what));
            }
        }
        if m.has_runtime_names() {
            return Ok(Some(crate::RUNTIME_NAMES_UNSUPPORTED.to_owned()));
        }
        self.notes.insert(format!("Simulation {what}: every successor of the last state lies outside the model's constraints and satisfies its invariants and action properties, so TLC's simulator keeps none"));
        Ok(None)
    }

    /// An evaluation error that stopped a simulation on the step out of the
    /// last state. The state's successors are regenerated, and the
    /// constraints read on each as TLC's simulator reads them; the claim
    /// stands when one of these has no value. A set that only this evaluator
    /// cannot enumerate confirms nothing.
    fn sampled_error(&mut self, state: &crate::State, last: usize) -> Result<Option<String>, Stop> {
        const UNCONFIRMED: &str =
            "no step out of the last state has the evaluation error the simulation met";
        let m = self.model;
        if m.next.is_none() || m.actions.is_empty() {
            return Ok(Some(UNCONFIRMED.to_owned()));
        }
        let _diameter = DiameterScope::enter(&self.host, self.trace_number);
        let source_level = last.saturating_add(1);
        let mut ordinal = 0u64;
        for action in &m.actions {
            self.poll(Some(last), Some(Check::Ending))?;
            let host = &self.host;
            host.set_replay_level(source_level);
            let mut met = None;
            let mut sink = |candidate: &dive_eval::next::Successor<'_>| {
                if !candidate.complete() {
                    return dive_eval::next::Flow::Continue;
                }
                let successor: crate::State = candidate.state.iter().cloned().collect();
                let here = St::state(successor.clone());
                let step = St::action(state.clone(), successor);
                let read = inside(m, host, &here, &step, source_level);
                // Generation continues at the last state's level.
                host.set_replay_level(source_level);
                match read {
                    Ok(_) => dive_eval::next::Flow::Continue,
                    Err(found) => {
                        met = Some(found);
                        dive_eval::next::Flow::Stop
                    }
                }
            };
            let outcome = m.evaluator.next_states(action, state, ordinal, &mut sink);
            let error = match (met, outcome) {
                (Some(Found::Error(error)), _) => error,
                (Some(_), _) => return Ok(self.confirmed_error()),
                (None, Err(e)) => e.error,
                (None, Ok(o)) => {
                    ordinal = ordinal.saturating_add(o.emitted);
                    continue;
                }
            };
            if error.class() != ErrorClass::Eval {
                return Err(self.evaluation_refusal(&error, Some(last), Check::Ending));
            }
            if !error.is_not_enumerable() && !error.is_in_lazy_elements() {
                return Ok(self.confirmed_error());
            }
        }
        Ok(Some(UNCONFIRMED.to_owned()))
    }

    fn confirmed_error(&mut self) -> Option<String> {
        if self.model.has_runtime_names() {
            return Some(crate::RUNTIME_NAMES_UNSUPPORTED.to_owned());
        }
        self.notes.insert(
            "Simulation error: a step out of the last state, or a constraint on it, has no value"
                .to_owned(),
        );
        None
    }

    /// Why a regenerated successor refutes a claimed simulation ending.
    fn refuted_ending(&mut self, found: Found, last: usize, what: &str) -> Stop {
        let detail = match found {
            Found::Inside => {
                format!("the claimed {what} has a successor that satisfies every constraint")
            }
            Found::Violates(name) => format!(
                "the claimed {what} has a successor that violates {name}, which TLC's simulator reports before the constraints exclude it"
            ),
            Found::Incomplete => {
                format!("the claimed {what} has a successor that does not assign every variable")
            }
            Found::NotBoolean(detail) => {
                return self.undecided(last, Check::Ending, detail, Fault::NotBoolean);
            }
            Found::Error(e) => {
                if e.class() != ErrorClass::Eval {
                    return self.evaluation_refusal(&e, Some(last), Check::Ending);
                }
                let detail = format!(
                    "evaluating a constraint or property on a successor of the claimed {what} fails: {}",
                    e.message()
                );
                return self.undecided(last, Check::Ending, detail, without_value(&e));
            }
        };
        invalid(last, Check::Ending, detail)
    }

    /// [`invalid`] for a check that did not decide its predicate.
    fn undecided(
        &mut self,
        state: usize,
        check: Check,
        detail: String,
        fault: fn(String) -> Fault,
    ) -> Stop {
        let fault = fault(detail.clone());
        let failure = Failure {
            state,
            check,
            detail,
        };
        self.undecided = Some((failure.clone(), fault));
        Stop::Invalid(failure)
    }

    fn evaluation_refusal(
        &mut self,
        error: &EvalError,
        state: Option<usize>,
        check: Check,
    ) -> Stop {
        // Plain finite validation keeps its closed report channel. The
        // fallible endpoint path retains original resource/bug transport separately
        // and intercepts it before constructing any ValidationReport.
        if self.endpoint_prepared
            && matches!(error.class(), ErrorClass::ResourceLimit | ErrorClass::Bug)
        {
            self.endpoint_exception = Some((error.clone(), state, check));
        }
        refused(error).at(state, check)
    }

    /// Why `trace`'s recorded simulation trace number cannot be one of its
    /// run's: the bound run config names fewer traces. `None` when it fits,
    /// or when no bound trace count is known.
    fn trace_number_beyond_run(&self, trace: &Trace) -> Option<String> {
        let number = trace.trace_number.filter(|_| trace.simulation)?;
        let dive_eval::RunMode::Simulate(simulation) = self.host.config()?.mode else {
            return None;
        };
        let traces = simulation.traces.filter(|&traces| traces >= 0)?;
        (!i64::try_from(number).is_ok_and(|number| number <= traces))
            .then(|| format!("the trace claims to be trace {number} of a run of {traces} traces"))
    }

    /// The value of a check. `needs` is the one the trace needs, `None` when it
    /// may be either.
    fn holds(
        &mut self,
        pred: &Pred,
        st: &St,
        k: usize,
        check: Check,
        needs: Option<bool>,
    ) -> Result<bool, Stop> {
        let m = self.model;
        // TLC's level of `s0`: state k (numbered from 0) is at level k + 1;
        // a step into state k is evaluated with the state before it as s0.
        let level = if matches!(st.s1, StateRef::Vals(_)) {
            k
        } else {
            k + 1
        };
        self.host
            .level
            .store(i64::try_from(level).unwrap_or(i64::MAX), Ordering::Relaxed);
        // TLC's simulator generates and checks the initial states before
        // any trace starts (`TLCGet("diameter")` is 0 there); a step and the
        // checks of a later state run in the trace's worker.
        let first_state = check == Check::Init || (k == 0 && !matches!(st.s1, StateRef::Vals(_)));
        let diameter = if first_state { 0 } else { self.trace_number };
        let before = self.host.stops.diameter.swap(diameter, Ordering::Relaxed);
        let result = m.eval(pred, st);
        self.host.stops.diameter.store(before, Ordering::Relaxed);
        self.raised = result
            .as_ref()
            .err()
            .filter(|error| error.class() == ErrorClass::Eval)
            .map(EvalError::ec);
        match result {
            Ok(Value::Bool(b)) => Ok(b),
            Ok(v) => {
                let detail = format!(
                    "{} is not a boolean here: {}",
                    m.location(pred),
                    v.kind_name()
                );
                Err(self.undecided(k, check, detail, Fault::NotBoolean))
            }
            Err(e)
                if e.class() == ErrorClass::Eval
                    && e.is_not_enumerable()
                    && matches!(check, Check::Next | Check::Init | Check::Invariant)
                    && let Some(answer) = crate::integer::holds(m, pred, st) =>
            {
                Ok(answer)
            }
            Err(e) => match e.class() {
                ErrorClass::Eval => {
                    let detail = format!("evaluating {} fails: {}", m.location(pred), e.message());
                    let before = self.host.stops.diameter.swap(diameter, Ordering::Relaxed);
                    let possible = m.possible(pred, st);
                    self.host.stops.diameter.store(before, Ordering::Relaxed);
                    let possible =
                        possible.map_err(|e| self.evaluation_refusal(&e, Some(k), check))?;
                    let stop = self.undecided(k, check, detail, without_value(&e));
                    if needs.map_or(possible.any(), |value| possible.has(value)) {
                        self.unsettled =
                            self.undecided.as_ref().map(|(failure, _)| failure.clone());
                    }
                    Err(stop)
                }
                _ => Err(self.evaluation_refusal(&e, Some(k), check)),
            },
        }
    }
}

/// What the replay of a drawing relation's expansion says about an ending.
enum DrawnEnding {
    /// Not a search that replays draws: `ENABLED` decides the ending.
    Declined,
    /// The ending stands (`None`), or why it is undecided.
    Decided(Option<String>),
}

/// What regenerating a claimed simulation deadlock's successors found.
enum Found {
    Inside,
    /// A successor violates the named invariant or action property.
    Violates(String),
    Incomplete,
    NotBoolean(String),
    Error(EvalError),
}

/// The value of a check on a regenerated successor.
fn truth(m: &Model, pred: &Pred, st: &St) -> Result<bool, Found> {
    match m.eval(pred, st) {
        Ok(Value::Bool(b)) => Ok(b),
        Ok(v) => Err(Found::NotBoolean(format!(
            "{} is not a boolean on a successor of the last state: {}",
            m.location(pred),
            v.kind_name()
        ))),
        Err(e) => Err(Found::Error(e)),
    }
}

/// Whether a successor satisfies every `CONSTRAINT` at its own level and then
/// every `ACTION_CONSTRAINT` at the level of the state it succeeds, stopping
/// at the first false one.
fn inside(
    m: &Model,
    host: &TraceHost,
    here: &St,
    step: &St,
    source_level: usize,
) -> Result<bool, Found> {
    host.set_replay_level(source_level.saturating_add(1));
    for constraint in &m.constraints {
        if !truth(m, &constraint.pred, here)? {
            return Ok(false);
        }
    }
    host.set_replay_level(source_level);
    for constraint in &m.action_constraints {
        if !truth(m, &constraint.pred, step)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether a successor satisfies every `CONSTRAINT` and then every
/// `ACTION_CONSTRAINT`, stopping at the first false one, as TLC's simulator
/// does. The simulator still checks invariants and implied actions on a
/// successor the constraints exclude, so an excluded successor must satisfy
/// them (`Found::Violates` otherwise). `source_level` is the TLC level of the
/// state it succeeds.
fn admitted(
    m: &Model,
    host: &TraceHost,
    here: &St,
    step: &St,
    source_level: usize,
) -> Result<bool, Found> {
    if inside(m, host, here, step, source_level)? {
        return Ok(true);
    }
    host.set_replay_level(source_level.saturating_add(1));
    for inv in &m.invariants {
        if !truth(m, &inv.pred, here)? {
            return Err(Found::Violates(inv.name.clone()));
        }
    }
    host.set_replay_level(source_level);
    for p in &m.implied_actions {
        if !truth(m, &p.pred, step)? {
            return Err(Found::Violates(p.name.clone()));
        }
    }
    Ok(false)
}

/// The fault of a check that `error`, of the specification, stopped.
fn without_value(error: &EvalError) -> fn(String) -> Fault {
    if error.is_in_lazy_elements() {
        Fault::LazyElements
    } else if error.is_not_enumerable() {
        Fault::NotEnumerable
    } else {
        Fault::NoValue
    }
}

fn invalid(state: usize, check: Check, detail: impl Into<String>) -> Stop {
    Stop::Invalid(Failure {
        state,
        check,
        detail: detail.into(),
    })
}

/// The second evaluation, which prints an error, does not end in the error
/// claimed for it ([`Check::Diagnostic`]).
pub(crate) fn other_diagnostic(state: usize, detail: &str) -> Validation {
    Validation::Invalid(Failure {
        state,
        check: Check::Diagnostic,
        detail: detail.into(),
    })
}

/// The result of a second evaluation that did not end in an error.
pub(crate) fn of_diagnostic(validation: Validation) -> Validation {
    match validation {
        Validation::Invalid(failure) => other_diagnostic(failure.state, &failure.detail),
        validation => validation,
    }
}

/// The truth value of a temporal check, or `None` when it cannot be decided;
/// `undecided` keeps the first reason. A bug or an interruption ends the
/// replay at once.
fn decided(
    truth: Result<bool, Stop>,
    undecided: &mut Option<String>,
) -> Result<Option<bool>, Stop> {
    match truth {
        Ok(holds) => Ok(Some(holds)),
        Err(Stop::Unsupported(reason)) => {
            undecided.get_or_insert(reason);
            Ok(None)
        }
        Err(stop) => Err(stop),
    }
}

fn refused(e: &EvalError) -> Stop {
    if e.class() == ErrorClass::Interrupted {
        return Stop::Interrupted {
            error: e.clone(),
            state: None,
            check: None,
        };
    }
    match e.class() {
        ErrorClass::Unsupported => {
            Stop::Unsupported(format!("the evaluator refuses: {}", e.message()))
        }
        ErrorClass::ResourceLimit => Stop::Unsupported(format!("resource limit: {}", e.message())),
        // An error of the specification, such as one the last state's
        // expansion raises for the recorded draws, decides nothing here.
        ErrorClass::Eval => Stop::Unsupported(format!("evaluation fails: {}", e.message())),
        ErrorClass::Bug | ErrorClass::Interrupted => {
            Stop::Fault(format!("internal evaluator error (a bug): {e}"))
        }
    }
}

impl Drop for Run<'_> {
    fn drop(&mut self) {
        let _ = self.model.evaluator.replace_host(self.inner.take());
    }
}

/// What the validator provides of a checking run: the level of the state
/// being checked (`TLCGet("level")`, refusing it under a prime) and `TLCGet("config")` from the host the
/// model was bound with, if any. Registers and live counters depend on
/// evaluations outside the trace, so they are refused by name. Register
/// access and unproved random draws are remembered so the whole verdict is
/// refused, including when an optional label check swallowed an error. Fresh
/// finite sessions may instead install a bounded source-choice search.
#[derive(Debug)]
pub(crate) struct TraceHost {
    inputs: Option<Arc<dive_eval::inputs::InputReplay>>,
    level: AtomicI64,
    /// Whether [`Self::level_read`] records level reads.
    level_watch: AtomicBool,
    /// A watched evaluation read `TLCGet("level")`.
    level_read: AtomicBool,
    inner: Option<Arc<dyn Host>>,
    /// The first operator that drew.
    drew: Mutex<Option<StdOp>>,
    /// Whether any check drew.
    any: AtomicBool,
    /// Whether any check attempted a register read or write.
    pub(crate) registers: AtomicBool,
    /// Whether evaluation reached composition outside the bounded slice.
    composition: AtomicBool,
    pub(crate) register_used: AtomicBool,
    pub(crate) startup: AtomicBool,
    effect: Mutex<Option<String>>,
    private: bool,
    pub(crate) run_config: Mutex<Option<dive_eval::RunConfig>>,
    /// This host's own expression cache domain: replay reuses lazy values it
    /// computed itself, as TLC's `LazyValue` does, but never values another
    /// consumer cached.
    cache_domain: u64,
    pub(crate) choices: Option<Arc<crate::choices::Search>>,
    predicate_init: AtomicBool,
    predicate_next: AtomicBool,
    /// An earlier sibling needs an independently reconstructed admission history.
    pub(crate) needs_history: AtomicBool,
    /// The recorded existential witnesses of the step being checked.
    witnesses: Mutex<Option<Arc<[Value]>>>,
    /// The producing run's `JavaTime` (D-054): the bound model's host's, or
    /// the one the session was given; `None` refuses `JavaTime`.
    java_time: Option<u32>,
    /// What a simulation trace's `TLCGet`/`TLCSet` read (D-057).
    stops: SimulationStops,
}

/// Simulation's `TLCGet("diameter")`, `TLCGet("duration")` and
/// `TLCSet("exit", ...)` while a simulation trace is validated (D-057).
#[derive(Debug)]
struct SimulationStops {
    /// The trace is a simulation's: `TLCSet("exit", TRUE)` only asks its run
    /// to stop, which changes no step of the trace.
    simulation: AtomicBool,
    /// `TLCGet("diameter")` in the check being evaluated, or -1 where the
    /// check does not know it, which refuses the read.
    diameter: AtomicI64,
    /// `TLCGet("duration")` is read only in the comparison that is the
    /// condition of `TLCSet("exit", ...)` ([`duration_only_chooses_stop`]),
    /// so any value of it leaves every result of the trace unchanged.
    duration: AtomicBool,
}

/// Sets `TLCGet("diameter")` for the evaluations of one scope and restores
/// the value before it when dropped.
struct DiameterScope {
    host: Arc<TraceHost>,
    before: i64,
}

impl DiameterScope {
    fn enter(host: &Arc<TraceHost>, diameter: i64) -> Self {
        let before = host.stops.diameter.swap(diameter, Ordering::Relaxed);
        Self {
            host: Arc::clone(host),
            before,
        }
    }
}

impl Drop for DiameterScope {
    fn drop(&mut self) {
        self.host
            .stops
            .diameter
            .store(self.before, Ordering::Relaxed);
    }
}

impl Default for SimulationStops {
    fn default() -> Self {
        Self {
            simulation: AtomicBool::new(false),
            diameter: AtomicI64::new(-1),
            duration: AtomicBool::new(false),
        }
    }
}

/// Records whether the evaluations made while it lives read
/// `TLCGet("level")`.
struct LevelWatch(Arc<TraceHost>);

impl LevelWatch {
    fn new(host: Arc<TraceHost>) -> Self {
        host.level_read.store(false, Ordering::Relaxed);
        host.level_watch.store(true, Ordering::Relaxed);
        Self(host)
    }

    fn read(&self) -> bool {
        self.0.level_read.load(Ordering::Relaxed)
    }

    fn reset(&self) {
        self.0.level_read.store(false, Ordering::Relaxed);
    }

    /// Records a read seen before a [`Self::reset`] that only measured one
    /// check.
    fn mark(&self) {
        self.0.level_read.store(true, Ordering::Relaxed);
    }
}

impl Drop for LevelWatch {
    fn drop(&mut self) {
        self.0.level_watch.store(false, Ordering::Relaxed);
    }
}

/// A cache domain no other replay host has used (0 is ordinary evaluation's).
pub(crate) fn next_cache_domain() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

impl TraceHost {
    #[cfg(test)]
    pub(crate) fn startup() -> Arc<Self> {
        Self::startup_context(None, None, None)
    }

    pub(crate) fn set_replay_level(&self, level: usize) {
        self.level
            .store(i64::try_from(level).unwrap_or(i64::MAX), Ordering::Relaxed);
    }
    pub(crate) fn startup_context(
        inputs: Option<Arc<dive_eval::inputs::InputReplay>>,
        choices: Option<Arc<crate::choices::Search>>,
        java_time: Option<u32>,
    ) -> Arc<Self> {
        Arc::new(Self {
            inputs,
            level: AtomicI64::new(0),
            level_watch: AtomicBool::new(false),
            level_read: AtomicBool::new(false),
            inner: None,
            drew: Mutex::new(None),
            any: AtomicBool::new(false),
            registers: AtomicBool::new(false),
            composition: AtomicBool::new(false),
            register_used: AtomicBool::new(false),
            startup: AtomicBool::new(true),
            effect: Mutex::new(None),
            private: true,
            run_config: Mutex::new(None),
            cache_domain: next_cache_domain(),
            choices,
            predicate_init: AtomicBool::new(false),
            predicate_next: AtomicBool::new(false),
            needs_history: AtomicBool::new(false),
            witnesses: Mutex::new(None),
            java_time,
            stops: SimulationStops::default(),
        })
    }

    pub(crate) fn finish_input_binding(&self, model: &Model) -> Result<(), String> {
        if let Some(feature) = model.evaluator.external_input_refusal() {
            return Err(feature);
        }
        self.inputs.as_ref().map_or(Ok(()), |inputs| {
            inputs.finish_binding().map_err(|error| error.message)
        })
    }

    fn private_host(&self) -> bool {
        self.private
    }

    fn refuse_effect(&self, feature: String) -> Result<(), HostError> {
        let mut effect = self.effect.lock().unwrap_or_else(PoisonError::into_inner);
        if effect.is_none() {
            *effect = Some(feature.clone());
        }
        Err(HostError {
            code: 0,
            message: feature,
        })
    }
}

impl TraceHost {
    /// Offers `values` as the witnesses of the step being checked; `None`
    /// or an empty list offers none.
    pub(crate) fn set_witnesses(&self, values: Option<&[Value]>) {
        *self
            .witnesses
            .lock()
            .unwrap_or_else(PoisonError::into_inner) =
            values.filter(|values| !values.is_empty()).map(Arc::from);
    }
}

impl Host for TraceHost {
    fn java_time(&self) -> Option<u32> {
        self.java_time
    }

    fn existential_witnesses(&self) -> Option<Arc<[Value]>> {
        self.witnesses
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    fn input(
        &self,
        request: &dive_eval::inputs::InputRequest,
    ) -> Option<Result<dive_eval::inputs::InputResponse, HostError>> {
        self.inputs.as_ref().map(|inputs| inputs.request(request))
    }

    fn check_random_in_enabled(&self) -> Result<(), HostError> {
        self.refuse_effect(
            "RandomElement/Randomization inside ENABLED is unsupported in independent replay"
                .into(),
        )
    }

    fn check_native_access(&self, op: StdOp) -> Result<(), HostError> {
        if self.inputs.is_some() && matches!(op, StdOp::IoUtilsIOEnv | StdOp::IoUtilsDeserialize) {
            return Ok(());
        }
        if matches!(
            op,
            StdOp::TlcRandomElement
                | StdOp::RandomizationRandomSubset
                | StdOp::RandomizationRandomSetOfSubsets
        ) && let Some(choices) = &self.choices
        {
            if self.register_used.load(Ordering::Relaxed)
                || self.predicate_init.load(Ordering::Relaxed)
                || self.predicate_next.load(Ordering::Relaxed)
            {
                return Err(choices.refuse(
                    "random choice requires supported ordered Init/Next and a register-free replay prefix",
                ));
            }

            return Ok(());
        }
        if self.private_host()
            && matches!(
                op,
                StdOp::TlcRandomElement
                    | StdOp::RandomizationRandomSubset
                    | StdOp::RandomizationRandomSetOfSubsets
                    | StdOp::RandomizationRandomSubsetSet
            )
        {
            if !self.any.swap(true, Ordering::Relaxed) {
                *self.drew.lock().unwrap_or_else(PoisonError::into_inner) = Some(op);
            }
            return Err(HostError {
                code: 0,
                message: format!("{}: {RANDOM_UNSUPPORTED}", op.qualified_name()),
            });
        }
        if self.private_host()
            && op.impure()
            && !matches!(
                op,
                StdOp::TlcTLCGet | StdOp::TlcTLCSet | StdOp::TlcPrint | StdOp::TlcPrintT
            )
        {
            return self.refuse_effect(format!(
                "{}: private trace startup does not support this host effect",
                op.qualified_name()
            ));
        }
        Ok(())
    }

    fn print_output(&self, _text: &str) -> Result<bool, HostError> {
        // Reconstruct Print's value semantics without invoking any sink or
        // counting replay/startup reconstruction as producer output. The
        // evaluator still checks arguments and performs normal rendering.
        Ok(false)
    }

    fn check_tlc_access(&self, key: &str, write: bool) -> Result<(), HostError> {
        // A simulation trace's stop requests ([`SimulationStops`]); the
        // counters refuse what the check being evaluated does not know.
        if self.stops.simulation.load(Ordering::Relaxed)
            && (write && key == "exit" || !write && matches!(key, "diameter" | "duration"))
        {
            return Ok(());
        }
        if self.private_host()
            && !(key.starts_with("s:")
                || !write
                    && matches!(
                        key,
                        "config" | "level" | "all" | "all:named" | "-Dtlc2.tool.impl.Tool.cdot"
                    ))
        {
            return self.refuse_effect(format!(
                "TLC{}({key:?}): private trace startup does not support this host effect",
                if write { "Set" } else { "Get" }
            ));
        }
        Ok(())
    }
    fn check_register_write(&self) -> Result<bool, HostError> {
        if self.startup.load(Ordering::Relaxed) {
            return self.check_register_access().map(|()| true);
        }
        // Every read after start-up is refused, so no check sees this value.
        Ok(false)
    }

    fn check_register_access(&self) -> Result<(), HostError> {
        if let Some(choices) = &self.choices
            && choices.drew()
        {
            self.registers.store(true, Ordering::Relaxed);
            return Err(choices.refuse(REGISTERS_UNSUPPORTED));
        }
        self.register_used.store(true, Ordering::Relaxed);
        if self.startup.load(Ordering::Relaxed) {
            return Ok(());
        }
        self.registers.store(true, Ordering::Relaxed);
        Err(HostError {
            code: 0,
            message: REGISTERS_UNSUPPORTED.to_owned(),
        })
    }

    fn check_action_composition(&self) -> Result<(), HostError> {
        self.composition.store(true, Ordering::Relaxed);
        Err(HostError {
            code: 0,
            message: COMPOSITION_UNSUPPORTED.to_owned(),
        })
    }

    fn requires_bounded_action_composition(&self) -> bool {
        true
    }

    fn check_bounded_action_composition(&self) -> Result<(), HostError> {
        let result = self
            .inner
            .as_ref()
            .map_or(Ok(()), |host| host.check_bounded_action_composition());
        if result.is_err() {
            self.composition.store(true, Ordering::Relaxed);
        }
        result
    }

    fn expression_cache_domain(&self) -> u64 {
        self.cache_domain
    }

    fn random_at(
        &self,
        site: dive_ir::ExprId,
        op: StdOp,
        args: &[Value],
        ctx: Ctx,
    ) -> Option<Result<Value, HostError>> {
        if let Some(choices) = &self.choices {
            return Some(choices.random(Some(site), op, args, ctx));
        }
        self.random(op, args, ctx)
    }

    fn random_scope(&self, site: dive_ir::ExprId) -> Option<Arc<[dive_ir::Slot]>> {
        self.choices
            .as_ref()
            .and_then(|choices| choices.scope(site))
    }

    fn random_bound(
        &self,
        site: dive_ir::ExprId,
        op: StdOp,
        args: &[Value],
        ctx: Ctx,
        bindings: Option<&[Value]>,
    ) -> Option<Result<Value, HostError>> {
        if let Some(choices) = &self.choices {
            return Some(choices.random_bound(Some(site), bindings, op, args, ctx));
        }
        self.random(op, args, ctx)
    }

    fn random(&self, op: StdOp, args: &[Value], ctx: Ctx) -> Option<Result<Value, HostError>> {
        if let Some(choices) = &self.choices {
            return Some(choices.random(None, op, args, ctx));
        }
        if !self.any.swap(true, Ordering::Relaxed) {
            *self.drew.lock().unwrap_or_else(PoisonError::into_inner) = Some(op);
        }
        None
    }

    fn level(&self) -> Option<i64> {
        if self.level_watch.load(Ordering::Relaxed) {
            self.level_read.store(true, Ordering::Relaxed);
        }
        Some(self.level.load(Ordering::Relaxed))
    }

    /// Replay tracks only the level of the state being checked, so a primed
    /// `TLCGet("level")` (the successor's level in TLC) refuses the whole
    /// verdict, even where a label check swallowed the error.
    fn successor_level(&self) -> Result<i64, HostError> {
        self.refuse_effect(dive_eval::PRIMED_LEVEL_UNSUPPORTED.to_owned())
            .map(|()| 0)
    }

    fn config(&self) -> Option<dive_eval::RunConfig> {
        self.run_config
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
            .or_else(|| self.inner.as_ref().and_then(|h| h.config()))
    }

    /// A simulation trace's `TLCGet("diameter")`, its trace number or 0 in
    /// the first state's checks, and `TLCGet("duration")` where it can only
    /// choose when the run stops, as 0 (D-057). Anything else is refused.
    fn counter(&self, counter: dive_eval::Counter) -> Option<i64> {
        if !self.stops.simulation.load(Ordering::Relaxed) {
            return None;
        }
        match counter {
            dive_eval::Counter::Diameter => {
                Some(self.stops.diameter.load(Ordering::Relaxed)).filter(|&d| d >= 0)
            }
            dive_eval::Counter::DurationSecs => {
                self.stops.duration.load(Ordering::Relaxed).then_some(0)
            }
            _ => None,
        }
    }

    /// A simulation's `TLCSet("exit", TRUE)` asks the run to stop after the
    /// position being expanded; it changes no state or step of the trace.
    fn request_exit(&self) -> bool {
        self.stops.simulation.load(Ordering::Relaxed)
    }
}

/// Validates a trace already read against `model`. Random draws are refused
/// by name ([`RANDOM_UNSUPPORTED`]).
#[must_use]
pub fn validate(model: &Model, trace: &Trace) -> Report {
    let admitted = model.validate_context().and_then(|()| {
        for &def in &model.assumptions {
            model.evaluator.scope(def)?;
        }
        Ok(())
    });
    if let Err(error) = admitted {
        return Report::unchecked(&error, trace.logical_length());
    }
    let mut run = Run::new(model);
    let validation = run.validate(trace);
    Report {
        validation,
        notes: std::mem::take(&mut run.notes).into_iter().collect(),
        length: trace.logical_length(),
        fault: run.fault.take(),
    }
}

/// Validates supplied states with a generic cooperative host capability.
///
/// Interruption is returned outside [`Validation`]: it is neither an invalid
/// trace nor an unsupported feature. Only the owning driver can interpret its
/// opaque identity. Binding, `ASSUME`, quiet value units and pure bulk/native
/// work retain their interruption limitations. Supplied deferred values may
/// retain a different evaluator, whose work this control does not govern.
/// This does not control TLC JSON
/// interpretation or private [`crate::Session`] reconstruction.
///
/// ```
/// # fn run(model: &dive_model::Model, trace: &dive_trace::Trace,
/// #        control: std::sync::Arc<dyn dive_eval::HostControl>)
/// #        -> Result<dive_trace::Report, dive_trace::ValidationRunError> {
/// dive_trace::validate_controlled(model, trace, control)
/// # }
/// ```
///
/// # Errors
/// Typed host interruption with actual validation progress, or a conflicting
/// control registration owned by another thread. Ordinary invalid/unsupported
/// trace reports remain ordinary reports.
pub fn validate_controlled(
    model: &Model,
    trace: &Trace,
    control: Arc<dyn dive_eval::HostControl>,
) -> Result<Report, ValidationRunError> {
    let _scope = model
        .evaluator
        .host_control(Some(control.clone()))
        .map_err(ValidationRunError::ControlConflict)?;
    let admitted = model.validate_context().and_then(|()| {
        for &def in &model.assumptions {
            model.evaluator.scope(def)?;
        }
        Ok(())
    });
    if let Err(error) = admitted {
        if error.class() == ErrorClass::Interrupted {
            return Err(ValidationRunError::Interrupted {
                error,
                progress: ValidationProgress {
                    checks_passed: 0,
                    state: None,
                    check: None,
                },
            });
        }
        return Ok(Report::unchecked(&error, trace.logical_length()));
    }
    let mut run = Run::new(model);
    run.control = Some(control);
    controlled_report(&mut run, trace)
}

#[allow(
    clippy::too_many_lines,
    reason = "finite validation and independent endpoint phases share one fallible report boundary"
)]
fn controlled_report(run: &mut Run<'_>, trace: &Trace) -> Result<Report, ValidationRunError> {
    if let Ending::TableauSuccessorError { ec, endpoint } = &trace.ending {
        return tableau_report(run, trace, ec, endpoint);
    }
    let endpoint = if matches!(trace.ending, Ending::TemporalStateError { .. }) {
        if !run.host.private {
            return Ok(Report {
                validation: Validation::Unsupported(
                    "temporal error endpoint requires a privately reconstructed source session"
                        .into(),
                ),
                notes: Vec::new(),
                length: trace.logical_length(),
                fault: None,
            });
        }
        if !trace.properties.is_empty() {
            return Ok(Report {
                validation: Validation::Invalid(Failure {
                    state: 0,
                    check: Check::Shape,
                    detail: "finite error endpoints cannot claim temporal properties".into(),
                }),
                notes: Vec::new(),
                length: trace.logical_length(),
                fault: None,
            });
        }
        match crate::row_demand::prepare(run.model, &trace.states, run.control.as_deref()) {
            Ok(program) => {
                run.endpoint_prepared = true;
                Some(program)
            }
            Err(error) => return endpoint_refusal(run, trace, error, None),
        }
    } else {
        None
    };
    let initial = matches!(trace.ending, Ending::InitialTemporalError { .. });
    if initial {
        if !run.host.private {
            return Ok(Report {
                validation: Validation::Unsupported(
                    "an initial temporal error requires a privately reconstructed source session"
                        .into(),
                ),
                notes: Vec::new(),
                length: trace.logical_length(),
                fault: None,
            });
        }
        if !trace.properties.is_empty() || trace.states.len() != 1 {
            return Ok(Report {
                validation: Validation::Invalid(Failure {
                    state: 0,
                    check: Check::Shape,
                    detail: "an initial temporal error is a one-state word with no temporal property claims".into(),
                }),
                notes: Vec::new(),
                length: trace.logical_length(),
                fault: None,
            });
        }
        run.endpoint_prepared = true;
    }
    let result = run.validate_result(trace);
    let mut validation = controlled_result(run, result)?;
    if validation == Validation::Valid
        && initial
        && let Ending::InitialTemporalError { ec, endpoint } = &trace.ending
    {
        match crate::initial_temporal::replay(
            run.model,
            &trace.states[0],
            ec,
            endpoint,
            run.control.as_deref(),
        ) {
            Ok(Ok(())) => {}
            Ok(Err(detail)) => {
                validation = Validation::Invalid(Failure {
                    state: 0,
                    check: Check::Ending,
                    detail,
                });
            }
            Err(error) => return endpoint_refusal(run, trace, error, Some(0)),
        }
    }
    if validation == Validation::Valid
        && let Some(program) = endpoint
    {
        let Some(last) = trace.states.len().checked_sub(1) else {
            return Ok(Report {
                validation: Validation::Invalid(Failure {
                    state: 0,
                    check: Check::Shape,
                    detail: "endpoint has no state".into(),
                }),
                notes: Vec::new(),
                length: 0,
                fault: None,
            });
        };
        let Ending::TemporalStateError { ec, endpoint } = &trace.ending else {
            return Ok(Report {
                validation: Validation::Unsupported("missing endpoint ending".into()),
                notes: Vec::new(),
                length: trace.logical_length(),
                fault: None,
            });
        };
        match program.replay(
            run.model,
            &trace.states[last],
            ec,
            endpoint,
            run.control.as_deref(),
        ) {
            Ok(Ok(())) => {}
            Ok(Err(detail)) => {
                validation = Validation::Invalid(Failure {
                    state: last,
                    check: Check::Ending,
                    detail,
                });
            }
            Err(error) => return endpoint_refusal(run, trace, error, Some(last)),
        }
        if let Some(control) = &run.control {
            control
                .check()
                .map_err(|error| ValidationRunError::Interrupted {
                    error: EvalError::interrupted(error),
                    progress: progress(run, Some(last)),
                })?;
        }
    }
    if let Some(feature) = run.refusal() {
        validation = Validation::Unsupported(feature);
    }
    Ok(Report {
        validation,
        notes: std::mem::take(&mut run.notes).into_iter().collect(),
        length: trace.logical_length(),
        fault: run.fault.take(),
    })
}

/// A tableau error on a successor of the last state: the prefix is checked as
/// a finite word, then [`crate::tableau`] regenerates the last state's
/// successors on the same private runtime.
fn tableau_report(
    run: &mut Run<'_>,
    trace: &Trace,
    ec: &str,
    endpoint: &crate::TableauSuccessorEndpoint,
) -> Result<Report, ValidationRunError> {
    let report = |validation| Report {
        validation,
        notes: Vec::new(),
        length: trace.logical_length(),
        fault: None,
    };
    if !run.host.private {
        return Ok(report(Validation::Unsupported(
            "temporal error endpoint requires a privately reconstructed source session".into(),
        )));
    }
    if !trace.properties.is_empty() {
        return Ok(report(Validation::Invalid(Failure {
            state: 0,
            check: Check::Shape,
            detail: "finite error endpoints cannot claim temporal properties".into(),
        })));
    }
    // Reconstruct the predicate before any finite-path expression is evaluated.
    let program = match crate::tableau::Program::prepare(run.model) {
        Ok(program) => program,
        Err(error) => return endpoint_refusal(run, trace, error, None),
    };
    run.endpoint_prepared = true;
    let result = run.validate_result(trace);
    let mut validation = controlled_result(run, result)?;
    if validation == Validation::Valid {
        let host = Arc::clone(&run.host);
        let level = |level: usize| host.set_replay_level(level);
        match program.replay(
            run.model,
            &trace.states,
            ec,
            endpoint,
            &level,
            run.control.as_deref(),
        ) {
            Ok(Ok(())) => {}
            Ok(Err((state, detail))) => {
                validation = Validation::Invalid(Failure {
                    state,
                    check: Check::Ending,
                    detail,
                });
            }
            Err(error) => {
                return endpoint_refusal(run, trace, error, trace.states.len().checked_sub(1));
            }
        }
    }
    if let Some(feature) = run.refusal() {
        validation = Validation::Unsupported(feature);
    }
    Ok(Report {
        validation,
        notes: std::mem::take(&mut run.notes).into_iter().collect(),
        length: trace.logical_length(),
        fault: run.fault.take(),
    })
}

fn controlled_result(
    run: &mut Run<'_>,
    result: Result<Validation, Stop>,
) -> Result<Validation, ValidationRunError> {
    if let Some((error, state, check)) = run.endpoint_exception.take() {
        let progress = ValidationProgress {
            checks_passed: run.passed,
            state,
            check: Some(check),
        };
        return Err(if error.class() == ErrorClass::ResourceLimit {
            ValidationRunError::ResourceLimit { error, progress }
        } else {
            ValidationRunError::EvaluationFailure { error, progress }
        });
    }
    let validation = match result {
        Ok(validation) => validation,
        Err(Stop::Interrupted {
            error,
            state,
            check,
        }) => {
            return Err(ValidationRunError::Interrupted {
                error,
                progress: ValidationProgress {
                    checks_passed: run.passed,
                    state,
                    check,
                },
            });
        }
        Err(Stop::ControlConflict(error)) => {
            return Err(ValidationRunError::ControlConflict(error));
        }
        Err(other) => run.settled(other),
    };
    Ok(validation)
}

fn progress(run: &Run<'_>, state: Option<usize>) -> ValidationProgress {
    ValidationProgress {
        checks_passed: run.passed,
        state,
        check: Some(Check::Ending),
    }
}
fn endpoint_refusal(
    run: &Run<'_>,
    trace: &Trace,
    error: crate::row_demand::FormulaError,
    state: Option<usize>,
) -> Result<Report, ValidationRunError> {
    let feature = match error {
        crate::row_demand::FormulaError::Evaluation(error) => match error.class() {
            ErrorClass::Interrupted => {
                return Err(ValidationRunError::Interrupted {
                    error,
                    progress: progress(run, state),
                });
            }
            ErrorClass::ResourceLimit => {
                return Err(ValidationRunError::ResourceLimit {
                    error,
                    progress: progress(run, state),
                });
            }
            ErrorClass::Bug => {
                return Err(ValidationRunError::EvaluationFailure {
                    error,
                    progress: progress(run, state),
                });
            }
            _ => error.to_string(),
        },
        other => other.to_string(),
    };
    Ok(Report {
        validation: Validation::Unsupported(feature),
        notes: Vec::new(),
        length: trace.logical_length(),
        fault: None,
    })
}

pub(crate) fn validate_private_controlled(
    model: &Model,
    host: Arc<TraceHost>,
    trace: &Trace,
    control: Option<Arc<dyn dive_eval::HostControl>>,
) -> Result<Report, ValidationRunError> {
    let _scope = control
        .as_ref()
        .map(|control| model.evaluator.host_control(Some(control.clone())))
        .transpose()
        .map_err(ValidationRunError::ControlConflict)?;
    let mut run = Run::private(model, host, false);
    run.control = control;
    controlled_report(&mut run, trace)
}

pub(crate) fn validate_finite_private_controlled(
    model: &Model,
    host: &Arc<TraceHost>,
    trace: &Trace,
    initial: bool,
    control: Option<Arc<dyn dive_eval::HostControl>>,
    scope: FiniteScope,
) -> Result<(Report, bool), ValidationRunError> {
    let _scope = control
        .as_ref()
        .map(|control| model.evaluator.host_control(Some(control.clone())))
        .transpose()
        .map_err(ValidationRunError::ControlConflict)?;
    let mut run = Run::private(model, host.clone(), initial);
    run.control = control;
    run.assumption_control = AssumptionControl::Cooperative;
    run.finite_scope = scope;
    let report = controlled_report(&mut run, trace)?;
    let retry = initial && run.init_incomplete && !host.register_used.load(Ordering::Relaxed);
    Ok((report, retry))
}

/// Internal prefix result: Session must separately replay the terminal event
/// on another freshly bound runtime before publishing a completed report.
pub(crate) fn validate_next_prefix_controlled(
    model: &Model,
    host: Arc<TraceHost>,
    trace: &Trace,
    control: Option<Arc<dyn dive_eval::HostControl>>,
) -> Result<(Report, u64), ValidationRunError> {
    let _scope = control
        .as_ref()
        .map(|control| model.evaluator.host_control(Some(control.clone())))
        .transpose()
        .map_err(ValidationRunError::ControlConflict)?;
    let mut run = Run::private(model, host, false);
    run.control = control;
    run.endpoint_prepared = true;
    let mut report = controlled_report(&mut run, trace)?;
    if report.validation == Validation::Valid
        && matches!(trace.ending, Ending::CandidateStateError { .. })
    {
        let last = trace.states.len() - 1;
        if let Some(label) = &trace.labels[last] {
            run.host.set_replay_level(last);
            let step = St::action(trace.states[last - 1].clone(), trace.states[last].clone());
            let result = run
                .label(&label.name, &step, last)
                .map(|()| Validation::Valid);
            report.validation = controlled_result(&mut run, result)?;
            report.notes.extend(std::mem::take(&mut run.notes));
            if report.bug().is_none() {
                report.fault = run.fault.take().or(report.fault);
            }
        }
        report.length = trace.logical_length();
    }
    Ok((report, run.passed))
}

#[allow(
    clippy::too_many_lines,
    reason = "one typed control boundary dispatches independently replayed terminal sites"
)]
pub(crate) fn replay_next_controlled(
    model: &Model,
    host: Arc<TraceHost>,
    trace: &Trace,
    state: &crate::State,
    checks_passed: u64,
    with_history: bool,
    control: Option<Arc<dyn dive_eval::HostControl>>,
) -> Result<Report, ValidationRunError> {
    let _scope = control
        .as_ref()
        .map(|control| model.evaluator.host_control(Some(control.clone())))
        .transpose()
        .map_err(ValidationRunError::ControlConflict)?;
    let mut run = Run::private(model, host, false);
    run.control = control;
    run.passed = checks_passed;
    let Some(last) = trace.states.len().checked_sub(1) else {
        return Ok(Report {
            validation: Validation::Invalid(Failure {
                state: 0,
                check: Check::Shape,
                detail: "Next endpoint has no state".into(),
            }),
            notes: Vec::new(),
            length: 0,
            fault: None,
        });
    };
    run.poll(Some(last), Some(Check::Ending))
        .map_err(|stop| match stop {
            Stop::Interrupted { error, .. } => ValidationRunError::Interrupted {
                error,
                progress: progress(&run, Some(last)),
            },
            _ => ValidationRunError::EvaluationFailure {
                error: EvalError::bug("unexpected terminal replay poll outcome"),
                progress: progress(&run, Some(last)),
            },
        })?;
    run.host.level.store(
        i64::try_from(last.saturating_add(1)).unwrap_or(i64::MAX),
        Ordering::Relaxed,
    );
    // The erroring expansion's source; a candidate error's last row is the
    // generated candidate, never a discovered state.
    let source = if matches!(trace.ending, Ending::CandidateStateError { .. }) {
        last.saturating_sub(1)
    } else {
        last
    };
    let mode = match &trace.ending {
        Ending::EvaluationError { endpoint, .. } if endpoint.place().checks_last_state() => {
            Last::Successor
        }
        _ => Last::Expanded,
    };
    let level = (source > 0 && !trace.simulation).then(|| LevelWatch::new(Arc::clone(&run.host)));
    let replay = match &trace.ending {
        Ending::ViewSourceError { ec, endpoint } => crate::ordered_prefix::view(
            model,
            trace,
            ec,
            endpoint,
            &run.host,
            run.control.as_deref(),
        ),
        Ending::CandidateStateError { ec, endpoint } => {
            let Some(source) = last
                .checked_sub(1)
                .and_then(|index| trace.states.get(index))
            else {
                return Ok(Report {
                    validation: Validation::Invalid(Failure {
                        state: last,
                        check: Check::Shape,
                        detail: "candidate error has no predecessor".into(),
                    }),
                    notes: Vec::new(),
                    length: trace.logical_length(),
                    fault: None,
                });
            };
            crate::candidate_error::replay(
                model,
                source,
                state,
                last,
                ec,
                endpoint,
                &run.host,
                run.control.as_deref(),
            )
        }
        Ending::TemporalSourceError { ec, endpoint } => crate::source_row::replay(
            model,
            state,
            last,
            ec,
            endpoint,
            &run.host,
            run.control.as_deref(),
        ),
        Ending::EvaluationError { ec, endpoint } => crate::error_claim::confirm(
            model,
            &trace.states,
            ec,
            endpoint,
            &run.host,
            run.control.as_deref(),
        ),
        Ending::NextStateError { .. } if with_history => {
            crate::ordered_prefix::next(model, trace, &run.host, run.control.as_deref())
        }
        Ending::NextStateError { ec, endpoint } => crate::next_error::replay(
            model,
            state,
            last,
            ec,
            endpoint,
            &run.host,
            run.control.as_deref(),
        ),
        _ => Ok(Validation::Unsupported(
            "missing source terminal endpoint".into(),
        )),
    };
    let mut validation = replay.map_err(|error| match error.class() {
        ErrorClass::Interrupted => ValidationRunError::Interrupted {
            error,
            progress: progress(&run, Some(last)),
        },
        ErrorClass::ResourceLimit => ValidationRunError::ResourceLimit {
            error,
            progress: progress(&run, Some(last)),
        },
        _ => ValidationRunError::EvaluationFailure {
            error,
            progress: progress(&run, Some(last)),
        },
    })?;
    let read = level.as_ref().is_some_and(LevelWatch::read);
    drop(level);
    if read && validation == Validation::Valid {
        let proved = run
            .bfs_levels(trace, source, mode)
            .map(|why| why.map_or(Validation::Valid, Validation::Unsupported));
        validation = controlled_result(&mut run, proved)?;
    }
    if let Some(feature) = run.refusal() {
        validation = Validation::Unsupported(feature);
    }
    Ok(Report {
        validation,
        notes: Vec::new(),
        length: trace.logical_length(),
        fault: run.fault.take(),
    })
}

pub(crate) fn replay_partial_controlled(
    model: &Model,
    host: Arc<TraceHost>,
    trace: &Trace,
    endpoint: &crate::PartialNextEndpoint,
    checks_passed: u64,
    control: Option<Arc<dyn dive_eval::HostControl>>,
) -> Result<Report, ValidationRunError> {
    let _scope = control
        .as_ref()
        .map(|control| model.evaluator.host_control(Some(control.clone())))
        .transpose()
        .map_err(ValidationRunError::ControlConflict)?;
    let mut run = Run::private(model, host, false);
    run.control = control;
    run.passed = checks_passed;
    let Some(last) = trace.states.len().checked_sub(1) else {
        return Ok(Report {
            validation: Validation::Invalid(Failure {
                state: 0,
                check: Check::Shape,
                detail: "Next endpoint has no state".into(),
            }),
            notes: Vec::new(),
            length: 0,
            fault: None,
        });
    };
    run.poll(Some(last), Some(Check::Ending))
        .map_err(|stop| match stop {
            Stop::Interrupted { error, .. } => ValidationRunError::Interrupted {
                error,
                progress: progress(&run, Some(last)),
            },
            _ => ValidationRunError::EvaluationFailure {
                error: EvalError::bug("unexpected terminal replay poll outcome"),
                progress: progress(&run, Some(last)),
            },
        })?;
    run.host.level.store(
        i64::try_from(last.saturating_add(1)).unwrap_or(i64::MAX),
        Ordering::Relaxed,
    );
    // As for an error of Next: a step that reads the level is one of the
    // search only if the path is as short as the search's.
    let level = (last > 0).then(|| LevelWatch::new(Arc::clone(&run.host)));
    let mut validation = crate::partial::replay(
        model,
        &trace.states[last],
        trace.states.len(),
        endpoint,
        &run.host,
        run.control.as_deref(),
    )
    .map_err(|error| match error.class() {
        ErrorClass::Interrupted => ValidationRunError::Interrupted {
            error,
            progress: progress(&run, Some(last)),
        },
        ErrorClass::ResourceLimit => ValidationRunError::ResourceLimit {
            error,
            progress: progress(&run, Some(last)),
        },
        _ => ValidationRunError::EvaluationFailure {
            error,
            progress: progress(&run, Some(last)),
        },
    })?;
    let read = level.as_ref().is_some_and(LevelWatch::read);
    drop(level);
    if read && validation == Validation::Valid {
        let proved = run
            .bfs_levels(trace, last, Last::Expanded)
            .map(|why| why.map_or(Validation::Valid, Validation::Unsupported));
        validation = controlled_result(&mut run, proved)?;
    }
    if let Some(feature) = run.refusal() {
        validation = Validation::Unsupported(feature);
    }
    Ok(Report {
        validation,
        notes: Vec::new(),
        length: trace.states.len().saturating_add(1),
        fault: run.fault.take(),
    })
}

pub(crate) fn replay_initial_partial_controlled(
    model: &Model,
    host: Arc<TraceHost>,
    endpoint: &crate::PartialStateEndpoint,
    control: Option<Arc<dyn dive_eval::HostControl>>,
) -> Result<Report, ValidationRunError> {
    let _scope = control
        .as_ref()
        .map(|c| model.evaluator.host_control(Some(c.clone())))
        .transpose()
        .map_err(ValidationRunError::ControlConflict)?;
    let mut run = Run::private(model, host, false);
    run.control = control;
    run.endpoint_prepared = true;
    run.host.set_replay_level(0);
    run.poll(None, Some(Check::Assumption))
        .map_err(|stop| match stop {
            Stop::Interrupted { error, .. } => ValidationRunError::Interrupted {
                error,
                progress: progress(&run, None),
            },
            _ => ValidationRunError::EvaluationFailure {
                error: EvalError::bug("unexpected Init partial control failure"),
                progress: progress(&run, None),
            },
        })?;
    let result = run.assumptions().map(|()| Validation::Valid);
    let mut validation = controlled_result(&mut run, result)?;
    if validation == Validation::Valid {
        let empty = Arc::from([]);
        validation = crate::partial::replay(
            model,
            &empty,
            0,
            endpoint,
            &run.host,
            run.control.as_deref(),
        )
        .map_err(|error| match error.class() {
            ErrorClass::Interrupted => ValidationRunError::Interrupted {
                error,
                progress: progress(&run, None),
            },
            ErrorClass::ResourceLimit => ValidationRunError::ResourceLimit {
                error,
                progress: progress(&run, None),
            },
            _ => ValidationRunError::EvaluationFailure {
                error,
                progress: progress(&run, None),
            },
        })?;
    }
    if let Some(feature) = run.refusal() {
        validation = Validation::Unsupported(feature);
    }
    if let Some(control) = &run.control {
        control
            .check()
            .map_err(|error| ValidationRunError::Interrupted {
                error: EvalError::interrupted(error),
                progress: progress(&run, None),
            })?;
    }
    Ok(Report {
        validation,
        notes: Vec::new(),
        length: 1,
        fault: run.fault.take(),
    })
}

/// `report`, refused if a name was created after the model was bound
/// ([`RUNTIME_NAMES_UNSUPPORTED`]).
pub(crate) fn guard_runtime_names(model: &Model, mut report: Report) -> Report {
    if model.has_runtime_names() {
        report.validation = Validation::Unsupported(RUNTIME_NAMES_UNSUPPORTED.to_owned());
    }
    report
}

/// Whether every `TLCGet("duration")` is an operand of a comparison (`<`,
/// `<=`, `>`, `>=`, `=`, `/=`) whose other operand does not read it, and
/// that comparison, used nowhere else, is the condition of a
/// `TLCSet("exit", ...)`. Both operands are always evaluated and `TLCSet`
/// returns `TRUE`, so the elapsed time then decides only whether the run
/// stops (D-057). Every `TLCGet` must also have a literal key.
pub(crate) fn duration_only_chooses_stop(ir: &dive_ir::Ir) -> bool {
    use dive_ir::{Arg, BuiltinOp, Expr, ExprId, OpRef};
    let std_of = |callee: &OpRef| match callee {
        OpRef::Std(op) => Some(*op),
        OpRef::Def(d) => ir.def(*d).std,
        _ => None,
    };
    let nodes = ir.nodes();
    let id = |i: usize| ExprId(u32::try_from(i).unwrap_or(u32::MAX));
    let mut parents: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for (i, node) in nodes.iter().enumerate() {
        node.expr.for_each_child(|c| {
            if let Some(list) = parents.get_mut(c.index()) {
                list.push(i);
            }
        });
    }
    let read_key = |e: ExprId| match &ir.node(e).expr {
        Expr::Apply { callee, args } if std_of(callee) == Some(StdOp::TlcTLCGet) => {
            match args.as_ref() {
                [Arg::Expr { expr, .. }] => Some(*expr),
                _ => None,
            }
        }
        _ => None,
    };
    let is_duration = |e: ExprId| {
        read_key(e).is_some_and(
            |k| matches!(&ir.node(k).expr, Expr::Str(key) if key.as_ref() == "duration"),
        )
    };
    let operands = |e: ExprId| -> Option<(ExprId, ExprId)> {
        match &ir.node(e).expr {
            Expr::Apply { callee, args } => {
                let comparison = matches!(
                    std_of(callee),
                    Some(
                        StdOp::NaturalsLt
                            | StdOp::IntegersLt
                            | StdOp::NaturalsLeq
                            | StdOp::IntegersLeq
                            | StdOp::NaturalsGt
                            | StdOp::IntegersGt
                            | StdOp::NaturalsGeq
                            | StdOp::IntegersGeq
                    )
                );
                match args.as_ref() {
                    [Arg::Expr { expr: a, .. }, Arg::Expr { expr: b, .. }] if comparison => {
                        Some((*a, *b))
                    }
                    _ => None,
                }
            }
            Expr::Builtin {
                op: BuiltinOp::Eq | BuiltinOp::Neq,
                args,
            } => match args.as_ref() {
                [a, b] => Some((*a, *b)),
                _ => None,
            },
            _ => None,
        }
    };
    let exit_condition = |c: usize| -> bool {
        let [parent] = parents[c].as_slice() else {
            return false;
        };
        let Expr::Apply { callee, args } = &nodes[*parent].expr else {
            return false;
        };
        std_of(callee) == Some(StdOp::TlcTLCSet)
            && matches!(args.as_ref(), [Arg::Expr { expr: key, .. }, Arg::Expr { expr: cond, .. }]
                if cond.index() == c
                    && matches!(&ir.node(*key).expr, Expr::Str(k) if k.as_ref() == "exit"))
    };
    (0..nodes.len()).all(|i| {
        let e = id(i);
        let Some(key) = read_key(e) else {
            return true;
        };
        if !matches!(&ir.node(key).expr, Expr::Str(_) | Expr::Num(_)) {
            return false;
        }
        if !is_duration(e) {
            return true;
        }
        let [cmp] = parents[i].as_slice() else {
            return false;
        };
        operands(id(*cmp)).is_some_and(|(a, b)| is_duration(a) != is_duration(b))
            && exit_condition(*cmp)
    })
}

/// Negative controls: by-construction invalid edits of a valid
/// breadth-first counterexample must be rejected.
#[cfg(test)]
mod negative_controls {
    #![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

    use std::sync::Arc;

    use super::{
        Check, ErrorClass, Run, TraceHost, Validation, ValidationRunError, endpoint_refusal,
        validate,
    };
    use crate::{Ending, Trace, TraceDoc};

    const SPEC: &str = "---- MODULE Count ----\nEXTENDS Naturals\nVARIABLE x\n\
        Init == x = 0\nNext == x' = x + 1\nSmall == x < 3\nTiny == x < 5\n====\n";

    fn model() -> dive_model::Model {
        let analysis = dive_sema::analyze_source("Count.tla", SPEC, &dive_sema::Options::default());
        let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
        let cfg = dive_config::parse("INIT Init\nNEXT Next\nINVARIANT Tiny Small\n")
            .into_config()
            .expect("cfg");
        dive_model::bind(ir, &cfg, &dive_model::BindOptions::tlc()).expect("bind")
    }

    fn trace(model: &dive_model::Model, xs: &[i64]) -> Trace {
        let states = xs.iter().map(|x| serde_json::json!({ "x": x })).collect();
        let doc = TraceDoc::behavior(states)
            .expect("states")
            .with_ending(Ending::Invariant("Small".to_owned()));
        Trace::decode(model, &doc).expect("decode")
    }

    fn rejected(model: &dive_model::Model, t: &Trace) -> Check {
        match validate(model, t).validation {
            Validation::Invalid(f) => f.check,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn endpoint_allocation_failure_has_no_completed_validation_report() {
        let model = model();
        let trace = trace(&model, &[0, 1]);
        let host = TraceHost::startup();
        let run = Run::private(&model, host, false);
        let error = crate::row_demand::reserve(&mut Vec::<u64>::new(), usize::MAX)
            .expect_err("actual allocation capacity overflow");
        let error =
            endpoint_refusal(&run, &trace, error, Some(1)).expect_err("no report on exhaustion");
        assert!(
            matches!(error,ValidationRunError::ResourceLimit{error,progress} if error.class()==ErrorClass::ResourceLimit&&progress.state==Some(1)&&progress.check==Some(Check::Ending))
        );
    }

    #[test]
    fn edits_of_a_valid_counterexample_are_rejected() {
        let m = model();
        let original = trace(&m, &[0, 1, 2, 3]);
        assert_eq!(validate(&m, &original).validation, Validation::Valid);
        // A dropped middle state, a dropped initial state, swapped states
        // and a changed value are not steps of the specification.
        assert_eq!(rejected(&m, &trace(&m, &[0, 1, 3])), Check::Next);
        assert_eq!(rejected(&m, &trace(&m, &[1, 2, 3])), Check::Init);
        assert_eq!(rejected(&m, &trace(&m, &[0, 2, 1, 3])), Check::Next);
        assert_eq!(rejected(&m, &trace(&m, &[0, 1, 7, 3])), Check::Next);
        // Cut short, the claimed invariant holds at the end.
        assert_eq!(rejected(&m, &trace(&m, &[0, 1, 2])), Check::Ending);
        // Another invariant is not violated at the end.
        let mut claim = original.clone();
        claim.ending = Ending::Invariant("Tiny".to_owned());
        assert_eq!(rejected(&m, &claim), Check::Ending);
        // An invariant the model does not have.
        claim.ending = Ending::Invariant("Missing".to_owned());
        assert_eq!(rejected(&m, &claim), Check::Ending);
    }
}
