//! Native temporal reports retain selected words and sealed facts, not graphs.

use std::sync::Arc;
use std::time::Instant;

use dive_config::ModelConfig;
use dive_ir::Ir;
use dive_liveness::analyze::periodic::Checks;
use dive_runtime::{CheckOptions, CheckResult, capture};
use dive_trace::{
    Ending, Report as ValidationReport, Trace, TraceDoc, Validation, ValidationRunError,
};

use crate::behavior::Step;

use super::{
    Error, Failure, Outcome, Report, Stage, bind_controlled, core_file_configuration, core_report,
    validate_native_document, validation_binding_failure, validation_checkpoint,
    validation_control, validation_run_error,
};
use dive_liveness::analyze::ExplorationEvidence;
use dive_liveness::analyze::periodic::external::{
    GraphCheck, NativeAnalysis, NativeFinal, NativeWord,
};

/// The steps of `word`, the closing one last. The captured edges name
/// them, except under a `VIEW`, where the word's states are not the ones
/// the edges connect.
fn word_steps(model: &dive_model::Model, word: &NativeWord) -> Vec<Step> {
    let closing = word
        .view_closing
        .as_ref()
        .or_else(|| word.states.get(word.back_to));
    let targets = word.states.iter().skip(1).chain(closing);
    word.states
        .iter()
        .zip(targets)
        .zip(&word.edges)
        .map(|((from, to), edge)| match &edge.label {
            None if from == to => Step::Stuttering,
            Some(label) if model.view.is_none() => Step::Action(label.clone()),
            _ => Step::find(model, from, to),
        })
        .collect()
}

/// Why a property was not evaluated when nothing is wrong with it.
const LIMIT: &str = "the run reached a limit or was canceled";

/// A temporal property without an answer, beside a violated one.
#[derive(Clone, Debug)]
pub(crate) struct Unevaluated {
    /// The property.
    pub(crate) property: String,
    /// TLC's code of the specification's error and its position.
    pub(crate) cause: Option<(u32, String)>,
    /// The note for the reader.
    pub(crate) note: String,
    /// The refusal that names the part of the property without a value, for a
    /// profile that reports no error beside a violation.
    pub(crate) refusal: Option<String>,
}

impl Unevaluated {
    fn unchecked(property: &str, reason: &str) -> Self {
        Self {
            property: property.to_owned(),
            cause: None,
            note: format!(
                "The temporal property {property} was not checked on this behavior: {reason}"
            ),
            refusal: None,
        }
    }

    fn new(
        model: &dive_model::Model,
        open: &dive_liveness::analyze::periodic::external::Open,
    ) -> Self {
        let Some((error, failure)) = &open.cause else {
            return Self::unchecked(&open.property, LIMIT);
        };
        let refusal = if error.is_free_primes() || error.is_renamed_enabled() {
            format!("{} (core)", error.message())
        } else {
            failure.to_string()
        };
        let location = dive_runtime::position(error, &model.ir)
            .unwrap_or_else(|| "an unknown position".to_owned());
        let mut open = if error.is_of_specification() {
            Self {
                property: open.property.clone(),
                note: format!(
                    "The temporal property {} cannot be evaluated on this behavior, at {location}: {}",
                    open.property,
                    error.message()
                ),
                cause: Some((error.ec().code(), location)),
                refusal: None,
            }
        } else {
            let reason = format!("{}, at {location}", error.message());
            Self::unchecked(&open.property, &reason)
        };
        open.refusal = Some(refusal);
        open
    }
}

/// A counterexample's document and its replay, with the steps to show.
pub(crate) struct Proved {
    document: TraceDoc,
    validation: ValidationReport,
    steps: Vec<Step>,
}

/// An independently validated native word from complete exploration.
#[derive(Clone, Debug)]
pub struct ValidatedNativeCounterexample {
    word: NativeWord,
    exploration: capture::CompleteEvidence,
    document: TraceDoc,
    validation: ValidationReport,
    steps: Vec<Step>,
}

impl ValidatedNativeCounterexample {
    /// Selected original states, edges, property names and loop position.
    #[must_use]
    pub const fn word(&self) -> &NativeWord {
        &self.word
    }

    /// Actual exhausted producer facts, without retained graph rows.
    #[must_use]
    pub const fn evidence(&self) -> &capture::CompleteEvidence {
        &self.exploration
    }

    /// Independently validated serialized native word.
    #[must_use]
    pub const fn document(&self) -> &TraceDoc {
        &self.document
    }

    /// Independent serialized replay, always valid.
    #[must_use]
    pub const fn validation(&self) -> &ValidationReport {
        &self.validation
    }

    /// What takes each state to the next one, as a report shows it.
    pub(crate) fn steps(&self) -> &[Step] {
        &self.steps
    }
}

/// An independently validated native word on a real unfinished prefix.
#[derive(Clone, Debug)]
pub struct ValidatedNativePrefix {
    word: NativeWord,
    exploration: capture::PrefixEvidence,
    document: TraceDoc,
    validation: ValidationReport,
    steps: Vec<Step>,
}

impl ValidatedNativePrefix {
    /// Selected original states, edges, property names and loop position.
    #[must_use]
    pub const fn word(&self) -> &NativeWord {
        &self.word
    }

    /// Actual successful prefix facts, which cannot supply completion.
    #[must_use]
    pub const fn evidence(&self) -> &capture::PrefixEvidence {
        &self.exploration
    }

    /// Independently validated serialized native word.
    #[must_use]
    pub const fn document(&self) -> &TraceDoc {
        &self.document
    }

    /// Independent serialized replay, always valid.
    #[must_use]
    pub const fn validation(&self) -> &ValidationReport {
        &self.validation
    }

    /// What takes each state to the next one, as a report shows it.
    pub(crate) fn steps(&self) -> &[Step] {
        &self.steps
    }
}

/// An independently validated finite prefix every extension of which violates
/// the property: TLC's finite-prefix ending (2116 with a finite trace). The
/// capture stopped at the first completed source, so exploration is unfinished.
#[derive(Clone, Debug)]
pub struct ValidatedBadPrefix {
    pub(super) property: String,
    states: Vec<dive_trace::State>,
    safety: Box<CheckResult>,
    counters: dive_runtime::Stats,
    document: TraceDoc,
    validation: ValidationReport,
    steps: Vec<Step>,
}

impl ValidatedBadPrefix {
    /// The violated temporal property.
    #[must_use]
    pub fn property(&self) -> &str {
        &self.property
    }

    /// The prefix's original states, from an initial state.
    #[must_use]
    pub fn states(&self) -> &[dive_trace::State] {
        &self.states
    }

    /// The safety result of the search up to the stop.
    #[must_use]
    pub fn safety_result(&self) -> &CheckResult {
        &self.safety
    }

    /// Actual counters at the stop, including any unexplored queue.
    #[must_use]
    pub const fn stats(&self) -> dive_runtime::Stats {
        self.counters
    }

    /// Independently validated serialized prefix, ending `bad-prefix`.
    #[must_use]
    pub const fn document(&self) -> &TraceDoc {
        &self.document
    }

    /// Independent serialized replay, always valid.
    #[must_use]
    pub const fn validation(&self) -> &ValidationReport {
        &self.validation
    }

    /// What takes each state to the next one, as a report shows it.
    pub(crate) fn steps(&self) -> &[Step] {
        &self.steps
    }
}

pub(super) fn facts(result: &CheckResult, stats: dive_runtime::Stats) -> ExplorationEvidence {
    ExplorationEvidence {
        stats,
        workers: result.workers.clone(),
        collision: result.collision.clone(),
        output: result.output.clone(),
        warnings: result.warnings.clone(),
    }
}

fn interrupted(
    control: &dive_runtime::budget::EvaluationControl,
    error: ValidationRunError,
) -> Failure {
    let (error, progress) = validation_run_error(control, error);
    let mut failure = Failure::before(error, Stage::Validation);
    failure.validation_progress = progress.map(Box::new);
    failure
}

fn rejected(word: &NativeWord, report: ValidationReport) -> Failure {
    Failure::before(
        Error::NativeValidation {
            word: Box::new(word.clone()),
            report: Box::new(report),
        },
        Stage::Validation,
    )
}

/// Confirms `word`, which names the property it was found for, and then what
/// `driver` finds about the other properties on it. The first step stands when
/// the second meets an error of another property or a limit of the run; those
/// properties are returned.
fn validate_word(
    ir: &Arc<Ir>,
    config: &ModelConfig,
    options: &CheckOptions,
    word: &mut NativeWord,
    driver: Option<&GraphCheck<'_>>,
) -> Result<(Proved, Vec<Unevaluated>), Failure> {
    let control =
        validation_control(options).map_err(|error| Failure::before(error, Stage::Validation))?;
    validation_checkpoint(&control).map_err(|error| interrupted(&control, error))?;
    // The source-bound model is fresh: retained native handles and its evaluator
    // are unavailable to this independent typed and serialized replay.
    let model =
        bind_controlled(ir, config, options, &control).map_err(validation_binding_failure)?;
    // Under a VIEW the analysis lifted its word to actual states, closing on
    // the loop's first state or on another state of its class, which the
    // trace lists after the loop (`dive_liveness::analyze`).
    let mut states = word.states.clone();
    let closure = match (&word.view_closing, model.view.is_some()) {
        (Some(closing), true) => {
            states.push(closing.clone());
            Closure::View
        }
        (None, true) => Closure::Concrete,
        (None, false) => Closure::Word,
        (Some(_), false) => {
            return Err(Failure::before(
                Error::Analysis(dive_liveness::analyze::AnalysisError::Inconsistent(
                    "a VIEW closure without a VIEW",
                )),
                Stage::Validation,
            ));
        }
    };
    let mut trace = Trace {
        labels: vec![None; states.len()],
        states,
        ending: Ending::Lasso {
            back_to: word.back_to,
        },
        length: Some(word.states.len()),
        properties: word.properties.clone(),
        occurrence: None,
        concrete_closure: closure == Closure::Concrete,
        view_closure: closure == Closure::View,
        unevaluated: other_names(&model, &word.properties),
        shift: None,
        trace_number: None,
        simulation: false,
        witnesses: Vec::new(),
        draws: Vec::new(),
    };
    // The strings that the search made in its states are new to this model.
    if let Some(own) = trace.with_strings_of(&model) {
        trace = own;
    }
    let mut report = dive_trace::validate_controlled(&model, &trace, control.clone())
        .map_err(|error| interrupted(&control, error))?;
    // A VIEW that drops the common prefix of a function of sequences closes
    // the loop on a state with a longer prefix: the loop proof by masking
    // fails, and the closing is a shifted one (#1848).
    if report.validation != Validation::Valid
        && closure == Closure::View
        && let Some(shifted) = shifted_closing(&model, &trace)
    {
        report = dive_trace::validate_controlled(&model, &shifted, control.clone())
            .map_err(|error| interrupted(&control, error))?;
        if report.validation == Validation::Valid {
            trace = shifted;
        }
    }
    if report.validation != Validation::Valid {
        return Err(rejected(word, report));
    }
    let document = trace
        .to_doc(&model)
        .map_err(|error| Failure::before(Error::Document(error), Stage::Document))?;
    let report = validate_native_document(&model, &document, &control)
        .map_err(|error| interrupted(&control, error))?;
    if report.validation != Validation::Valid {
        return Err(rejected(word, report));
    }
    let proved = Proved {
        document,
        validation: report,
        steps: word_steps(&model, word),
    };
    if trace.unevaluated.is_empty() {
        return Ok((proved, Vec::new()));
    }
    with_others(&model, &control, word, trace, proved, driver)
}

/// The configured temporal properties other than `named`, each once.
fn other_names(model: &dive_model::Model, named: &[String]) -> Vec<String> {
    let mut others: Vec<String> = Vec::new();
    for claim in model.property_claims() {
        if !named.contains(&claim.name) && !others.contains(&claim.name) {
            others.push(claim.name.clone());
        }
    }
    others
}

/// The second step of [`validate_word`]: `trace` is confirmed by `proved` and
/// says nothing about the other properties yet.
fn with_others(
    model: &dive_model::Model,
    control: &Arc<dive_runtime::budget::EvaluationControl>,
    word: &mut NativeWord,
    mut trace: Trace,
    proved: Proved,
    driver: Option<&GraphCheck<'_>>,
) -> Result<(Proved, Vec<Unevaluated>), Failure> {
    let unchecked = |names: &[String], reason: &str| {
        names
            .iter()
            .map(|name| Unevaluated::unchecked(name, reason))
            .collect::<Vec<_>>()
    };
    let Some(driver) = driver else {
        return Ok((proved, unchecked(&trace.unevaluated, LIMIT)));
    };
    let others = driver
        .others(word)
        .map_err(|error| Failure::before(Error::Analysis(error), Stage::Validation))?;
    let open = others
        .open
        .iter()
        .map(|open| Unevaluated::new(model, open))
        .collect();
    let first = std::mem::take(&mut trace.unevaluated);
    trace.unevaluated = others.open.into_iter().map(|open| open.property).collect();
    if trace.unevaluated == first {
        return Ok((proved, open));
    }
    let named: Vec<String> = model
        .property_claims()
        .iter()
        .map(|claim| &claim.name)
        .filter(|name| word.properties.contains(name) || others.violated.contains(name))
        .cloned()
        .collect();
    trace.properties.clone_from(&named);
    let Ok(report) = dive_trace::validate_controlled(model, &trace, control.clone()) else {
        return Ok((proved, unchecked(&first, LIMIT)));
    };
    match &report.validation {
        Validation::Valid => {}
        Validation::Unsupported(reason) => return Ok((proved, unchecked(&first, reason))),
        _ => return Err(rejected(word, report)),
    }
    let document = trace
        .to_doc(model)
        .map_err(|error| Failure::before(Error::Document(error), Stage::Document))?;
    word.properties = named;
    Ok((
        Proved {
            document,
            validation: report,
            steps: proved.steps,
        },
        open,
    ))
}

/// Validates a finite prefix as a bad prefix of `property` on a fresh model:
/// its steps, and that no extension of it can satisfy the property.
pub(crate) fn validate_bad_prefix(
    ir: &Arc<Ir>,
    config: &ModelConfig,
    options: &CheckOptions,
    property: &str,
    states: &[dive_trace::State],
) -> Result<Proved, Failure> {
    let rejected = |report| {
        rejected(
            &NativeWord {
                target_property: property.to_owned(),
                properties: Vec::new(),
                states: states.to_vec(),
                back_to: 0,
                edges: Vec::new(),
                view_closing: None,
            },
            report,
        )
    };
    let control =
        validation_control(options).map_err(|error| Failure::before(error, Stage::Validation))?;
    validation_checkpoint(&control).map_err(|error| interrupted(&control, error))?;
    let model =
        bind_controlled(ir, config, options, &control).map_err(validation_binding_failure)?;
    let mut trace = Trace {
        states: states.to_vec(),
        labels: vec![None; states.len()],
        ending: Ending::BadPrefix(property.to_owned()),
        length: Some(states.len()),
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
    };
    // The strings that the search made in its states are new to this model.
    if let Some(own) = trace.with_strings_of(&model) {
        trace = own;
    }
    let report = dive_trace::validate_controlled(&model, &trace, control.clone())
        .map_err(|error| interrupted(&control, error))?;
    if report.validation != Validation::Valid {
        return Err(rejected(report));
    }
    let document = trace
        .to_doc(&model)
        .map_err(|error| Failure::before(Error::Document(error), Stage::Document))?;
    let report = validate_native_document(&model, &document, &control)
        .map_err(|error| interrupted(&control, error))?;
    if report.validation != Validation::Valid {
        return Err(rejected(report));
    }
    Ok(Proved {
        document,
        validation: report,
        steps: states
            .windows(2)
            .map(|pair| Step::find(&model, &pair[0], &pair[1]))
            .collect(),
    })
}

/// The bad-prefix stop's report, after fresh independent validation.
#[allow(
    clippy::too_many_arguments,
    reason = "same native producer and independent proof boundary"
)]
pub(crate) fn core_bad_prefix_report(
    ir: &Arc<Ir>,
    config: &ModelConfig,
    options: &CheckOptions,
    property: String,
    states: Vec<dive_trace::State>,
    safety: CheckResult,
    counters: dive_runtime::Stats,
    checks: Option<Checks>,
    started: Instant,
    validated: Option<Proved>,
) -> Result<Report, Failure> {
    let symmetry_liveness = safety.symmetry_liveness.clone();
    let validated = match validated {
        Some(validated) => Ok(validated),
        None => validate_bad_prefix(ir, config, options, &property, &states),
    };
    match validated {
        Ok(proved) => Ok(Report {
            symmetry_liveness,
            outcome: Outcome::NativeBadPrefix(Box::new(ValidatedBadPrefix {
                property,
                states,
                safety: Box::new(safety),
                counters,
                document: proved.document,
                validation: proved.validation,
                steps: proved.steps,
            })),
            options: options.clone(),
            elapsed: started.elapsed(),
            periodic: checks,
            memory_samples: options.budget.memory_samples(),
            configuration: Some(core_file_configuration()),
            initial_property_error: None,
            unevaluated: Vec::new(),
            missing_part: None,
        }),
        Err(mut failure) => {
            failure.exploration = Some(Box::new(facts(&safety, counters)));
            failure.incomplete = true;
            failure.elapsed = started.elapsed();
            failure.periodic = checks.map(Box::new);
            failure.configuration = Some(Box::new(core_file_configuration()));
            failure.symmetry_liveness = symmetry_liveness.map(Box::new);
            Err(failure)
        }
    }
}

/// `trace`, whose last state is a `VIEW` closing successor, as a lasso that
/// closes on a shifted state instead ([`dive_trace::Shift`]): the closing
/// is the loop's first state with a sequence inserted after the loop's
/// common prefix in every sequence of one variable. `None` when no
/// variable's sequences explain the closing that way.
fn shifted_closing(model: &dive_model::Model, trace: &Trace) -> Option<Trace> {
    let Ending::Lasso { back_to } = trace.ending else {
        return None;
    };
    let states: Vec<Vec<dive_value::Value>> = trace
        .states
        .iter()
        .map(|s| s.iter().cloned().collect::<Option<Vec<_>>>())
        .collect::<Option<_>>()?;
    let (closing, word) = states.split_last()?;
    let loop_states = word.get(back_to..)?;
    let var = (0..model.ir.vars().len()).find_map(|var| {
        let shifted = dive_liveness::view::shift::Shifted { var };
        dive_liveness::view::shift::inserted(model, shifted, loop_states, closing)
            .filter(|w| !w.is_empty())
            .map(|w| (var, w))
    });
    let (var, w) = var?;
    let mut out = trace.clone();
    out.states.pop();
    out.labels.pop();
    out.view_closure = false;
    out.shift = Some(dive_trace::ShiftClosure {
        var,
        prefix: dive_value::Value::tuple(w),
    });
    Some(out)
}

/// How a lifted word's loop closes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Closure {
    /// As the analysis selected it: no `VIEW`.
    Word,
    /// On the state the loop goes back to.
    Concrete,
    /// On a successor with that state's `VIEW`, the last of the states.
    View,
}

fn outcome(
    ir: &Arc<Ir>,
    config: &ModelConfig,
    options: &CheckOptions,
    analysis: NativeAnalysis,
    driver: Option<&GraphCheck<'_>>,
) -> Result<(Outcome, Vec<Unevaluated>), Failure> {
    match analysis {
        NativeAnalysis::Final(NativeFinal::Holds(evidence)) => {
            Ok((Outcome::NativeHolds(Box::new(evidence)), Vec::new()))
        }
        NativeAnalysis::Final(NativeFinal::Candidate(mut word, evidence)) => {
            let (proved, open) =
                validate_word(ir, config, options, &mut word, driver).map_err(|mut failure| {
                    failure.exploration =
                        Some(Box::new(facts(evidence.safety_result(), evidence.stats())));
                    failure
                })?;
            let outcome = Outcome::NativeViolation(Box::new(ValidatedNativeCounterexample {
                word,
                exploration: evidence,
                document: proved.document,
                validation: proved.validation,
                steps: proved.steps,
            }));
            Ok((outcome, open))
        }
        NativeAnalysis::Prefix(mut prefix) => {
            let (proved, open) = validate_word(ir, config, options, &mut prefix.word, driver)
                .map_err(|mut failure| {
                    failure.exploration = Some(Box::new(facts(
                        prefix.exploration.safety_result(),
                        prefix.exploration.stats(),
                    )));
                    failure.incomplete = true;
                    failure
                })?;
            let outcome = Outcome::NativePrefixViolation(Box::new(ValidatedNativePrefix {
                word: prefix.word,
                exploration: prefix.exploration,
                document: proved.document,
                validation: proved.validation,
                steps: proved.steps,
            }));
            Ok((outcome, open))
        }
    }
}

/// Finishes the real native producer through the same independent proof boundary.
/// `driver` evaluates the other properties on a violation's word; without it
/// the report names them as not checked.
#[allow(
    clippy::too_many_arguments,
    reason = "same native producer and independent proof boundary"
)]
pub(crate) fn core_native_report(
    ir: &Arc<Ir>,
    config: &ModelConfig,
    options: &CheckOptions,
    result: Result<(NativeAnalysis, Checks), dive_liveness::analyze::periodic::PeriodicFailure>,
    periodic: bool,
    symmetry_liveness: dive_model::SymmetryLivenessResolution,
    started: Instant,
    driver: Option<&GraphCheck<'_>>,
) -> Result<Report, Failure> {
    let (analysis, checks) = match result {
        Ok(value) => value,
        // Reuse the existing error/Safety transport. This branch constructs no
        // graph or completed result, and retains the actual failure facts.
        Err(failure) => {
            let result = core_report(
                ir,
                config,
                options,
                failure,
                periodic,
                symmetry_liveness,
                started,
            );
            return result
                .map(|mut report| {
                    report.configuration = Some(core_file_configuration());
                    report
                })
                .map_err(|mut failure| {
                    failure.configuration = Some(Box::new(core_file_configuration()));
                    failure
                });
        }
    };
    match outcome(ir, config, options, analysis, driver) {
        Ok((outcome, unevaluated)) => Ok(Report {
            symmetry_liveness: Some(symmetry_liveness),
            outcome,
            options: options.clone(),
            elapsed: started.elapsed(),
            periodic: periodic.then_some(checks),
            memory_samples: options.budget.memory_samples(),
            configuration: Some(core_file_configuration()),
            initial_property_error: None,
            unevaluated,
            missing_part: None,
        }),
        Err(mut failure) => {
            failure.elapsed = started.elapsed();
            failure.periodic = periodic.then(|| Box::new(checks));
            failure.configuration = Some(Box::new(core_file_configuration()));
            failure.symmetry_liveness = Some(Box::new(symmetry_liveness));
            Err(failure)
        }
    }
}

/// Retains the actual producer boundary when a checked capture factory is
/// interrupted. No completion evidence is manufactured by this failure path.
pub(crate) fn core_capture_stop(
    verdict: dive_runtime::Verdict,
    safety: &CheckResult,
    completed: bool,
    started: Instant,
    checks: Option<Checks>,
) -> Failure {
    let error = match verdict {
        dive_runtime::Verdict::Stopped(stopped) => {
            dive_liveness::analyze::AnalysisError::Stopped(stopped)
        }
        dive_runtime::Verdict::BudgetMeasurement { error } => {
            dive_liveness::analyze::AnalysisError::BudgetMeasurement(error)
        }
        dive_runtime::Verdict::ResourceLimit { .. } => {
            dive_liveness::analyze::AnalysisError::Limit(
                "native source-row allocation or evaluation resources",
            )
        }
        dive_runtime::Verdict::Unsupported { feature } => {
            dive_liveness::analyze::AnalysisError::UnsupportedValue(feature)
        }
        _ => dive_liveness::analyze::AnalysisError::Inconsistent("non-budget capture stop"),
    };
    let mut failure = Failure::before(
        Error::Analysis(error),
        Stage::Analysis(dive_liveness::analyze::Stage::Capture),
    );
    failure.exploration = safety.stats.map(|stats| Box::new(facts(safety, stats)));
    failure.incomplete = !completed;
    failure.elapsed = started.elapsed();
    failure.periodic = checks.map(Box::new);
    failure.configuration = Some(Box::new(core_file_configuration()));
    failure.symmetry_liveness = safety.symmetry_liveness.clone().map(Box::new);
    failure
}

/// A budget stop of Core's start-up work, found before the temporal route
/// plans or captures: stage and phase `check-startup`, no capture,
/// and the start-up output printed so far.
pub(crate) fn core_startup_stop(
    verdict: dive_runtime::Verdict,
    started: Instant,
    checks: Option<Checks>,
    symmetry_liveness: dive_model::SymmetryLivenessResolution,
    output: Vec<dive_model::Message>,
) -> Failure {
    let error = match verdict {
        dive_runtime::Verdict::Stopped(stopped) => {
            dive_liveness::analyze::AnalysisError::Stopped(stopped)
        }
        dive_runtime::Verdict::BudgetMeasurement { error } => {
            dive_liveness::analyze::AnalysisError::BudgetMeasurement(error)
        }
        _ => dive_liveness::analyze::AnalysisError::Inconsistent("non-budget start-up stop"),
    };
    let mut failure = Failure::before(Error::Analysis(error), Stage::Startup);
    failure.elapsed = started.elapsed();
    failure.periodic = checks.map(Box::new);
    failure.configuration = Some(Box::new(core_file_configuration()));
    failure.symmetry_liveness = Some(Box::new(symmetry_liveness));
    failure.binding_output = output;
    failure
}

/// TLC's start-up tautology (2253) found by Core before any ASSUME: stage
/// `planning`, no capture, and the binder's output.
pub(crate) fn core_startup_tautology(
    started: Instant,
    checks: Option<Checks>,
    symmetry_liveness: Option<dive_model::SymmetryLivenessResolution>,
    output: Vec<dive_model::Message>,
) -> Failure {
    let error = dive_liveness::analyze::AnalysisError::StartupTautology { output };
    let mut failure = Failure::before(
        Error::Analysis(error),
        Stage::Analysis(dive_liveness::analyze::Stage::Planning),
    );
    failure.elapsed = started.elapsed();
    failure.periodic = checks.map(Box::new);
    failure.configuration = Some(Box::new(core_file_configuration()));
    failure.symmetry_liveness = symmetry_liveness.map(Box::new);
    failure
}

#[allow(
    clippy::too_many_arguments,
    reason = "same native producer and source-validation boundary"
)]
pub(crate) fn core_source_row_failure(
    ir: &Arc<Ir>,
    config: &ModelConfig,
    options: &CheckOptions,
    state: dive_liveness::analyze::StateEvaluation,
    safety: &CheckResult,
    checks: Option<Checks>,
    started: Instant,
) -> Failure {
    let error = dive_liveness::analyze::AnalysisError::Atom {
        property: state.property().into(),
        source: Box::new(state.source().clone()),
        detail: state.cause().to_string(),
    };
    let mut failure = Failure::before(
        Error::Analysis(error),
        Stage::Analysis(dive_liveness::analyze::Stage::Capture),
    );
    failure.exploration = safety.stats.map(|stats| Box::new(facts(safety, stats)));
    failure.state_evaluation = Some(Box::new(state));
    failure.incomplete = true;
    failure.periodic = checks.map(Box::new);
    failure.configuration = Some(Box::new(core_file_configuration()));
    failure.symmetry_liveness = safety.symmetry_liveness.clone().map(Box::new);
    let mut failure = super::finish_row_failure(ir, config, options, failure);
    failure.elapsed = started.elapsed();
    failure
}

/// Core's own temporal analysis of a model, recovered from its validated
/// report: the final analysis, or with `prefix` the first due prefix of an
/// every-level schedule. Test inputs replay the validation boundary on it.
#[cfg(test)]
#[allow(clippy::panic, reason = "test fixture producer")]
pub(crate) fn core_analysis(
    ir: &Arc<Ir>,
    config: &ModelConfig,
    options: &CheckOptions,
    tlc: bool,
    prefix: bool,
) -> NativeAnalysis {
    use dive_liveness::analyze::periodic::Schedule;
    use dive_liveness::analyze::periodic::external::NativePrefix;
    let opts = dive_core::Opts::default();
    let prepared = crate::core_engine::prepare(ir, config, options, tlc, opts, true)
        .unwrap_or_else(|r| panic!("core refused: {:?}", r.verdict));
    let route = prefix.then_some(Schedule {
        min_states: 2,
        growth_factor: 1,
    });
    let outcome = crate::core_temporal::check(
        ir,
        config,
        options,
        (tlc, opts),
        prepared,
        route.map(|schedule| {
            (
                schedule,
                crate::TemporalMode::Ordinary,
                dive_explore::storage::InitialStates::All,
            )
        }),
        &mut crate::core_engine::CoreRun::default(),
    );
    let crate::core_engine::CoreOutcome::Temporal(report) = outcome else {
        panic!("core temporal report: {outcome:?}")
    };
    match report.outcome {
        Outcome::NativeHolds(evidence) => NativeAnalysis::Final(NativeFinal::Holds(*evidence)),
        Outcome::NativeViolation(word) => {
            NativeAnalysis::Final(NativeFinal::Candidate(word.word, word.exploration))
        }
        Outcome::NativePrefixViolation(word) => NativeAnalysis::Prefix(NativePrefix {
            word: word.word,
            exploration: word.exploration,
        }),
        Outcome::NativeBadPrefix(_) | Outcome::Safety(_) => panic!("native outcome"),
    }
}

#[cfg(test)]
#[allow(
    clippy::expect_used,
    clippy::panic,
    reason = "actual finite producer and independent proof controls"
)]
mod tests {
    use super::*;
    use dive_liveness::analyze::AnalysisError;

    /// Core's own analysis of a two-state model, so the validation boundary
    /// can be replayed on it (or on a forged copy of it).
    fn input(
        tlc: bool,
        holds: bool,
        prefix: bool,
    ) -> (Arc<Ir>, ModelConfig, CheckOptions, NativeAnalysis) {
        let atom = if holds { "x<=1" } else { "x=2" };
        let source = format!(
            "---- MODULE NativeReport ----\nEXTENDS Naturals\nVARIABLE x\nInit == x=0\nNext == x'=1-x\nP == []<>({atom})\n====\n"
        );
        let parsed =
            dive_sema::analyze_source("NativeReport.tla", &source, &dive_sema::Options::default());
        assert!(parsed.accepted());
        let ir = Arc::new(dive_ir::lower(&parsed).expect("IR"));
        let config = dive_config::parse("INIT Init\nNEXT Next\nPROPERTY P\n")
            .into_config()
            .expect("config");
        let mut options = if tlc {
            CheckOptions::tlc(0, 0)
        } else {
            CheckOptions::dive(0)
        };
        options.workers = 1;
        let analysis = core_analysis(&ir, &config, &options, tlc, prefix);
        (ir, config, options, analysis)
    }

    #[test]
    fn actual_final_and_prefix_words_require_fresh_typed_and_serialized_proof() {
        for tlc in [false, true] {
            let (ir, config, options, analysis) = input(tlc, true, false);
            let (Outcome::NativeHolds(evidence), _) =
                outcome(&ir, &config, &options, analysis, None).expect("holding")
            else {
                panic!("native holds")
            };
            assert_eq!(evidence.stats().distinct, 2);
            assert_eq!(evidence.stats().left_on_queue, 0);
            for prefix in [false, true] {
                let (ir, config, options, analysis) = input(tlc, false, prefix);
                let actual =
                    outcome(&ir, &config, &options, analysis, None).expect("validated native word");
                match actual.0 {
                    Outcome::NativeViolation(word) => {
                        assert!(!prefix);
                        assert_eq!(word.validation().validation, Validation::Valid);
                        assert_eq!(word.word().target_property, "P");
                        assert_eq!(word.document().properties, ["P"]);
                        assert_eq!(word.evidence().stats().left_on_queue, 0);
                    }
                    Outcome::NativePrefixViolation(word) => {
                        assert!(prefix);
                        assert_eq!(word.validation().validation, Validation::Valid);
                        assert!(word.evidence().stats().left_on_queue > 0);
                        assert_eq!(word.word().target_property, "P");
                    }
                    _ => panic!("native violation kind"),
                }
            }
        }
    }

    #[test]
    fn forged_word_is_not_promoted_and_keeps_actual_complete_or_prefix_facts() {
        for prefix in [false, true] {
            let (ir, config, options, mut analysis) = input(true, false, prefix);
            let word = match &mut analysis {
                NativeAnalysis::Final(NativeFinal::Candidate(word, _)) => word,
                NativeAnalysis::Prefix(prefix) => &mut prefix.word,
                NativeAnalysis::Final(_) => panic!("actual candidate"),
            };
            word.states[0] = Arc::from([Some(dive_value::Value::from(999))]);
            let failure = outcome(&ir, &config, &options, analysis, None).expect_err("forged Init");
            assert!(
                matches!(failure.error(), Error::NativeValidation { report, .. } if matches!(report.validation, Validation::Invalid(_)))
            );
            assert_eq!(failure.incomplete, prefix);
            assert!(failure.exploration.is_some());
        }
    }

    #[test]
    fn expired_validation_cannot_certify_a_native_word() {
        for prefix in [false, true] {
            let (ir, config, mut options, analysis) = input(true, false, prefix);
            let watch = dive_runtime::budget::Budget::new(Some(std::time::Duration::ZERO), None)
                .start()
                .expect("watchdog")
                .expect("armed");
            options.budget = watch.budget().clone();
            let failure =
                outcome(&ir, &config, &options, analysis, None).expect_err("validation stopped");
            assert!(matches!(
                failure.error(),
                Error::Analysis(AnalysisError::Stopped(_))
            ));
            assert_eq!(failure.incomplete, prefix);
            assert_eq!(
                failure
                    .validation_progress
                    .expect("real progress")
                    .checks_passed,
                0
            );
            assert!(failure.exploration.is_some());
        }
    }
}
