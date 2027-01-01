//! Temporal properties on Core.
//!
//! Core explores and reports its native rows and CSR
//! ([`crate::core_native_graph::NativeSink`]); `dive-liveness`'s planning,
//! completed-level and final checks
//! ([`dive_liveness::analyze::periodic::external::GraphCheck`]), validation
//! and report finish the run. A safety ending is reported as the safety
//! route reports it. What Core does not reproduce exactly is refused by
//! name: `dive_runtime::capture`'s refusals, the options its route
//! excludes, other behavior-graph stops, and temporal failures whose report
//! Core does not build (planning, evaluation and validation failures).
//! Budget and resource stops in temporal analysis are reported as stops.

use std::sync::Arc;
use std::time::Instant;

use dive_ir::Ir;
use dive_liveness::analyze::periodic::Schedule;
use dive_liveness::analyze::periodic::external::{GraphCheck, NativeAnalysis};
use dive_runtime::budget::{EvaluationControl, Phase};
use dive_runtime::capture::{CsrCapture, CsrComplete, CsrPrefix};
use dive_runtime::{CheckOptions, CheckResult, Verdict};

use crate::core_engine::{CoreOutcome, CoreRun, Prepared, Search};
use crate::core_native_graph::{NativeGraph, NativeSink};
use crate::core_native_values::NativeValues;

mod certain;
mod initial_note;
mod label_error;
mod word_error;
mod work;

/// The completed-level schedule and which properties it searches. `None`
/// selects a final check only.
pub(crate) type Route = Option<(
    Schedule,
    crate::TemporalMode,
    dive_explore::storage::InitialStates,
)>;

/// The refusal of a start-up tautology on a route that does not report it.
pub(crate) const STARTUP_TAUTOLOGY: &str =
    "temporal properties that hold for every behavior (TLC error 2253) on this route (core)";

/// What a temporal analysis that Core does not report as an error or a
/// verdict could not do: the reason the analysis gave, with its source
/// position when it has one.
fn unreported(error: &dive_liveness::analyze::AnalysisError) -> String {
    use dive_liveness::analyze::AnalysisError;
    match error {
        AnalysisError::StartupTautology { .. } => STARTUP_TAUTOLOGY.into(),
        AnalysisError::Exploration(result) => match &result.verdict {
            Verdict::Unsupported { feature } => feature.clone(),
            _ => error.to_string(),
        },
        _ => error.to_string(),
    }
}

/// [`unreported`] for a failure of the whole temporal check. A word that
/// independent validation did not accept is never a verdict.
fn unconfirmed(error: &crate::temporal::Error) -> String {
    use crate::temporal::Error;
    use dive_trace::Validation;
    match error {
        Error::Analysis(error) => unreported(error),
        Error::NativeValidation { report, .. }
        | Error::Validation { report, .. }
        | Error::PrefixValidation { report, .. }
        | Error::EndpointValidation { report } => {
            let found = "the search found a temporal counterexample that independent replay";
            match &report.validation {
                Validation::Unsupported(reason) => format!("{found} could not confirm: {reason}"),
                // A rejected word is an internal error, so this one does not
                // read back.
                Validation::Invalid(failure) => format!(
                    "{found} could not confirm: the trace does not read back: {}",
                    failure.detail
                ),
                _ => error.to_string(),
            }
        }
        _ => error.to_string(),
    }
}

fn refused(feature: impl Into<String>, options: &CheckOptions, ir: &Ir) -> CoreOutcome {
    CoreOutcome::Checked(Box::new(crate::core_engine::result(
        Verdict::Unsupported {
            feature: feature.into(),
        },
        options,
        ir,
    )))
}

/// Actual privately bound native and reference domains, never a source-name
/// projection. Prepared is constructed only from IR/config via fresh binding;
/// it accepts no external bound model, value provider or callable.
pub(crate) fn fixed_name_domain(prepared: &Prepared) -> bool {
    let model = &prepared.model;
    let strings = prepared.store.strings();
    let count = model.evaluator.startup_names();
    strings.is_sealed()
        && strings.order() == dive_core::strings::StringOrder::Token
        && strings.len() == count
        && model.names.len() == count
        && model.validate_context().is_ok()
        && (0..count).all(|i| {
            u32::try_from(i).is_ok_and(|token| {
                matches!((strings.text(token), model.names.resolve(token)),
                    (Some(text), Some(atom)) if text.as_ref() == atom.as_str())
            })
        })
}

/// How a temporal capture is scheduled, decided before the search from the
/// bound model alone, so that no parallel capture is started and undone.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct CaptureWidth {
    /// The workers the capture uses.
    pub(crate) workers: usize,
    /// Whether the capture runs on the concrete pool, whose admission checks
    /// [`dive_runtime::capture::refusal`] then applies.
    pub(crate) pool: bool,
    /// Why one worker captures although more were requested.
    pub(crate) one_worker: Option<String>,
}

/// The width of this temporal capture.
///
/// A model whose effects or runtime names keep its capture off the concrete
/// pool ([`dive_runtime::capture::pool_sequential`]) is captured inline with
/// one worker, exactly as `--workers 1` captures it, instead of being refused.
/// Runtime names in a proved fixed startup domain keep the requested width
/// off the pool. `--sequential` captures inline with one worker at any
/// requested width, as it does on a safety check.
pub(crate) fn capture_width(options: &CheckOptions, prepared: &Prepared) -> CaptureWidth {
    let requested = if options.sequential {
        1
    } else {
        options.workers.max(1)
    };
    let model = &prepared.model;
    if requested == 1
        || (fixed_name_domain(prepared) && dive_runtime::capture::runtime_names_only(model))
    {
        return CaptureWidth {
            workers: requested,
            pool: false,
            one_worker: None,
        };
    }
    if !dive_runtime::capture::pool_sequential(model) {
        return CaptureWidth {
            workers: requested,
            pool: true,
            one_worker: None,
        };
    }
    let what = if model.sequential.is_empty() {
        "start-up or configured effects".to_owned()
    } else {
        model.sequential.join("; ")
    };
    CaptureWidth {
        workers: 1,
        pool: false,
        one_worker: Some(format!(
            "the temporal capture has effects or runtime names ({what}): the core captures the behavior graph in order with one worker"
        )),
    }
}

/// Why Core does not run this temporal check before its search.
pub(crate) fn static_refusal(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    prepared: &Prepared,
) -> Option<String> {
    if let Some(reason) = dive_runtime::admission::route_exclusion(ir, config, options) {
        return Some(format!("temporal properties with {reason} (core)"));
    }
    let width = capture_width(options, prepared);
    // A requested width captured with one worker keeps (and extends to every
    // predicate scope) the pool's context check, so the fallback never admits
    // a model the pool would refuse as foreign.
    if width.one_worker.is_some() && prepared.model.validate_context().is_err() {
        return Some(
            "temporal properties: concrete pool capture foreign IR or name table (core)".into(),
        );
    }
    // A VIEW's quotient is certified after the search (`crate::core_view`).
    if let Some(reason) =
        dive_runtime::capture::refusal_with(&prepared.model, options, width.pool, true)
    {
        return Some(format!("temporal properties: {reason} (core)"));
    }
    let specification = config.specification.as_ref().map(|name| name.text.as_str());
    if prepared.model.evaluator.options().is_tlc()
        && crate::symbolic::names_step(&prepared.model, specification)
    {
        return Some(
            "ENABLED that reads the next state through a LET name, inside an instance that renames a variable, under --compat=tlc; the default profile can answer it (core)".into(),
        );
    }
    if prepared.plan.effects.prints {
        return Some("Print or PrintT with temporal properties (core)".into());
    }
    if prepared.plan.effects.draws {
        return Some(
            "RandomElement or a Randomization operator with temporal properties (core)".into(),
        );
    }
    if prepared.plan.effects.registers {
        return Some("TLCSet or TLCGet with temporal properties (core)".into());
    }
    None
}

/// The start of the refusal of a check under a `VIEW` whose quotient is not
/// certified, after [`VIEW_TEMPORAL`] when the check has temporal
/// properties; the reason and ` (core)` follow. The check then falls back
/// to the concrete graph (`crate::check`).
pub(crate) const VIEW_UNCERTIFIED: &str = "a VIEW whose classes may differ: ";

/// What precedes [`VIEW_UNCERTIFIED`] in the refusal of a temporal check.
pub(crate) const VIEW_TEMPORAL: &str = "temporal properties with ";

/// The refusal of a temporal check under a certified `VIEW` that ends
/// without a completed analysis.
const VIEW_FAILURE: &str =
    "a temporal check under a VIEW that ends before its analysis completes (core)";

/// The refusal of a temporal violation under a certified `VIEW` whose word
/// could not be lifted to actual steps with its labels, or named on them.
const VIEW_UNLIFTED: &str = "a temporal violation under a VIEW whose counterexample Core cannot build from actual steps (core)";

/// An evaluation error in the temporal analysis under a certified VIEW.
const VIEW_ERROR: &str =
    "a temporal evaluation error under a VIEW, which Core does not report yet (core)";

/// Runs the temporal check of a prepared model on Core.
#[allow(
    clippy::too_many_lines,
    reason = "the stages of a temporal core run, in order"
)]
pub(crate) fn check(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    (profile_tlc, core_opts): (bool, dive_core::Opts),
    prepared: Prepared,
    route: Route,
    run: &mut CoreRun,
) -> CoreOutcome {
    check_configured(
        ir,
        config,
        options,
        (profile_tlc, core_opts),
        prepared,
        route,
        run,
        crate::temporal::core_file_configuration(),
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "same owned temporal-operation boundary"
)]
fn check_configured(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    profile: (bool, dive_core::Opts),
    prepared: Prepared,
    route: Route,
    run: &mut CoreRun,
    configuration: crate::temporal::Configuration,
) -> CoreOutcome {
    #[cfg(test)]
    let ir = &resource_tests::planted(ir);
    // Hold the exact reference Arc used by GraphCheck and its model's scopes.
    // It is append-only; no successful branch can hide an intervening new token.
    let names = Arc::clone(&prepared.model.names);
    let guarded = fixed_name_domain(&prepared);
    let count = names.len();
    let outcome = check_configured_inner(
        ir,
        config,
        options,
        profile,
        prepared,
        route,
        run,
        configuration,
    );
    guard_outcome(guarded, &names, count, outcome, options, ir)
}

fn guard_outcome(
    guarded: bool,
    names: &dive_value::Interner,
    count: usize,
    outcome: CoreOutcome,
    options: &CheckOptions,
    ir: &Ir,
) -> CoreOutcome {
    if !guarded || names.len() == count {
        return outcome;
    }
    match &outcome {
        CoreOutcome::TemporalFailure(failure)
            if !matches!(
                failure.error(),
                crate::temporal::Error::Analysis(
                    dive_liveness::analyze::AnalysisError::Atom { .. }
                )
            ) || !state_label_error(failure.state_evaluation()) =>
        {
            outcome
        }
        CoreOutcome::Checked(result)
            if matches!(
                result.verdict,
                Verdict::Stopped(_)
                    | Verdict::ResourceLimit { .. }
                    | Verdict::BudgetMeasurement { .. }
                    | Verdict::InternalError { .. }
            ) =>
        {
            outcome
        }
        _ => refused(
            "temporal reference evaluation created a name outside the proved startup domain (core)",
            options,
            ir,
        ),
    }
}

#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "one producer route with injectable exact caller resource controls"
)]
fn check_configured_inner(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    (profile_tlc, core_opts): (bool, dive_core::Opts),
    prepared: Prepared,
    route: Route,
    run: &mut CoreRun,
    configuration: crate::temporal::Configuration,
) -> CoreOutcome {
    let started = Instant::now();
    if let Some(feature) = static_refusal(ir, config, options, &prepared) {
        return refused(feature, options, ir);
    }
    let CaptureWidth {
        workers,
        one_worker,
        ..
    } = capture_width(options, &prepared);
    let Prepared {
        model,
        host: _,
        start,
        store,
        plan,
        compile_time,
        assumption_interrupted: _,
    } = prepared;
    // The analysis sees the width the capture runs at, so `--sequential`
    // takes the one-worker analysis path at any requested width. Reports
    // keep `options` and its requested width.
    let analysis = CheckOptions {
        workers: workers.min(options.workers.max(1)),
        ..options.clone()
    };
    let analysis = if options.sequential {
        &analysis
    } else {
        options
    };
    let mut graph_check = match GraphCheck::prepare(
        &model,
        analysis,
        configuration.limits,
        configuration.acceptance,
        configuration.graph_labels,
        route.map(|(schedule, _, _)| schedule),
    ) {
        Ok(check) if route.is_some_and(|(_, mode, _)| mode == crate::TemporalMode::PeriodicAll) => {
            check.with_all_prefix_properties()
        }
        Ok(check) => check,
        Err(failure) => {
            return report_outcome(
                crate::temporal::core_native_report(
                    ir,
                    config,
                    options,
                    Err(*failure),
                    route.is_some(),
                    model.symmetry_liveness().clone(),
                    started,
                    None,
                ),
                options,
                ir,
            );
        }
    };
    let budget = &options.budget;
    let poll = || !matches!(budget.poll(), Ok(None));
    let explore_started = Instant::now();
    let control = match EvaluationControl::new(budget, Phase::Capture) {
        Ok(control) => control,
        Err(error) => return internal(&error.to_string(), options, ir),
    };
    // Whether a source-row program exists is decided when the first source
    // turns out to have only itself as successor: the inspection reads every
    // producer of the model and most searches never need it.
    let source_setup = Some(crate::core_native_graph::SourceRowSetup {
        ir: ir.clone(),
        config: config.clone(),
        options: analysis.clone(),
        limits: configuration.limits,
        graph_labels: configuration.graph_labels,
    });
    let mut atoms = match crate::core_native_atoms::NativeAtoms::prepare(
        &model,
        &store,
        &graph_check,
        &control,
        core_opts,
    ) {
        Ok(atoms) => atoms,
        Err(verdict) => {
            let safety = crate::core_engine::result(verdict.clone(), options, ir);
            return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                verdict,
                &safety,
                false,
                started,
                graph_check.periodic_checks(),
            )));
        }
    };
    // With every atom native, values are read only for an actual fallback,
    // source-row check or report; admission waits for that read.
    if !start.has_diagnostics() {
        atoms.enable_live_emissions(&model, options);
    }
    let defer_admission = atoms.all_native();
    // TLC's finite-prefix ending (#1788): with a claim whose violation
    // normalizes to `TRUE`, its tableau reaches an accepting sink at the first
    // completed source, which ends the run with that prefix, whatever the
    // other claims are.
    let every_behavior =
        dive_liveness::analyze::startup_violated_property(&model, options, configuration.limits)
            .map(str::to_owned);
    // D-055: in both profiles, a property ends once a checked completed
    // level's explored graph holds a prefix that no extension can satisfy and
    // fresh independent validation refutes it. TLC also ends this
    // class with a finite trace, while it expands the states at the prefix's
    // depth; so the stop waits until that level is expanded and its
    // successors checked, and any safety error TLC reaches first is reported
    // first by the ordinary path. A property whose prefix was not proved
    // keeps the ordinary path.
    let mut unproved = std::collections::BTreeSet::new();
    let mut bad_prefix_search =
        every_behavior.is_none() && graph_check.bad_prefix_possible(&unproved);
    let mut bad_prefix_checked = 0_u64;
    let mut pending_prefix: Option<BadPrefix> = None;
    let mut level_prefix: Option<BadPrefix> = None;
    let mut on_level = |level: u64, graph: &NativeGraph, values: &mut NativeValues<'_>, stats| {
        if let Some(pending) = pending_prefix.take() {
            if prefix_level_expanded(&pending.0.states, stats) {
                level_prefix = Some(pending);
                return Ok(true);
            }
            // Until then nothing else may end the run first.
            pending_prefix = Some(pending);
            return Ok(false);
        }
        let due = graph_check.native_level_due(stats);
        // The last level is always checked: no later one can show its prefix.
        let probe = bad_prefix_search
            && (stats.left_on_queue == 0 || bad_prefix_due(stats.distinct, bad_prefix_checked));
        // Final-only and not-yet-due levels do not scan any retained CSR.
        if !due && !probe {
            return Ok(false);
        }
        let csr = CsrCapture::checked_targets(graph.input(), graph.limits(), &control)?;
        if probe {
            bad_prefix_checked = stats.distinct;
            // Anything short of a refuted word leaves the run on its ordinary
            // path, as before this search existed.
            while bad_prefix_search {
                let mut read = crate::core_native_atoms::Reader::new(graph, values, &mut atoms);
                read.live_prefix(true);
                read.live_emission_capture(&csr);
                let word =
                    match graph_check.bad_prefix_native_with_reader(&unproved, &csr, &mut read) {
                        Ok(Some(word)) => word,
                        Ok(None) => break,
                        Err(_) => {
                            bad_prefix_search = false;
                            break;
                        }
                    };
                if let Ok(proved) = crate::temporal::validate_bad_prefix(
                    ir,
                    config,
                    options,
                    &word.property,
                    &word.states,
                ) {
                    let found = (word, proved);
                    if prefix_level_expanded(&found.0.states, stats) {
                        level_prefix = Some(found);
                        return Ok(true);
                    }
                    pending_prefix = Some(found);
                    return Ok(false);
                }
                unproved.insert(word.property);
                bad_prefix_search = graph_check.bad_prefix_possible(&unproved);
            }
            if !due {
                return Ok(false);
            }
        }
        let mut read = crate::core_native_atoms::Reader::new(graph, values, &mut atoms);
        read.live_prefix(true);
        read.live_emission_capture(&csr);
        Ok(graph_check.level_native_with_reader(level, &csr, stats, &mut read))
    };
    let mut sink = match NativeSink::new(
        &model,
        Arc::clone(&store),
        configuration.limits.capture,
        options,
        Some(&mut on_level),
    ) {
        Ok(sink) => sink,
        Err(verdict @ (Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })) => {
            let mut safety = crate::core_engine::result(verdict.clone(), options, ir);
            safety.symmetry_liveness = Some(model.symmetry_liveness().clone());
            return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                verdict,
                &safety,
                false,
                started,
                graph_check.periodic_checks(),
            )));
        }
        Err(Verdict::InternalError { message }) => return internal(&message, options, ir),
        Err(reason) => {
            return refused(
                format!("the behavior graph on the core stopped: {reason}"),
                options,
                ir,
            );
        }
    };
    if defer_admission {
        sink.defer_admission();
    }
    let exact = options.store == dive_store::StoreMode::Exact;
    if exact {
        sink.use_exact_identities();
    }
    if every_behavior.is_some() {
        sink.stop_at_first_source();
    } else if let Some(setup) = source_setup {
        sink.prepare_source_rows(setup);
    }
    // D-053 bounds a later Next error over every initial state's row.
    let all_initial = matches!(
        route.as_ref().map(|route| &route.2),
        None | Some(dive_explore::storage::InitialStates::All)
    );
    run.searched = true;
    // Exact storage keeps full state identities, so equal 64-bit keys of
    // distinct states stay distinct vertices (ADR 0158).
    let mut out = dive_explore::explore_with_storage(
        &plan,
        &store,
        dive_explore::Config {
            opts: core_opts,
            // A ceiling stops capture before the state beyond it: the run
            // reports `stopped` in graph capture, never a holding result
            // (ADR 0158).
            max_states: options.max_states,
            max_depth: options.max_depth,
            workers,
            warn: options.eval.warnings,
            sample: None,
        },
        &poll,
        Some(&mut sink),
        Some(&crate::core_engine::search_work_control(budget)),
        &dive_explore::storage::Storage {
            exact,
            initial_states: match route.map(|(_, _, roots)| roots) {
                Some(dive_explore::storage::InitialStates::Diversified(selection)) => {
                    dive_explore::storage::InitialStates::Diversified(
                        selection.with_seed(options.seed.cast_unsigned()),
                    )
                }
                Some(policy) => policy,
                None => dive_explore::storage::InitialStates::All,
            },
            ..dive_explore::storage::Storage::default()
        },
    );
    let graph_error = sink.take_error();
    let source_error = sink.take_source_error();
    let source_rows = sink.take_source_rows();
    let bad_prefix = sink.take_bad_prefix();
    let (graph, mut values) = sink.finish();
    if let Some(message) = atoms.audit_mismatch() {
        return internal(message, options, ir);
    }
    run.metrics = crate::core_engine::metrics_json(&plan, &out.metrics, compile_time);
    let prefix = match out.verdict {
        dive_explore::Verdict::PrefixStop { level } => {
            // The successful committed-prefix factory checks its own actual
            // queue/shape facts; this cannot create completed EOF evidence.
            out.verdict = dive_explore::Verdict::Success;
            Some(level)
        }
        _ => None,
    };
    let graph_stopped = out.verdict == dive_explore::Verdict::GraphStop;
    if graph_stopped
        && matches!(
            &graph_error,
            Some(Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })
        )
    {
        // The sink's owned control actually observed this run's exhausted or
        // unmeasurable budget. Use the ordinary budget report path for real
        // counters/output/worker metadata, then retain its exact capture cause.
        out.verdict = dive_explore::Verdict::Budget;
    }
    let search = Search {
        ir,
        config,
        options,
        profile_tlc,
        workers,
        explore_started,
    };
    let producer_stats = out.stats;
    let source_trace = source_rows
        .as_ref()
        .filter(|rows| rows.has_error())
        .and(out.trace.clone());
    let bad_prefix_trace = bad_prefix.and(out.trace.clone());
    let mut safety = crate::core_engine::safety_result(&search, &model, &store, &plan, start, out);
    if let Some(reason) = one_worker
        && safety.workers.used == 1
        && safety.workers.reason.is_none()
    {
        safety.workers.reason = Some(reason);
    }
    if let Some(rows) =
        source_rows.filter(dive_liveness::analyze::owned::SourceRowDriver::has_error)
    {
        if !matches!(&graph_error, Some(Verdict::Unsupported { feature }) if feature == crate::core_native_graph::SOURCE_ROW_STOP)
        {
            return internal("native source row lost its actual graph stop", options, ir);
        }
        safety.stats = Some(dive_runtime::Stats {
            generated: producer_stats.generated,
            distinct: producer_stats.distinct,
            depth: producer_stats.depth,
            left_on_queue: producer_stats.left_on_queue,
            initial_generated: producer_stats.initial_generated,
        });
        // Trace reconstruction can stop after the native checker produced
        // its source row. Preserve the budget outcome before handling the
        // internal source-row marker below.
        if matches!(
            safety.verdict,
            Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. }
        ) {
            record_metrics(run, &graph, &values, &atoms);
            return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                safety.verdict.clone(),
                &safety,
                false,
                started,
                graph_check.periodic_checks(),
            )));
        }
        let word = match source_trace {
            Some(Ok(trace)) => {
                match crate::core_engine::counterexample(&model, &store, &trace, budget) {
                    Ok(word) => word,
                    Err(verdict @ (Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })) => {
                        record_metrics(run, &graph, &values, &atoms);
                        return CoreOutcome::TemporalFailure(Box::new(
                            crate::temporal::core_capture_stop(
                                verdict,
                                &safety,
                                false,
                                started,
                                graph_check.periodic_checks(),
                            ),
                        ));
                    }
                    Err(Verdict::InternalError { message }) => {
                        return internal(&message, options, ir);
                    }
                    Err(verdict) => {
                        return internal(
                            &format!("unexpected trace verdict: {verdict}"),
                            options,
                            ir,
                        );
                    }
                }
            }
            Some(Err(error)) => return internal(&error, options, ir),
            None => {
                return internal(
                    "native source row has no reconstructed source word",
                    options,
                    ir,
                );
            }
        };
        safety.verdict = Verdict::Unsupported {
            feature: crate::core_native_graph::SOURCE_ROW_STOP.into(),
        };
        safety.counterexample = Some(word);
        let state = match rows.finish(&safety) {
            Ok(Some(state)) => state,
            Ok(None) => return internal("native source row lost its sealed evidence", options, ir),
            Err(error) => return internal(&error.to_string(), options, ir),
        };
        let failure = crate::temporal::core_source_row_failure(
            ir,
            config,
            options,
            state,
            &safety,
            graph_check.periodic_checks(),
            started,
        );
        record_metrics(run, &graph, &values, &atoms);
        return CoreOutcome::TemporalFailure(Box::new(failure));
    }
    // A prefix still waiting for its level's expansion when the search
    // completes without a safety error stops here, with the final counts.
    if level_prefix.is_none()
        && prefix.is_none()
        && !graph_stopped
        && safety.verdict == Verdict::Success
    {
        level_prefix = pending_prefix.take();
    }
    if let Some((word, proved)) = level_prefix.take() {
        let stats = dive_runtime::Stats {
            generated: producer_stats.generated,
            distinct: producer_stats.distinct,
            depth: producer_stats.depth,
            left_on_queue: producer_stats.left_on_queue,
            initial_generated: producer_stats.initial_generated,
        };
        safety.stats = Some(stats);
        safety.symmetry_liveness = Some(model.symmetry_liveness().clone());
        record_metrics(run, &graph, &values, &atoms);
        if safety.verdict != Verdict::Success {
            return internal(
                "a validated bad prefix lost its successful search",
                options,
                ir,
            );
        }
        if let Some(error) = error_before_prefix(
            &model,
            &safety,
            &control,
            all_initial.then_some((&graph, &mut values)),
            &graph_check,
            configuration.limits.formula,
            started,
        ) {
            return error;
        }
        let checks = graph_check.periodic_checks();
        let state_atoms: Vec<_> = graph_check.native_predicates().collect();
        let note = match initial_note::find(
            &model,
            &initial_note::Reported {
                property: Some(&word.property),
                error: None,
            },
            None,
            &control,
            (&graph, &mut values),
            &state_atoms,
        ) {
            Ok(note) => note,
            Err(message) => return internal(&message, options, ir),
        };
        drop(state_atoms);
        drop(atoms);
        drop(values);
        drop(graph);
        drop(plan);
        drop(store);
        return report_outcome(
            crate::temporal::core_bad_prefix_report(
                ir,
                config,
                options,
                word.property,
                word.states,
                safety,
                stats,
                checks,
                started,
                Some(proved),
            )
            .map(|report| report.with_initial_property_error(note)),
            options,
            ir,
        );
    }
    if bad_prefix.is_some() {
        if !graph_stopped
            || !matches!(&graph_error, Some(Verdict::Unsupported { feature }) if feature == crate::core_native_graph::BAD_PREFIX_STOP)
        {
            return internal(
                "native bad-prefix stop lost its actual graph stop",
                options,
                ir,
            );
        }
        let stats = dive_runtime::Stats {
            generated: producer_stats.generated,
            distinct: producer_stats.distinct,
            depth: producer_stats.depth,
            left_on_queue: producer_stats.left_on_queue,
            initial_generated: producer_stats.initial_generated,
        };
        safety.stats = Some(stats);
        safety.symmetry_liveness = Some(model.symmetry_liveness().clone());
        record_metrics(run, &graph, &values, &atoms);
        let stop = |verdict, safety: &CheckResult| {
            CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                verdict,
                safety,
                false,
                started,
                graph_check.periodic_checks(),
            )))
        };
        if matches!(
            safety.verdict,
            Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. }
        ) {
            return stop(safety.verdict.clone(), &safety);
        }
        if let Some(error) = error_before_prefix(
            &model,
            &safety,
            &control,
            all_initial.then_some((&graph, &mut values)),
            &graph_check,
            configuration.limits.formula,
            started,
        ) {
            return error;
        }
        let trace = match bad_prefix_trace {
            Some(Ok(trace)) => trace,
            Some(Err(error)) => return internal(&error, options, ir),
            None => return internal("native bad-prefix stop has no source word", options, ir),
        };
        let word = match crate::core_engine::counterexample(&model, &store, &trace, budget) {
            Ok(word) => word,
            Err(verdict @ (Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })) => {
                return stop(verdict, &safety);
            }
            Err(Verdict::InternalError { message }) => return internal(&message, options, ir),
            Err(verdict) => {
                return internal(&format!("unexpected trace verdict: {verdict}"), options, ir);
            }
        };
        let prefix_states = word
            .states
            .into_iter()
            .map(|state| state.values.into_iter().map(Some).collect())
            .collect();
        let Some(property) = every_behavior else {
            return internal(
                "native bad-prefix stop lost its temporal claim",
                options,
                ir,
            );
        };
        safety.verdict = Verdict::Success;
        // The word is confirmed before the search for a note, so that a limit
        // reached during that search leaves the result.
        let report = match crate::temporal::core_bad_prefix_report(
            ir,
            config,
            options,
            property.clone(),
            prefix_states,
            safety,
            stats,
            graph_check.periodic_checks(),
            started,
            None,
        ) {
            Ok(report) => report,
            failed => return report_outcome(failed, options, ir),
        };
        let state_atoms: Vec<_> = graph_check.native_predicates().collect();
        let note = match initial_note::find(
            &model,
            &initial_note::Reported {
                property: Some(&property),
                error: None,
            },
            None,
            &control,
            (&graph, &mut values),
            &state_atoms,
        ) {
            Ok(note) => note,
            Err(message) => return internal(&message, options, ir),
        };
        return report_outcome(Ok(report.with_initial_property_error(note)), options, ir);
    }
    if let Some(error) = source_error {
        safety.verdict = error.clone();
        safety.stats = Some(dive_runtime::Stats {
            generated: producer_stats.generated,
            distinct: producer_stats.distinct,
            depth: producer_stats.depth,
            left_on_queue: producer_stats.left_on_queue,
            initial_generated: producer_stats.initial_generated,
        });
        let failure = crate::temporal::core_capture_stop(
            error,
            &safety,
            false,
            started,
            graph_check.periodic_checks(),
        );
        record_metrics(run, &graph, &values, &atoms);
        return CoreOutcome::TemporalFailure(Box::new(failure));
    }
    if matches!(safety.verdict, Verdict::BudgetMeasurement { .. }) {
        safety.stats = Some(dive_runtime::Stats {
            generated: producer_stats.generated,
            distinct: producer_stats.distinct,
            left_on_queue: producer_stats.left_on_queue,
            depth: producer_stats.depth,
            initial_generated: producer_stats.initial_generated,
        });
    }
    if graph_stopped {
        match graph_error {
            Some(verdict @ (Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })) => {
                safety.verdict = verdict;
            }
            Some(Verdict::InternalError { message }) => {
                record_metrics(run, &graph, &values, &atoms);
                return internal(&message, options, ir);
            }
            reason => {
                record_metrics(run, &graph, &values, &atoms);
                let reason = reason.map_or_else(|| "no reason".to_owned(), |v| v.to_string());
                return refused(
                    format!("the behavior graph on the core stopped: {reason}"),
                    options,
                    ir,
                );
            }
        }
    }
    if let Verdict::Stopped(stopped) = &mut safety.verdict
        && stopped.phase == Phase::Search
    {
        stopped.phase = Phase::Capture;
    }
    let state_atoms: Vec<_> = graph_check.native_predicates().collect();
    report_initial_temporal_error(
        &model,
        &mut safety,
        &control,
        all_initial.then_some((&graph, &mut values)),
        &state_atoms,
    );
    if model.evaluator.options().is_tlc() {
        dive_runtime::capture::refuse_unproved_temporal_next_error(&model, &mut safety);
        dive_runtime::capture::refuse_next_error_behind_initial_tableau_error(&model, &mut safety);
    } else {
        note_error_beside_temporal(&model, &mut safety);
    }
    refuse_next_error_behind_later_tableau(
        &model,
        &mut safety,
        &control,
        all_initial.then_some((&graph, &mut values)),
    );
    initial_note::add(
        &model,
        &mut safety,
        &control,
        (&graph, &mut values),
        &state_atoms,
    );
    drop(state_atoms);
    if safety.verdict != Verdict::Success {
        record_metrics(run, &graph, &values, &atoms);
        safety.symmetry_liveness = Some(model.symmetry_liveness().clone());
        if matches!(
            safety.verdict,
            Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. }
        ) {
            return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                safety.verdict.clone(),
                &safety,
                false,
                started,
                graph_check.periodic_checks(),
            )));
        }
        // A safety ending, a stop or a refusal: reported as a safety
        // result, never a temporal verdict, with
        // the bound model's symmetry resolution.
        safety.symmetry_liveness = Some(model.symmetry_liveness().clone());
        return CoreOutcome::Checked(Box::new(safety));
    }
    if model.view.is_some() {
        if prefix.is_some() {
            record_metrics(run, &graph, &values, &atoms);
            return refused(VIEW_FAILURE, options, ir);
        }
        // The invariants and action properties are checked on every
        // generated state and step, also on one that leaves the model, so
        // the quotient is certified for them there too (D-058).
        let safety_atoms = crate::core_engine::view_safety_atoms(&model);
        let mut certified = crate::core_view::certify(
            &model,
            graph_check.native_predicates(),
            &safety_atoms,
            &graph,
            &mut values,
            options,
            &control,
        );
        // A VIEW that drops the common prefix of a function of sequences
        // is certified by shifting instead (#1848).
        let mut shifted = None;
        if let Err(Ok(masked)) = &certified {
            certified = match crate::core_view::certify_shift(
                &model,
                graph_check.native_predicates(),
                &safety_atoms,
                &graph,
                &mut values,
                options,
                &control,
            ) {
                // A violation's word is lifted by shifting, and its loop
                // closes on a shifted state, which the report finds from
                // the lifted word (`crate::temporal::native`).
                Ok(s) => {
                    shifted = Some(s);
                    Ok(())
                }
                // The masked certificate's reason names the construct; the
                // shifted one's, the shape it needs.
                Err(Ok(why)) => Err(Ok(format!("{masked}; {why}"))),
                Err(stop) => Err(stop),
            };
        }
        if let Err(stop) = certified {
            record_metrics(run, &graph, &values, &atoms);
            return match stop {
                Ok(reason) => refused(
                    format!("{VIEW_TEMPORAL}{VIEW_UNCERTIFIED}{reason} (core)"),
                    options,
                    ir,
                ),
                Err(verdict @ (Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })) => {
                    CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                        verdict,
                        &safety,
                        true,
                        started,
                        graph_check.periodic_checks(),
                    )))
                }
                Err(Verdict::InternalError { message }) => internal(&message, options, ir),
                Err(v) => refused(
                    format!("the VIEW certificate on the core: {v}"),
                    options,
                    ir,
                ),
            };
        }
        graph_check.set_view_shift(shifted);
    }
    let captured_safety = safety.clone();
    let checks = graph_check.periodic_checks();
    let label_atoms: Vec<_> = if model.evaluator.options().is_tlc() {
        Vec::new()
    } else {
        graph_check.native_predicates().cloned().collect()
    };
    let analysis = finish(
        &graph,
        &mut values,
        (&mut graph_check, &mut atoms),
        safety,
        prefix,
        options,
        &control,
    );
    record_metrics(run, &graph, &values, &atoms);
    if let Some(message) = atoms.audit_mismatch() {
        return internal(message, options, ir);
    }
    let analysis = analysis.map_err(|verdict| {
        options
            .budget
            .or_set_over_limit(verdict, Phase::Temporal, started.elapsed())
    });
    let analysis = match analysis {
        Ok(a) => a,
        Err(verdict @ (Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })) => {
            return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                verdict,
                &captured_safety,
                prefix.is_none(),
                started,
                checks,
            )));
        }
        Err(Verdict::InternalError { message }) => return internal(&message, options, ir),
        Err(v) => {
            return refused(format!("the behavior graph on the core: {v}"), options, ir);
        }
    };
    // An atom that needs a set over the memory limit stops the run.
    if let Err(failure) = &analysis
        && let Some(stop) = options.budget.set_over_limit(
            &failure.failure.failure().error.to_string(),
            Phase::Temporal,
            started.elapsed(),
        )
    {
        return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
            Verdict::Stopped(Box::new(stop)),
            &captured_safety,
            prefix.is_none(),
            started,
            checks,
        )));
    }
    // Under a VIEW only a completed analysis is reported: its candidate word
    // is lifted to a concrete behavior closing on the VIEW and validated
    // independently (`crate::temporal::native`).
    let bug = analysis.as_ref().is_err_and(|failure| {
        crate::temporal::evaluator_bug(
            failure.failure.state_evaluation(),
            failure.failure.action_evaluation(),
        ) || contradicts(&failure.failure.failure().error, model.view.is_some())
    });
    if model.view.is_some() && !bug && !matches!(analysis, Ok((NativeAnalysis::Final(_), _))) {
        // An analysis the run's budget ended is a stop, never a violation.
        let stop = match options.budget.poll() {
            Ok(None) => None,
            Ok(Some(exhausted)) => Some(Verdict::Stopped(Box::new(
                exhausted.during(dive_runtime::budget::Phase::Temporal),
            ))),
            Err(error) => Some(Verdict::BudgetMeasurement { error }),
        };
        if let Some(verdict) = stop {
            return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                verdict,
                &captured_safety,
                true,
                started,
                checks,
            )));
        }
        // A failure while lifting the word or naming the violated properties
        // comes after the product found an accepting word on the quotient.
        if let Err(failure) = &analysis {
            return refused(
                if failure.failure.failure().stage == dive_liveness::analyze::Stage::Attribution {
                    VIEW_UNLIFTED
                } else {
                    VIEW_ERROR
                },
                options,
                ir,
            );
        }
        return refused(VIEW_FAILURE, options, ir);
    }
    let mut over_bound = None;
    // An error of a part that a property needs, with the path to it. The
    // check validates the path and the error like those of the search.
    if let Err(failure) = &analysis
        && !bug
        && !model.evaluator.options().is_tlc()
    {
        match label_error::find(
            &model,
            &graph,
            &mut values,
            &failure.failure,
            &label_atoms,
            &control,
        ) {
            Ok(label_error::Found::Error(found)) => {
                return CoreOutcome::Checked(Box::new(
                    found.into_result(captured_safety, label_error::explored(failure)),
                ));
            }
            Err(verdict @ (Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })) => {
                return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                    verdict,
                    &captured_safety,
                    prefix.is_none(),
                    started,
                    checks,
                )));
            }
            Err(Verdict::InternalError { message }) => return internal(&message, options, ir),
            Ok(label_error::Found::Limit(feature)) => over_bound = Some(feature),
            Ok(label_error::Found::Nothing) | Err(_) => {}
        }
    }
    let reported = |analysis, check: Option<&_>| {
        crate::temporal::core_native_report(
            ir,
            config,
            options,
            analysis,
            route.is_some(),
            model.symmetry_liveness().clone(),
            started,
            check,
        )
    };
    // No property needs the part that fails, as far as the paths to it go, or
    // the search for such a path passed its bound. A violation that stands
    // whatever that part is can be reported.
    let mut certain = None;
    if let Err(failure) = &analysis
        && !bug
        && model.view.is_none()
        && !model.evaluator.options().is_tlc()
        && certain::possible(failure)
    {
        certain = certain::find(
            &graph_check,
            &graph,
            &mut values,
            (&captured_safety, prefix),
            (options, &control),
        )
        .and_then(|found| match found {
            certain::Found::Word(found, checks) => {
                reported(Ok((*found, checks)), Some(&graph_check)).ok()
            }
            certain::Found::Prefix(word) => crate::temporal::core_bad_prefix_report(
                ir,
                config,
                options,
                word.property,
                word.states,
                captured_safety.clone(),
                label_error::explored(failure).or(captured_safety.stats)?,
                checks,
                started,
                None,
            )
            .ok(),
        })
        .map(|report| {
            let note = certain::note(ir, failure, &report);
            report.with_missing_part(note)
        });
        if certain.is_none()
            && let Ok(Some(exhausted)) = options.budget.poll()
        {
            return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                Verdict::Stopped(Box::new(exhausted.during(Phase::Temporal))),
                &captured_safety,
                prefix.is_none(),
                started,
                checks,
            )));
        }
    }
    let failed = analysis.as_ref().err().filter(|_| certain.is_none());
    if failed.is_some()
        && let Some(feature) = over_bound
    {
        return refused(feature, options, ir);
    }
    // ENABLED with a subscript that reads a free primed variable it cannot
    // decide (#1895), or over primed variables of two module levels (D-081),
    // is that refusal.
    if let Some(failure) = failed
        && let Some(state) = failure.failure.state_evaluation()
        && (state.cause().is_free_primes() || state.cause().is_renamed_enabled())
    {
        return refused(format!("{} (core)", state.cause().message()), options, ir);
    }
    // An error that only the evaluation of an `ENABLED` has is a refusal that
    // names what it read.
    if let Some(failure) = failed
        && !model.evaluator.options().is_tlc()
        && let Some(error) = label_error::own(&failure.failure)
    {
        let place = error.origin().map_or_else(
            || "an unknown position".to_owned(),
            |origin| model.evaluator.location(origin),
        );
        return refused(
            format!("{} (core)", error.refused_at(&place).message()),
            options,
            ir,
        );
    }
    if let Some(failure) = failed
        && !bug
        && !report_analysis_error(
            &failure.failure.failure().error,
            failure.failure.state_evaluation(),
        )
    {
        return refused(unreported(&failure.failure.failure().error), options, ir);
    }
    // A word beside other properties: the graph may show an error of one of
    // those after the word is confirmed.
    let beside = certain.is_some() || (analysis.is_ok() && model.property_claims().len() > 1);
    if !beside {
        // Analysis owns only the selected converted word and sealed facts now.
        // Release the native capture/store before fresh independent rebinding.
        drop(atoms);
        drop(values);
        drop(graph);
        drop(plan);
        drop(store);
        return report_outcome(reported(analysis, Some(&graph_check)), options, ir);
    }
    let report = certain.map_or_else(|| reported(analysis, Some(&graph_check)), Ok);
    if let Ok(report) = &report {
        if model.evaluator.options().is_tlc()
            && let Some(feature) = report.unevaluated().iter().find_map(|open| {
                let refusal = open.refusal.as_ref()?;
                Some(if model.view.is_some() {
                    VIEW_UNLIFTED
                } else {
                    refusal
                })
            })
        {
            return refused(feature, options, ir);
        }
        // TLC reports the error of another property, and so does dive when
        // the validator confirms it. Otherwise the violation stands.
        let on_word = word_error::find(&model, report, &label_atoms, &control);
        let mut confirm = |error: label_error::LabelError| {
            let result = error.into_result(captured_safety.clone(), report.explored());
            run.confirmed = crate::check::confirmed_place(&result, ir, config, options);
            run.confirmed
                .is_some()
                .then(|| CoreOutcome::Checked(Box::new(result)))
        };
        match on_word {
            Ok(Some(error)) => {
                if let Some(outcome) = confirm(error) {
                    return outcome;
                }
            }
            Ok(None) => {}
            Err(message) => return internal(&message, options, ir),
        }
        if let Some(note) = word_error::graph_note(report) {
            match label_error::beside(&model, &graph, &mut values, &label_atoms, &control) {
                Ok(Some(error)) => {
                    if let Some(outcome) = confirm(error.with_note(note)) {
                        return outcome;
                    }
                }
                Err(Verdict::InternalError { message }) => return internal(&message, options, ir),
                // At a limit the violation stands too.
                Ok(None) | Err(_) => {}
            }
        }
    }
    report_outcome(report, options, ir)
}

/// The note on a later Next error the default profile reports (D-053); the
/// check confirms its word independently before reporting it.
pub(crate) const LATER_NEXT_ERROR_NOTE: &str = "The specification may have other evaluation errors: TLC reports the first in its own order, which may be a temporal property's error with another class, exit code, behavior and counts (D-053). This Next error and its behavior are independently validated";

/// The note on a later Next error `--compat=tlc` reports because no other error
/// can come first; the check confirms its word independently too.
pub(crate) const LATER_NEXT_ERROR_SOLE_NOTE: &str = "The erroring state is the only state outside Init, and every temporal formula evaluates on it and on every initial state, so TLC reports this Next error too";

/// [`LATER_NEXT_ERROR_NOTE`] for an error of a constraint or step property on
/// a step from a state after Init. The check confirms every such error
/// ([`crate::check`]'s candidate errors), so the note asks for no other.
const LATER_STEP_ERROR_NOTE: &str = "The specification may have other evaluation errors: TLC reports the first in its own order, which may be a temporal property's error with another class, exit code, behavior and counts (D-053). This error and its behavior are independently validated";

/// Whether `note` marks a later Next error whose word the check must confirm.
pub(crate) fn later_next_error_note(note: &str) -> bool {
    note == LATER_NEXT_ERROR_NOTE || note == LATER_NEXT_ERROR_SOLE_NOTE
}

/// The named refusal of a later incomplete successor whose word the check
/// cannot confirm.
pub(crate) const LATER_INCOMPLETE_SUCCESSOR_REFUSAL: &str = "an incomplete successor of a state after Init under a temporal property whose behavior and partial successor the independent validator does not confirm";

/// The named refusal of a later Next error behind unproved tableau predicates.
pub(crate) const LATER_NEXT_ERROR_REFUSAL: &str = "a later Next error where the state predicates of the temporal properties are not proved total on the erroring state";

/// [`place_initial_temporal_error`]. Where TLC's order is not known, the
/// default profile keeps the check's own ending, which the report confirms, or
/// finds the error while it labels the graph (D-053); `--compat=tlc` refuses.
fn report_initial_temporal_error(
    model: &dive_model::Model,
    result: &mut CheckResult,
    control: &Arc<EvaluationControl>,
    capture: Option<(&NativeGraph, &mut NativeValues<'_>)>,
    atoms: &[&dive_liveness::plan::PredicateAtom],
) {
    let refused = matches!(result.verdict, Verdict::Unsupported { .. });
    let ending = (!refused && !model.evaluator.options().is_tlc()).then(|| result.clone());
    place_initial_temporal_error(model, result, control, capture, atoms);
    if let Some(ending) = ending
        && matches!(result.verdict, Verdict::Unsupported { .. })
    {
        *result = ending;
    }
}

/// TLC's error in a temporal property's state predicate on an initial state
/// comes before the check's own ending (#1716). The state is kept as
/// diagnostic context, never a behavior; the report confirms it on a freshly
/// bound model before it claims the error.
///
/// When the capture holds every initial state and the check ends after
/// Init, its roots are the states TLC queues: the walk runs only if exactly
/// one `<>S` part errs on exactly one of them. Several errors, an error in
/// another shape, or one the walk cannot place end in a named refusal, never
/// the check's own ending.
fn place_initial_temporal_error(
    model: &dive_model::Model,
    result: &mut CheckResult,
    control: &Arc<EvaluationControl>,
    capture: Option<(&NativeGraph, &mut NativeValues<'_>)>,
    atoms: &[&dive_liveness::plan::PredicateAtom],
) {
    if model.temporals.is_empty() && model.implied_temporals.is_empty() {
        return;
    }
    if dive_runtime::capture::ends_initially_violated(result) {
        report_error_beside_initial_violation(model, result, control);
        return;
    }
    let mut one_root_error = false;
    if dive_runtime::capture::ends_after_init(result)
        && let Some((graph, values)) = capture
    {
        let refuse_shape = result.verdict != Verdict::Success;
        match classify_roots(model, control, graph, values, atoms, refuse_shape) {
            Ok(Roots::Clear) => return,
            Ok(Roots::One) => one_root_error = true,
            Ok(Roots::Refuse(feature)) => {
                dive_runtime::capture::refuse_initial_temporal(result, feature);
                return;
            }
            Err(verdict) => {
                result.verdict = verdict;
                result.counterexample = None;
                return;
            }
        }
    }
    let found = match control.enter(&model.evaluator) {
        Ok(_scope) => dive_runtime::capture::report_initial_temporal_error(
            model,
            result,
            one_root_error,
            &mut || model.evaluator.poll_host_control(),
        ),
        Err(error) => {
            result.verdict = Verdict::InternalError {
                message: format!("could not control the initial temporal states: {error}"),
            };
            return;
        }
    };
    match found {
        Ok(Some(state)) => match initial_state(&state) {
            Ok(state) => {
                result.diagnostic_witness = Some(dive_runtime::DiagnosticWitness {
                    states: vec![state],
                });
            }
            Err(verdict) => result.verdict = verdict,
        },
        Ok(None) => {}
        Err(error) => {
            result.verdict = roots_failure(control, &error);
            result.counterexample = None;
        }
    }
}

/// TLC's ending of a check that stops on an initial state that violates an
/// invariant, or the initial part of a property, when a property `<>S` has no
/// value on that state or an earlier one. TLC reports the property's error and
/// prints the violating state, so the result has the error as its verdict and
/// the state as its counterexample. The report confirms both on freshly bound
/// models.
///
/// The violation stands when TLC evaluates no predicate that fails. A case
/// whose order is not known, and errors on several initial states, are refused
/// by name.
fn report_error_beside_initial_violation(
    model: &dive_model::Model,
    result: &mut CheckResult,
    control: &Arc<EvaluationControl>,
) {
    use dive_liveness::initial::{self, InitialEvent};
    use dive_model::InitialTemporalOrder;
    use dive_runtime::capture;
    let limits = crate::temporal::core_file_configuration().limits.formula;
    let event = match control.enter(&model.evaluator) {
        Ok(_scope) => {
            let mut poll = || model.evaluator.poll_host_control();
            match model.first_initial_temporal_error(&mut poll) {
                Ok(InitialTemporalOrder::BehindViolation) => {
                    initial::first_event(model, limits, &mut poll)
                }
                Ok(_) => return,
                Err(error) => Err(error),
            }
        }
        Err(error) => {
            result.verdict = Verdict::InternalError {
                message: format!("could not control the initial temporal states: {error}"),
            };
            result.counterexample = None;
            return;
        }
    };
    let found = match event {
        Ok(InitialEvent::Clear) => return,
        Ok(InitialEvent::Error(found)) if found.repeated => {
            capture::refuse_initial_temporal(result, capture::INITIAL_TEMPORAL_SEVERAL);
            return;
        }
        Ok(InitialEvent::Error(found)) => found,
        Ok(_) => {
            capture::refuse_initial_temporal(result, capture::INITIAL_TEMPORAL_BEHIND_VIOLATION);
            return;
        }
        Err(error) => {
            result.verdict = roots_failure(control, &error);
            result.counterexample = None;
            return;
        }
    };
    let Some(violation) = found.violation else {
        capture::refuse_initial_temporal(result, capture::INITIAL_TEMPORAL_BEHIND_VIOLATION);
        return;
    };
    let states =
        initial_state(&found.state).and_then(|error| Ok((error, initial_state(&violation.state)?)));
    let (error, violating) = match states {
        Ok(states) => states,
        Err(verdict) => {
            result.verdict = verdict;
            result.counterexample = None;
            return;
        }
    };
    let count = |states: usize| u64::try_from(states).unwrap_or(u64::MAX);
    result.verdict = dive_runtime::class::initial_temporal_error(
        &found.error,
        &crate::core_ending::state_text(model, &found.state),
    );
    result.stats = Some(dive_runtime::Stats {
        generated: count(found.generated),
        distinct: count(found.distinct),
        left_on_queue: count(found.distinct),
        depth: 1,
        initial_generated: count(found.generated),
    });
    result.tlc_prints_stats = true;
    result.collision = None;
    result.occurrence = violation.occurrence;
    result.counterexample = Some(dive_runtime::Counterexample {
        states: vec![violating],
        ending_draws: Vec::new(),
        violates: Some(dive_runtime::ViolatedInitially {
            name: violation.name,
            invariant: violation.invariant,
        }),
    });
    result.diagnostic_witness = Some(dive_runtime::DiagnosticWitness {
        states: vec![error],
    });
}

/// The initial state `state` as a report shows it.
fn initial_state(state: &[Option<dive_value::Value>]) -> Result<dive_runtime::TraceState, Verdict> {
    let values = state.iter().cloned().collect::<Option<Vec<_>>>();
    Ok(dive_runtime::TraceState {
        label: "<Initial predicate>".into(),
        action: None,
        values: values.ok_or_else(|| Verdict::InternalError {
            message: "an initial temporal error on an incomplete state".into(),
        })?,
        text: None,
        partial: None,
        draws: Vec::new(),
    })
}

/// A failure to evaluate a temporal part on an initial state. A recursion that
/// does not end within the evaluator's limit is refused by that name.
fn roots_failure(control: &EvaluationControl, error: &dive_eval::EvalError) -> Verdict {
    control.verdict(error).unwrap_or_else(|| {
        if error.class() == dive_eval::ErrorClass::ResourceLimit {
            return Verdict::Unsupported {
                feature: format!("a temporal property on an initial state: {error} (core)"),
            };
        }
        Verdict::InternalError {
            message: format!("the initial temporal states failed: {error}"),
        }
    })
}

/// The ending of a check with several temporal properties, one of which has a
/// prefix that refutes it, when another has no value on an initial state. TLC
/// evaluates them all there before it expands a state, so it reports the error.
/// `None` leaves the check to the prefix: there is no such error, or Core does
/// not know that TLC reports it (D-076).
fn error_before_prefix(
    model: &dive_model::Model,
    safety: &CheckResult,
    control: &Arc<EvaluationControl>,
    capture: Option<(&NativeGraph, &mut NativeValues<'_>)>,
    graph_check: &GraphCheck<'_>,
    limits: dive_liveness::formula::Limits,
    started: Instant,
) -> Option<CoreOutcome> {
    let names = model.implied_temporal_action_names();
    if names.iter().all(|name| Some(name) == names.first()) {
        return None;
    }
    {
        let _scope = control.enter(&model.evaluator).ok()?;
        let mut poll = || model.evaluator.poll_host_control();
        let event = dive_liveness::initial::first_event(model, limits, &mut poll);
        if !matches!(event, Ok(dive_liveness::initial::InitialEvent::Error(_))) {
            return None;
        }
    }
    let mut result = safety.clone();
    result.verdict = Verdict::Success;
    let atoms: Vec<_> = graph_check.native_predicates().collect();
    report_initial_temporal_error(model, &mut result, control, capture, &atoms);
    match &result.verdict {
        Verdict::Success | Verdict::Unsupported { .. } => None,
        Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. } => Some(
            CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_capture_stop(
                result.verdict.clone(),
                &result,
                false,
                started,
                graph_check.periodic_checks(),
            ))),
        ),
        _ => Some(CoreOutcome::Checked(Box::new(result))),
    }
}

/// What the capture's initial states show ([`report_initial_temporal_error`]).
enum Roots {
    /// No temporal part errs on any of them.
    Clear,
    /// Exactly one `<>S` part errs, on exactly one of them.
    One,
    /// Refused by this name.
    Refuse(&'static str),
}

/// Evaluates the temporal properties' state-level parts on every initial
/// state of the capture. Where the walk does not classify a property, every
/// state-predicate atom of the checked formulas is evaluated instead. An error
/// in such a part, or a non-Boolean `S`, is refused when the search ended
/// with another verdict (`refuse_shape`).
fn classify_roots(
    model: &dive_model::Model,
    control: &Arc<EvaluationControl>,
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    atoms: &[&dive_liveness::plan::PredicateAtom],
    refuse_shape: bool,
) -> Result<Roots, Verdict> {
    use dive_runtime::capture::{INITIAL_TEMPORAL_SEVERAL, INITIAL_TEMPORAL_SHAPE};
    let _scope = control
        .enter(&model.evaluator)
        .map_err(|error| Verdict::InternalError {
            message: format!("could not control the initial temporal states: {error}"),
        })?;
    let failed = |error: &dive_eval::EvalError| roots_failure(control, error);
    let input = graph.input();
    let mut errors = 0_usize;
    // A failure the walk does not order. After a successful search the
    // liveness check evaluates the same predicates on every state and meets
    // it itself, so it is refused here only beside an error this walk reports.
    let mut shape = false;
    for &vertex in input.roots {
        let Some(&row) = input.representatives.get(vertex) else {
            return Err(Verdict::InternalError {
                message: "an initial state without a retained row".into(),
            });
        };
        let state = values
            .read_retained_prefix(graph, row as usize, control)
            .map_err(crate::core_native_graph::source_error)?;
        let parts = model
            .evaluator
            .poll_host_control()
            .and_then(|()| model.initial_temporal_parts(&state))
            .map_err(|error| failed(&error))?;
        if parts.eventually_not_boolean {
            return Ok(Roots::Refuse(INITIAL_TEMPORAL_SHAPE));
        }
        shape |= parts.other_failure;
        if shape && refuse_shape {
            return Ok(Roots::Refuse(INITIAL_TEMPORAL_SHAPE));
        }
        if parts.unclassified && !shape {
            let st = dive_eval::St::state(state.clone());
            for atom in atoms {
                if atom.kind != dive_liveness::formula::AtomKind::State
                    || !matches!(atom.test, dive_liveness::plan::AtomTest::Predicate)
                {
                    continue;
                }
                match atom.evaluate(model, &st) {
                    Ok(_) => {}
                    Err(error) if error.class() == dive_eval::ErrorClass::Eval => {
                        if refuse_shape {
                            return Ok(Roots::Refuse(INITIAL_TEMPORAL_SHAPE));
                        }
                        shape = true;
                        break;
                    }
                    // The check's own evaluation reaches the same refusal.
                    Err(error) if error.class() == dive_eval::ErrorClass::Unsupported => {}
                    Err(error) => return Err(failed(&error)),
                }
            }
        }
        errors += parts.eventually_errors;
        if errors > 1 {
            return Ok(Roots::Refuse(INITIAL_TEMPORAL_SEVERAL));
        }
    }
    Ok(match errors {
        0 => Roots::Clear,
        _ if shape => Roots::Refuse(INITIAL_TEMPORAL_SHAPE),
        _ => Roots::One,
    })
}

/// The default profile's report of an error that TLC's temporal work may
/// precede (D-053): it is kept, with a note where it is on an initial state's
/// step, and the check then confirms its word.
fn note_error_beside_temporal(model: &dive_model::Model, result: &mut CheckResult) {
    use dive_runtime::ErrorSite;
    let next = matches!(
        &result.verdict,
        Verdict::EvaluationError {
            site: ErrorSite::Next,
            ..
        }
    );
    let behind =
        dive_runtime::capture::next_error_behind_initial_tableau_error(model, result).is_some();
    let mut unproved = behind;
    if let Verdict::EvaluationError {
        site,
        cause,
        verified,
        ..
    } = &result.verdict
    {
        let step = next
            || *site == ErrorSite::ActionConstraint
            || (*site == ErrorSite::ImpliedAction && !verified);
        unproved |= step && !model.implied_temporals.is_empty() && !cause.is_eval_exception();
    }
    if !unproved {
        return;
    }
    // TLC may give this error another class, or report another one.
    if let Verdict::EvaluationError { verified, .. } = &mut result.verdict {
        *verified = false;
    }
    if behind {
        let note = if next || matches!(result.verdict, Verdict::NotCompletelySpecified { .. }) {
            LATER_NEXT_ERROR_NOTE
        } else {
            LATER_STEP_ERROR_NOTE
        };
        result.notes.push(note.into());
    }
}

/// A Next error, an incomplete successor, or an error of a constraint or step
/// property on a successor, of a later state under temporal properties.
///
/// The default profile reports it, marked with [`LATER_NEXT_ERROR_NOTE`], once
/// the check validates its word (D-053): which of several real errors is
/// reported first is TLC's search-order bookkeeping. Under `--compat=tlc` it
/// is reported only when no other error can come first
/// ([`sole_row_next_error`]) and refused by name otherwise.
fn refuse_next_error_behind_later_tableau(
    model: &dive_model::Model,
    result: &mut CheckResult,
    control: &Arc<EvaluationControl>,
    capture: Option<(&NativeGraph, &mut NativeValues<'_>)>,
) {
    use dive_runtime::ErrorSite;
    // The error, and whether the word ends with a successor after the state
    // whose expansion failed.
    let (cause, step) = match &result.verdict {
        Verdict::EvaluationError {
            site: ErrorSite::Next,
            cause,
            ..
        } => (Some(cause.message().to_owned()), false),
        Verdict::EvaluationError {
            site: ErrorSite::Constraint | ErrorSite::ActionConstraint | ErrorSite::ImpliedAction,
            cause,
            verified,
            ..
        } if *verified || !model.evaluator.options().is_tlc() => {
            (Some(cause.message().to_owned()), true)
        }
        Verdict::NotCompletelySpecified { initial: false, .. } => (None, true),
        _ => return,
    };
    if model.temporals.is_empty() && model.implied_temporals.is_empty() {
        return;
    }
    let ((false, Some([_, .., terminal])) | (true, Some([_, .., terminal, _]))) = (
        step,
        result
            .counterexample
            .as_ref()
            .map(|word| word.states.as_slice()),
    ) else {
        return;
    };
    let step_error = step && cause.is_some();
    if !model.evaluator.options().is_tlc() {
        let note = if step_error {
            LATER_STEP_ERROR_NOTE
        } else {
            LATER_NEXT_ERROR_NOTE
        };
        result.notes.push(note.into());
        return;
    }
    let complete = terminal.partial.is_none() && terminal.values.len() == result.var_names.len();
    let sole = match capture {
        Some((graph, values)) if complete => {
            sole_row_next_error(model, control, terminal, graph, values)
        }
        _ => Ok(false),
    };
    let verdict = match sole {
        Ok(true) => {
            if !step_error {
                result.notes.push(LATER_NEXT_ERROR_SOLE_NOTE.into());
            }
            return;
        }
        Ok(false) => Verdict::Unsupported {
            feature: LATER_NEXT_ERROR_REFUSAL.into(),
        },
        Err(verdict) => verdict,
    };
    let Some(cause) = cause else {
        // #1700's named refusal of a later incomplete successor.
        if matches!(verdict, Verdict::Unsupported { .. }) {
            dive_runtime::capture::refuse_later_incomplete_successor_under_temporal(model, result);
        } else {
            result.verdict = verdict;
            result.tlc_prints_stats = false;
            result.counterexample = None;
        }
        return;
    };
    result
        .notes
        .push(format!("Evaluation error in the next-state check: {cause}"));
    result.verdict = verdict;
    result.tlc_prints_stats = false;
    result.counterexample = None;
}

/// Whether TLC reaches no other error before this Next error.
///
/// The erroring state must be the capture's only state outside Init: TLC
/// then generates no other non-initial state, so its only checks before this
/// Next are those of the initial states, their rows and the erroring state.
/// Every temporal formula, fairness included and with no part skipped, must
/// evaluate on each of those states
/// ([`dive_model::Model::temporal_parts_total_everywhere`]).
fn sole_row_next_error(
    model: &dive_model::Model,
    control: &Arc<EvaluationControl>,
    terminal: &dive_runtime::TraceState,
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
) -> Result<bool, Verdict> {
    let input = graph.input();
    if graph.state_count() != input.roots.len() + 1 || input.roots.contains(&input.closed_rows) {
        return Ok(false);
    }
    let _scope = control
        .enter(&model.evaluator)
        .map_err(|error| Verdict::InternalError {
            message: format!("could not control later temporal state admission: {error}"),
        })?;
    let failed = |error: &dive_eval::EvalError| {
        control
            .verdict(error)
            .unwrap_or_else(|| Verdict::InternalError {
                message: format!("later temporal state admission failed: {error}"),
            })
    };
    for vertex in 0..graph.state_count() {
        let Some(&row) = input.representatives.get(vertex) else {
            return Ok(false);
        };
        let state = values
            .read_retained(graph, row as usize, control)
            .map_err(crate::core_native_graph::source_error)?;
        if !input.roots.contains(&vertex) {
            // The one state outside Init is the open row Next failed on.
            let same = state.len() == terminal.values.len()
                && state
                    .iter()
                    .zip(&terminal.values)
                    .all(|(value, recorded)| value.as_ref() == Some(recorded));
            if vertex != input.closed_rows || !same {
                return Ok(false);
            }
        }
        let total = model
            .evaluator
            .poll_host_control()
            .and_then(|()| model.temporal_parts_total_everywhere(&state))
            .map_err(|error| failed(&error))?;
        if !total {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Stops retain their budget authority. A failed state label explains a
/// refusal without establishing the first error demanded by TLC.
fn report_analysis_error(
    error: &dive_liveness::analyze::AnalysisError,
    state: Option<&dive_liveness::analyze::StateEvaluation>,
) -> bool {
    use dive_liveness::analyze::AnalysisError;
    match error {
        AnalysisError::Stopped(_)
        | AnalysisError::BudgetMeasurement(_)
        | AnalysisError::BudgetStartup(_) => true,
        AnalysisError::Atom { .. } => state_label_error(state),
        _ => false,
    }
}

/// Whether a constant part of a temporal property fails to evaluate, which
/// ends the check before the initial states, as in TLC.
fn constant_error(error: &dive_liveness::analyze::AnalysisError) -> bool {
    use dive_liveness::{analyze::AnalysisError, plan::PlanningError};
    matches!(
        error,
        AnalysisError::Planning(PlanningError::Evaluation { error, .. })
            if error.is_of_specification()
    )
}

fn state_label_error(state: Option<&dive_liveness::analyze::StateEvaluation>) -> bool {
    use dive_liveness::analyze::StateEvaluationSite;
    state.is_some_and(|state| {
        matches!(
            state.site(),
            StateEvaluationSite::FinalLabels | StateEvaluationSite::PeriodicLabels
        ) && state.cause().class() == dive_eval::ErrorClass::Eval
    })
}

/// A validated D-055 bad prefix: its word and what validated it.
type BadPrefix = (
    dive_liveness::analyze::BadPrefixWord,
    crate::temporal::Proved,
);

/// Whether the states at the depth of `prefix`'s last state have all been
/// expanded at a completed level with `stats`, with more left to expand: a
/// deeper level exists. Their deadlocks, `Next` errors and the invariants of
/// their successors have then been checked. When nothing is left, the search
/// completes and the prefix is reported after it.
fn prefix_level_expanded(prefix: &[dive_trace::State], stats: dive_runtime::Stats) -> bool {
    let depth = u64::try_from(prefix.len()).unwrap_or(u64::MAX);
    stats.depth > depth && stats.left_on_queue != 0
}

/// Whether D-055's bad-prefix search checks a completed level with `distinct`
/// states, after a check at `last`: every level up to 4096 states, then each
/// time the count has doubled, so the searches cost at most about twice the
/// final graph.
fn bad_prefix_due(distinct: u64, last: u64) -> bool {
    distinct > last && (distinct <= 1 << 12 || distinct >= last.saturating_mul(2))
}

/// Whether a failed analysis contradicts itself. Under a `VIEW` that merges
/// unlike states the graph can be inconsistent without a bug.
fn contradicts(error: &dive_liveness::analyze::AnalysisError, view: bool) -> bool {
    !view && crate::temporal::analysis_bug(error)
}

fn report_outcome(
    result: Result<crate::temporal::Report, crate::temporal::Failure>,
    options: &CheckOptions,
    ir: &Ir,
) -> CoreOutcome {
    let result = result.map_err(|mut failure| {
        failure.stop_over_limit(&options.budget, std::time::Duration::ZERO);
        failure
    });
    match result {
        Ok(report) => match report.outcome() {
            crate::temporal::Outcome::Safety(result) => CoreOutcome::Checked(result.clone()),
            _ => CoreOutcome::Temporal(Box::new(report)),
        },
        Err(failure)
            if matches!(failure.error(), crate::temporal::Error::Analysis(error)
                if report_analysis_error(error, failure.state_evaluation())
                    || (options.profile != dive_eval::Profile::Tlc && constant_error(error)))
                || failure.is_bug() =>
        {
            CoreOutcome::TemporalFailure(Box::new(failure))
        }
        Err(failure) => refused(unconfirmed(failure.error()), options, ir),
    }
}

type Analysis = Result<
    (NativeAnalysis, dive_liveness::analyze::periodic::Checks),
    dive_liveness::analyze::periodic::PeriodicFailure,
>;

/// Completes the graph and runs the final check, or finishes the prefix
/// the level checks stopped at.
fn finish(
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    driver: (
        &mut GraphCheck<'_>,
        &mut crate::core_native_atoms::NativeAtoms,
    ),
    safety: CheckResult,
    prefix: Option<u64>,
    options: &CheckOptions,
    control: &EvaluationControl,
) -> Result<Analysis, Verdict> {
    let (graph_check, atoms) = driver;
    if prefix.is_some()
        && let Some(failure) = graph_check.take_native_prefix_failure(&safety)
    {
        return Ok(Err(*failure));
    }
    let mut read = crate::core_native_atoms::Reader::new(graph, values, atoms);
    read.live_prefix(false);
    if let Some(level) = prefix {
        let mut read =
            |row, control: &EvaluationControl| read.values.read_retained(graph, row, control);
        let prefix = CsrPrefix::from_target_producer(
            graph.input(),
            level,
            safety,
            options.clone(),
            graph.limits(),
            control,
        )?;
        Ok(graph_check
            .finish_native_prefix(prefix, &mut read)
            .map_err(|f| *f))
    } else {
        let complete = CsrComplete::from_target_producer(
            graph.input(),
            safety,
            options.clone(),
            graph.limits(),
            control,
        )?;
        read.live_emission_capture(complete.graph());
        Ok(graph_check
            .finish_native_with_reader(complete, &mut read)
            .map_err(|f| *f))
    }
}

fn record_metrics(
    run: &mut CoreRun,
    graph: &NativeGraph,
    values: &NativeValues<'_>,
    atoms: &crate::core_native_atoms::NativeAtoms,
) {
    if let Some(metrics) = run.metrics.as_object_mut() {
        let memory = graph.memory();
        let conversion = values.metrics();
        metrics.insert(
            "liveness".into(),
            serde_json::json!({
                "storage": "native-csr", "graph_states": graph.state_count(),
                "retained_rows": graph.input().retained_rows,
                "convert_ms": conversion["convert_ms"],
                "converted_nodes": conversion["converted_values"],
                "memo_entries": conversion["cache_entries"],
                "values": conversion, "atoms": atoms.metrics(),
                "analysis_ms": atoms.analysis_ms(),
                "memory": {
                    "fixed_bytes": memory.fixed_bytes,
                    "buffer_bytes": memory.buffer_bytes,
                    "growth_overlap_upper_bound_bytes": memory.growth_overlap_upper_bound_bytes,
                    "capture_key_entries": memory.key_entries,
                    "capture_key_capacity": memory.key_capacity,
                    "key_index_retained_after_capture": false,
                    "accounting_complete": false,
                    "scope": "native collector buffers and action-label capacities; reserve overlap is an upper bound, not observed RSS; capture key index released before final analysis; opaque hash/allocator/Arc storage, Store, explorer frontiers/waves and transient conversion/analysis storage require separate accounting; no capacity or peak-memory claim",
                },
            }),
        );
    }
}

fn internal(message: &str, options: &CheckOptions, ir: &Ir) -> CoreOutcome {
    CoreOutcome::Checked(Box::new(crate::core_engine::result(
        Verdict::InternalError {
            message: format!("core temporal graph: {message}"),
        },
        options,
        ir,
    )))
}

#[cfg(test)]
#[path = "core_temporal_resource_tests.rs"]
pub(crate) mod resource_tests;

#[cfg(test)]
#[path = "core_temporal_name_tests.rs"]
mod name_tests;
