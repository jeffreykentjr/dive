//! Count policy and real owner-budget stops through the native file route.
#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "finite resource controls"
)]
use super::*;
use dive_liveness::analyze::{AnalysisError, Stage};
use dive_runtime::budget::{Budget, Watchdog};
use std::time::Duration;

const SOURCE: &str = "---- MODULE Capacity ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nP == []<>(x = 99)\n====\n";

fn inputs(tlc: bool) -> (Arc<Ir>, dive_config::ModelConfig, CheckOptions) {
    let analysis =
        dive_sema::analyze_source("Capacity.tla", SOURCE, &dive_sema::Options::default());
    assert!(analysis.accepted());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let config = dive_config::parse("INIT Init\nNEXT Next\nPROPERTY P\n")
        .into_config()
        .expect("config");
    let options = if tlc {
        CheckOptions::tlc(0, 0)
    } else {
        CheckOptions::dive(0)
    };
    (ir, config, options)
}

fn expired() -> Watchdog {
    let watchdog = Budget::new(Some(Duration::ZERO), None)
        .start()
        .expect("start")
        .expect("finite");
    let start = Instant::now();
    while watchdog.budget().poll().expect("poll").is_none()
        && start.elapsed() < Duration::from_secs(10)
    {
        std::thread::sleep(Duration::from_millis(1));
    }
    assert!(watchdog.budget().poll().expect("poll").is_some());
    watchdog
}

#[test]
fn core_file_capacity_is_budgeted_while_library_and_reference_limits_stay_exact() {
    let core = crate::temporal::core_file_configuration();
    let legacy = crate::temporal::file_configuration();
    let defaults = dive_liveness::analyze::Limits::default();
    assert_eq!(core.limits.capture.states, usize::MAX);
    assert_eq!(core.limits.capture.edges, usize::MAX);
    assert_eq!(core.limits.capture.generated, u64::MAX);
    assert_eq!(core.limits.capture.successors_per_unit, u64::MAX);
    assert_eq!(core.limits.product.vertices, usize::MAX);
    assert_eq!(core.limits.product.edges, usize::MAX);
    assert_eq!(core.limits.product.steps, usize::MAX);
    assert_eq!(core.limits.atom_cells, usize::MAX);
    assert_eq!(
        core.acceptance,
        dive_liveness::product::AcceptancePolicy::Buffers {
            bytes: usize::MAX,
            work: usize::MAX
        }
    );
    assert_eq!(core.limits.formula, defaults.formula);
    assert_eq!(core.limits.properties, defaults.properties);
    assert_eq!(
        legacy.limits.capture,
        dive_runtime::capture::Limits::default()
    );
    assert_eq!(legacy.limits.product.edges, defaults.product.edges);
    assert_eq!(legacy.limits.product.steps, defaults.product.steps);
    assert_eq!(legacy.limits.atom_cells, defaults.atom_cells);
    assert_eq!(
        legacy.acceptance,
        dive_liveness::product::AcceptancePolicy::compact_default()
    );
}

#[test]
fn injected_count_ceilings_refuse_but_the_budgeted_route_returns_a_validated_word() {
    use dive_liveness::product::AcceptancePolicy;
    for tlc in [false, true] {
        for workers in [1, 2, 8] {
            let (ir, config, mut options) = inputs(tlc);
            options.workers = workers;
            let base = crate::temporal::core_file_configuration();
            for owner in 0..10 {
                let mut limits = base;
                match owner {
                    0 => limits.limits.capture.states = 1,
                    1 => limits.limits.capture.edges = 1,
                    2 => limits.limits.capture.generated = 1,
                    3 => limits.limits.capture.successors_per_unit = 0,
                    4 => limits.limits.product.vertices = 0,
                    5 => limits.limits.product.edges = 0,
                    6 => limits.limits.product.steps = 0,
                    7 => {
                        limits.acceptance = AcceptancePolicy::Buffers {
                            bytes: 0,
                            work: usize::MAX,
                        }
                    }
                    8 => {
                        limits.acceptance = AcceptancePolicy::Buffers {
                            bytes: usize::MAX,
                            work: 0,
                        };
                    }
                    _ => limits.limits.atom_cells = 0,
                }
                let prepared = crate::core_engine::prepare(
                    &ir,
                    &config,
                    &options,
                    tlc,
                    dive_core::Opts::default(),
                    true,
                )
                .expect("prepared");
                let result = check_configured(
                    &ir,
                    &config,
                    &options,
                    (tlc, dive_core::Opts::default()),
                    prepared,
                    None,
                    &mut CoreRun::default(),
                    limits,
                );
                assert!(
                    matches!(result, CoreOutcome::Checked(ref r) if matches!(r.verdict, Verdict::Unsupported { .. })),
                    "owner={owner} w={workers} tlc={tlc}: {result:?}"
                );
            }
            let prepared = crate::core_engine::prepare(
                &ir,
                &config,
                &options,
                tlc,
                dive_core::Opts::default(),
                true,
            )
            .expect("prepared");
            let result = check_configured(
                &ir,
                &config,
                &options,
                (tlc, dive_core::Opts::default()),
                prepared,
                None,
                &mut CoreRun::default(),
                base,
            );
            let CoreOutcome::Temporal(report) = result else {
                panic!("budgeted actual route: {result:?}")
            };
            let crate::temporal::Outcome::NativeViolation(word) = report.outcome() else {
                panic!("actual validated word")
            };
            assert_eq!(word.evidence().stats().distinct, 4);
            assert_eq!(word.validation().validation, dive_trace::Validation::Valid);
            assert_eq!(word.word().properties, ["P"]);
        }
    }
}

#[test]
fn planning_budget_stop_uses_the_detailed_core_temporal_failure() {
    for tlc in [false, true] {
        let (ir, config, mut options) = inputs(tlc);
        let prepared = crate::core_engine::prepare(
            &ir,
            &config,
            &options,
            tlc,
            dive_core::Opts::default(),
            true,
        )
        .expect("prepared");
        let watchdog = expired();
        options.budget = watchdog.budget().clone();
        let result = check(
            &ir,
            &config,
            &options,
            (tlc, dive_core::Opts::default()),
            prepared,
            None,
            &mut CoreRun::default(),
        );
        let CoreOutcome::TemporalFailure(failure) = result else {
            panic!("real budget stop: {result:?}")
        };
        assert!(matches!(
            failure.error(),
            crate::temporal::Error::Analysis(AnalysisError::Stopped(_))
        ));
        assert_eq!(
            failure.stage(),
            crate::temporal::Stage::Analysis(Stage::Planning)
        );
        assert_eq!(failure.capture_completed(), Some(false));
        assert!(failure.exploration().is_none());
    }
}

#[test]
#[allow(
    clippy::too_many_lines,
    reason = "actual final and periodic owner boundary controls"
)]
fn native_final_and_due_prefix_stops_keep_actual_analysis_phase_and_counts() {
    for tlc in [false, true] {
        for periodic in [false, true] {
            let (ir, config, mut options) = inputs(tlc);
            // Bind before arming to isolate an interruption in the requested
            // temporal read, rather than a machine-dependent binding duration.
            let Prepared {
                model,
                start,
                store,
                plan,
                ..
            } = crate::core_engine::prepare(
                &ir,
                &config,
                &options,
                tlc,
                dive_core::Opts::default(),
                true,
            )
            .expect("prepared");
            let watchdog = Budget::new(Some(Duration::from_millis(200)), None)
                .start()
                .expect("start")
                .expect("finite");
            options.budget = watchdog.budget().clone();
            let configuration = crate::temporal::core_file_configuration();
            let mut driver = GraphCheck::prepare(
                &model,
                &options,
                configuration.limits,
                configuration.acceptance,
                configuration.graph_labels,
                periodic.then_some(Schedule {
                    min_states: 1,
                    growth_factor: 1,
                }),
            )
            .expect("plan before expiry");
            let control = EvaluationControl::new(&options.budget, Phase::Capture).expect("control");
            let mut atoms = crate::core_native_atoms::NativeAtoms::prepare(
                &model,
                &store,
                &driver,
                &control,
                dive_core::Opts::default(),
            )
            .expect("native predicates before expiry");
            let mut callback =
                |level, graph: &NativeGraph, values: &mut NativeValues<'_>, stats| {
                    if !driver.native_level_due(stats) {
                        return Ok(false);
                    }
                    let csr = CsrCapture::checked_targets(graph.input(), graph.limits(), &control)?;
                    let mut read = |row, control: &EvaluationControl| {
                        wait_and_read(values, row, graph.row(row)?, control, &options.budget)
                    };
                    Ok(driver.level_native(level, &csr, stats, &mut read))
                };
            let mut sink = NativeSink::new(
                &model,
                Arc::clone(&store),
                configuration.limits.capture,
                &options,
                Some(&mut callback),
            )
            .expect("sink");
            let mut out = dive_explore::explore_with(
                &plan,
                &store,
                dive_explore::Config {
                    opts: dive_core::Opts::default(),
                    max_states: None,
                    max_depth: None,
                    workers: 1,
                    warn: true,
                    sample: None,
                },
                &|| false,
                Some(&mut sink),
            );
            assert!(sink.take_error().is_none());
            let (graph, mut values) = sink.finish();
            let prefix = match out.verdict {
                dive_explore::Verdict::PrefixStop { level } => {
                    out.verdict = dive_explore::Verdict::Success;
                    Some(level)
                }
                dive_explore::Verdict::Success => None,
                _ => panic!("actual exploration: {out:?}"),
            };
            assert_eq!(prefix.is_some(), periodic);
            let safety = crate::core_engine::safety_result(
                &Search {
                    ir: &ir,
                    config: &config,
                    options: &options,
                    profile_tlc: tlc,
                    workers: 1,
                    explore_started: Instant::now(),
                },
                &model,
                &store,
                &plan,
                start,
                out,
            );
            let stats = safety.stats.expect("actual counters");
            let analysis = if periodic {
                // This must precede the expired capture-factory poll, preserving
                // the already observed Atoms/Temporal failure at the boundary.
                finish(
                    &graph,
                    &mut values,
                    (&mut driver, &mut atoms),
                    safety,
                    prefix,
                    &options,
                    &control,
                )
                .expect("retained level failure")
            } else {
                let complete = CsrComplete::from_target_producer(
                    graph.input(),
                    safety,
                    options.clone(),
                    graph.limits(),
                    &control,
                )
                .expect("complete before expiry");
                let mut read = |row, control: &EvaluationControl| {
                    wait_and_read(&mut values, row, graph.row(row)?, control, &options.budget)
                };
                driver.finish_native(complete, &mut read).map_err(|f| *f)
            };
            let result = report_outcome(
                crate::temporal::core_native_report(
                    &ir,
                    &config,
                    &options,
                    analysis,
                    periodic,
                    model.symmetry_liveness().clone(),
                    Instant::now(),
                    None,
                ),
                &options,
                &ir,
            );
            let CoreOutcome::TemporalFailure(failure) = result else {
                panic!("typed temporal stop: {result:?}")
            };
            assert_eq!(
                failure.stage(),
                crate::temporal::Stage::Analysis(Stage::Atoms)
            );
            assert_eq!(failure.capture_completed(), Some(!periodic));
            assert_eq!(
                failure.exploration().expect("actual producer facts").stats,
                stats
            );
            assert!(
                matches!(failure.error(), crate::temporal::Error::Analysis(AnalysisError::Stopped(stop)) if stop.phase == Phase::Temporal)
            );
        }
    }
}

fn wait_and_read(
    values: &mut NativeValues<'_>,
    row_id: usize,
    row: &[dive_core::Handle],
    control: &EvaluationControl,
    budget: &Budget,
) -> Result<dive_eval::next::StateVals, AnalysisError> {
    let start = Instant::now();
    while budget.poll().expect("poll").is_none() && start.elapsed() < Duration::from_secs(10) {
        std::thread::sleep(Duration::from_millis(1));
    }
    values.read(row_id, row, control)
}

#[test]
#[allow(
    clippy::too_many_lines,
    reason = "actual full and committed-prefix factory controls"
)]
fn interrupted_capture_factories_keep_real_complete_and_prefix_statistics() {
    for prefix in [false, true] {
        let (ir, config, options) = inputs(false);
        let Prepared {
            model,
            start,
            store,
            plan,
            ..
        } = crate::core_engine::prepare(
            &ir,
            &config,
            &options,
            false,
            dive_core::Opts::default(),
            true,
        )
        .expect("prepared");
        let configuration = crate::temporal::core_file_configuration();
        let mut driver = GraphCheck::prepare(
            &model,
            &options,
            configuration.limits,
            configuration.acceptance,
            configuration.graph_labels,
            None,
        )
        .expect("plans");
        let atom_control =
            EvaluationControl::new(&options.budget, Phase::Capture).expect("control");
        let mut atoms = crate::core_native_atoms::NativeAtoms::prepare(
            &model,
            &store,
            &driver,
            &atom_control,
            dive_core::Opts::default(),
        )
        .expect("native predicates before expiry");
        let mut callback =
            |level, _: &NativeGraph, _: &mut NativeValues<'_>, _| Ok(prefix && level == 1);
        let mut sink = NativeSink::new(
            &model,
            Arc::clone(&store),
            configuration.limits.capture,
            &options,
            Some(&mut callback),
        )
        .expect("sink");
        let mut out = dive_explore::explore_with(
            &plan,
            &store,
            dive_explore::Config {
                opts: dive_core::Opts::default(),
                max_states: None,
                max_depth: None,
                workers: 1,
                warn: true,
                sample: None,
            },
            &|| false,
            Some(&mut sink),
        );
        assert!(sink.take_error().is_none());
        let (graph, mut values) = sink.finish();
        let level = match out.verdict {
            dive_explore::Verdict::Success => None,
            dive_explore::Verdict::PrefixStop { level } => {
                out.verdict = dive_explore::Verdict::Success;
                Some(level)
            }
            _ => panic!("actual producer"),
        };
        assert_eq!(level.is_some(), prefix);
        let safety = crate::core_engine::safety_result(
            &Search {
                ir: &ir,
                config: &config,
                options: &options,
                profile_tlc: false,
                workers: 1,
                explore_started: Instant::now(),
            },
            &model,
            &store,
            &plan,
            start,
            out,
        );
        let stats = safety.stats.expect("actual stats");
        assert_eq!(stats.left_on_queue > 0, prefix);
        let watchdog = expired();
        let control = EvaluationControl::new(watchdog.budget(), Phase::Capture).expect("control");
        let mut stopped_options = options.clone();
        stopped_options.budget = watchdog.budget().clone();
        let checks = driver.periodic_checks();
        let verdict = finish(
            &graph,
            &mut values,
            (&mut driver, &mut atoms),
            safety.clone(),
            level,
            &stopped_options,
            &control,
        )
        .expect_err("factory poll stops before admission");
        assert!(
            matches!(verdict, Verdict::Stopped(ref stopped) if stopped.phase == Phase::Capture)
        );
        let failure =
            crate::temporal::core_capture_stop(verdict, &safety, !prefix, Instant::now(), checks);
        assert_eq!(failure.periodic(), checks);
        assert_eq!(
            failure.stage(),
            crate::temporal::Stage::Analysis(Stage::Capture)
        );
        assert_eq!(failure.capture_completed(), Some(!prefix));
        assert_eq!(failure.exploration().expect("actual boundary").stats, stats);
        assert_eq!(values.metrics()["read_rows"], 0);
    }
}

/// `ir` where the evaluator reports a bug in itself when it reads 424242: an
/// `@` outside `EXCEPT`, which no specification can write.
pub(crate) fn with_bug(ir: &Ir) -> Arc<Ir> {
    let mut ir = serde_json::to_value(ir).expect("IR");
    let marked = ir["exprs"]
        .as_array_mut()
        .expect("expressions")
        .iter_mut()
        .find(|node| node["expr"] == serde_json::json!({ "Num": "424242" }))
        .expect("the mark");
    marked["expr"] = serde_json::json!("ExceptAt");
    Arc::new(serde_json::from_value(ir).expect("the same shape"))
}

/// What replay reads of a module named `PlantedReplay`: [`with_bug`]. The
/// search reads the module itself.
pub(crate) fn planted(ir: &Arc<Ir>) -> Arc<Ir> {
    if ir.module(ir.root()).name == "PlantedReplay" {
        with_bug(ir)
    } else {
        ir.clone()
    }
}

/// The IR of the counter modulo 4 with this `Next` and `P`.
fn counter(next: &str, property: &str) -> Arc<Ir> {
    let source = format!(
        "---- MODULE Capacity ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == {next}\nP == {property}\n====\n"
    );
    let analysis =
        dive_sema::analyze_source("Capacity.tla", &source, &dive_sema::Options::default());
    Arc::new(dive_ir::lower(&analysis).expect("IR"))
}

const STEP: &str = "x' = (x + 1) % 4";

/// The outcome of Core's search on `property`. With `bug`, the
/// evaluator reports a bug in itself where the replay reads 424242.
fn replayed(property: &str, tlc: bool, bug: bool) -> (String, String) {
    let ir = counter(STEP, property);
    let actual = if bug { with_bug(&ir) } else { ir.clone() };
    replayed_as(&ir, &actual, tlc)
}

/// The outcome of Core's search on `searched` when the replay reads `actual`.
fn replayed_as(searched: &Arc<Ir>, actual: &Arc<Ir>, tlc: bool) -> (String, String) {
    let (_, config, options) = inputs(tlc);
    let opts = (tlc, dive_core::Opts::default());
    let prepared = crate::core_engine::prepare(searched, &config, &options, tlc, opts.1, true)
        .expect("prepared");
    let outcome = check(
        actual,
        &config,
        &options,
        opts,
        prepared,
        None,
        &mut CoreRun::default(),
    );
    kind(outcome)
}

fn kind(outcome: CoreOutcome) -> (String, String) {
    match outcome {
        CoreOutcome::Temporal(report) => {
            assert!(matches!(
                report.outcome(),
                crate::temporal::Outcome::NativeViolation(_)
            ));
            ("violation".into(), String::new())
        }
        CoreOutcome::TemporalFailure(failure) => (
            crate::check::temporal_failure_kind(&failure).into(),
            failure.to_string(),
        ),
        CoreOutcome::Checked(result) => match result.verdict {
            Verdict::Unsupported { feature } => ("unsupported".into(), feature),
            other => panic!("{other:?}"),
        },
    }
}

/// A bug that the replay of a temporal counterexample meets is an internal
/// error. A replay that cannot decide the counterexample refuses it (#2566).
#[test]
fn a_bug_in_the_replay_of_a_temporal_counterexample_is_an_internal_error() {
    let property = "[]<>(x = 424242)";
    for tlc in [false, true] {
        assert_eq!(replayed(property, tlc, false).0, "violation");
    }
    let (kind, text) = replayed(property, true, true);
    assert_eq!(kind, "internal-error", "{text}");
    assert!(
        text.contains("DIVE-A0031") && text.contains("@ outside EXCEPT"),
        "{text}"
    );
    // The default profile refuses that expression by name.
    let (kind, text) = replayed(property, false, true);
    assert_eq!(kind, "unsupported", "{text}");
    assert!(text.contains("could not confirm"), "{text}");
}

/// A replay that rejects a temporal counterexample contradicts the search,
/// which is an internal error (#2566).
#[test]
fn a_temporal_counterexample_that_replay_rejects_is_an_internal_error() {
    // The search finds a behavior that stops at 1.
    let searched = counter(STEP, "[]<>(x = 0)");
    for tlc in [false, true] {
        assert_eq!(replayed_as(&searched, &searched, tlc).0, "violation");
        for (next, property, check) in [
            ("x' = (x + 2) % 4", "[]<>(x = 0)", "`next`"),
            (STEP, "[]<>(x = 1)", "`temporal`"),
        ] {
            let (kind, text) = replayed_as(&searched, &counter(next, property), tlc);
            assert_eq!(kind, "internal-error", "{next} {property}: {text}");
            assert!(
                text.contains("DIVE-A0031") && text.contains(check),
                "{text}"
            );
        }
    }
}

/// A word that does not read back, or that replay cannot decide, says nothing
/// about the behavior.
#[test]
fn a_temporal_counterexample_that_replay_cannot_read_is_a_refusal() {
    use dive_trace::{Check, Failure, Report, Validation};
    let (ir, _, options) = inputs(false);
    let invalid = |check| {
        Validation::Invalid(Failure {
            state: 0,
            check,
            detail: "why".into(),
        })
    };
    for (validation, expected) in [
        (invalid(Check::Shape), "unsupported"),
        (Validation::Unsupported("why".into()), "unsupported"),
        (invalid(Check::Init), "internal-error"),
        (invalid(Check::Fairness), "internal-error"),
    ] {
        let error = crate::temporal::Error::EndpointValidation {
            report: Box::new(Report {
                validation: validation.clone(),
                notes: Vec::new(),
                length: 1,
                fault: None,
            }),
        };
        let failure = crate::temporal::Failure::before(error, crate::temporal::Stage::Validation);
        let (kind, text) = kind(report_outcome(Err(failure), &options, &ir));
        assert_eq!(kind, expected, "{validation:?}: {text}");
        assert_eq!(
            text.contains("could not confirm: "),
            expected == "unsupported",
            "{text}"
        );
    }
}

/// An analysis that contradicts itself is an internal error, except under a
/// `VIEW`, which may merge unlike states.
#[test]
fn an_inconsistent_analysis_is_an_internal_error_without_a_view() {
    let (ir, _, options) = inputs(false);
    let inconsistent = AnalysisError::Inconsistent("a row");
    let refused = AnalysisError::Unsupported("a feature");
    assert!(contradicts(&inconsistent, false));
    assert!(!contradicts(&inconsistent, true));
    assert!(!contradicts(&refused, false));
    for (error, expected) in [(inconsistent, "internal-error"), (refused, "unsupported")] {
        let failure = crate::temporal::Failure::before(
            crate::temporal::Error::Analysis(error),
            crate::temporal::Stage::Analysis(Stage::Atoms),
        );
        let (kind, text) = kind(report_outcome(Err(failure), &options, &ir));
        assert_eq!(kind, expected, "{text}");
    }
}

/// A bug that replay meets on the concrete graph, which decides a property
/// when the `VIEW` does not certify it, is not a graph that did not finish
/// (#2566).
#[test]
fn a_bug_on_the_concrete_graph_of_a_view_is_an_internal_error() {
    for (name, expected) in [
        ("HonestReplay", "liveness-violation"),
        ("PlantedReplay", "internal-error"),
    ] {
        for view in ["x", "<<x, y % 2>>"] {
            let folder = std::env::temp_dir().join(format!(
                "dive-view-replay-{name}-{}-{}",
                view.len(),
                std::process::id()
            ));
            std::fs::create_dir_all(&folder).expect("directory");
            let file = folder.join(format!("{name}.tla"));
            std::fs::write(
                &file,
                format!(
                    "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' = (x + 1) % 2 /\\ y' = (y + 1) % 4\nSpec == Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)\nView == {view}\nP == <>(x = 424242)\n====\n"
                ),
            )
            .expect("module");
            std::fs::write(
                file.with_extension("cfg"),
                "SPECIFICATION Spec\nVIEW View\nPROPERTY P\n",
            )
            .expect("configuration");
            let request = crate::check::CheckRequest {
                file,
                compat_tlc: true,
                seed: Some(0),
                workers: Some(1),
                ..crate::check::CheckRequest::default()
            };
            let report = crate::check::check_file(&request).expect("report");
            let _ = std::fs::remove_dir_all(&folder);
            let json = report.to_json();
            assert_eq!(json["verdict"], expected, "{view}: {json}");
            if name == "PlantedReplay" {
                assert_eq!(report.exit_code(), 4, "{view}: {json}");
                let message = json["message"].as_str().expect("message");
                assert!(message.contains("@ outside EXCEPT"), "{view}: {message}");
            }
        }
    }
}
