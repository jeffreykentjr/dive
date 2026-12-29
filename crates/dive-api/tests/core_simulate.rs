//! Compiled finite simulation retains check semantics and independent witnesses.
use crate::agreed;
const AGREED: &str = include_str!("fixtures/agreed/core_simulate.json");
use dive_api::{SimulateRequest, simulate_file};
use serde_json::Value;
use std::path::PathBuf;

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;
fn request(name: &str, compat_tlc: bool) -> SimulateRequest {
    {
        let mut built = SimulateRequest::default();
        built.file = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../dive-sim/tests/fixtures/{name}.tla"));
        built.compat_tlc = compat_tlc;
        built.seed = Some(7);
        built.traces = 3;
        built.depth = Some(5);
        built
    }
}
fn checked(document: &Value) {
    assert_eq!(document["engine"], "core", "{document}");
    assert_eq!(document["engine_requested"], "core");
    assert_eq!(
        document["options"]["execution_scope"],
        "compiled-plan-simulation"
    );
    assert_eq!(document["options"]["workers_used"], 1, "{document}");
    assert_eq!(document["model_proved"], false);
    assert!(document["engine_fallback"].is_null());
    for trace in document["traces"].as_array().into_iter().flatten() {
        assert_eq!(trace["validation"]["result"], "valid", "{document}");
    }
}

#[test]
fn core_samples_replay_and_statistics_do_not_change_choices() -> Result {
    for compat in [false, true] {
        let request = request("SimChoice", compat);
        let plain = simulate_file(&request)?.to_json();
        checked(&plain);
        assert_eq!(plain["result"], "sampled");
        assert_eq!(plain, simulate_file(&request)?.to_json());
        let counted = simulate_file(&{
            let mut built = request;
            built.action_stats = true;
            built
        })?
        .to_json();
        checked(&counted);
        for field in ["result", "statistics", "traces", "runtime_output"] {
            assert_eq!(plain[field], counted[field]);
        }
        assert_eq!(counted["action_flow"]["mode"], "basic");
    }
    Ok(())
}

#[test]
fn deterministic_violations_and_errors_keep_reference_classes() -> Result {
    for compat in [false, true] {
        for name in [
            "SimInvariant",
            "SimInitialInvariant",
            "SimInitialPrecedence",
            "SimDeadlock",
            "SimActionProperty",
            "SimInvariantError",
            "SimAssumeFalse",
            "SimEmpty",
            "SimExcludedInitial",
            "SimIncomplete",
            "SimInitialIncomplete",
        ] {
            let request = request(name, compat);
            let reference = dive_api::simulate_file(&request)?.to_json();
            let native = simulate_file(&request)?.to_json();
            assert_eq!(native["engine"], "core", "{name}: {native}");
            for field in ["result", "tlc_code", "exit_code", "violation_validated"] {
                agreed::check_eq(
                    AGREED,
                    "deterministic_violations_and_errors_keep_reference_classes/0",
                    &(native[field]),
                    &(reference[field]),
                );
            }
            if native["result"] == "violation" {
                checked(&native);
            }
        }
    }
    Ok(())
}

#[test]
fn direct_captured_and_configured_prints_keep_actual_output() -> Result {
    for compat in [false, true] {
        for name in [
            "RuntimePrintDirect",
            "RuntimePrintCaptured",
            "RuntimePrintConfigured",
            "RuntimePrintConditional",
        ] {
            let request = request(&format!("runtime-print/{name}"), compat);
            let reference = dive_api::simulate_file(&request)?.to_json();
            let native = simulate_file(&request)?.to_json();
            checked(&native);
            if name == "RuntimePrintConditional" {
                // The RandomElement step samples (ADR 0162 §8): `x` reaches
                // 2 on the first trace and violates `Safe`, as in TLC.
                assert_eq!(native["result"], "violation");
                assert_eq!(native["observed_violation"]["name"], "Safe");
                assert_eq!(native["violation_validated"], true);
                assert_eq!(native["statistics"]["generated"], 3);
                assert_eq!(
                    native["traces"][0]["document"]["states"][2]["draws"],
                    serde_json::json!([true])
                );
                agreed::check_eq(
                    AGREED,
                    "direct_captured_and_configured_prints_keep_actual_output/0",
                    &(native["runtime_output"]),
                    &(reference["runtime_output"]),
                );
                continue;
            }
            for field in [
                "result",
                "tlc_code",
                "runtime_output",
                "startup_output",
                "violation_validated",
            ] {
                agreed::check_eq(
                    AGREED,
                    "direct_captured_and_configured_prints_keep_actual_output/1",
                    &(native[field]),
                    &(reference[field]),
                );
            }
        }
    }
    Ok(())
}

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
fn source(name: &str, text: &str, config: &str) -> Result<(Scratch, PathBuf)> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let directory = std::env::temp_dir().join(format!(
        "dive-core-mode-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir(&directory)?;
    let file = directory.join(format!("{name}.tla"));
    std::fs::write(&file, text)?;
    std::fs::write(file.with_extension("cfg"), config)?;
    Ok((Scratch(directory), file))
}

#[test]
fn compound_states_and_fairness_only_specs_produce_independent_violations() -> Result {
    let compound = "---- MODULE Compound ----\nEXTENDS Naturals, Sequences\nVARIABLES q, f\nInit == q = <<>> /\\ f = [i \\in {1, 2} |-> {}]\nNext == \\/ /\\ Len(q) < 3\n           /\\ q' = Append(q, Len(q))\n           /\\ f' = [f EXCEPT ![1] = @ \\cup {Len(q)}]\n        \\/ UNCHANGED <<q, f>>\nInv == Len(q) < 3\n====\n";
    let fair = "---- MODULE Fair ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nInv == x < 3\n====\n";
    for (name, text, config) in [
        (
            "Compound",
            compound,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        ("Fair", fair, "SPECIFICATION Spec\nINVARIANT Inv\n"),
    ] {
        let (_scratch, file) = source(name, text, config)?;
        for compat in [false, true] {
            let report = simulate_file(&{
                let mut built = SimulateRequest::default();
                file.clone_into(&mut built.file);
                built.compat_tlc = compat;
                built.seed = Some(0);
                built.traces = 10;
                built.depth = Some(10);
                built
            })?
            .to_json();
            checked(&report);
            assert_eq!(report["result"], "violation", "{name}: {report}");
            assert_eq!(report["observed_violation"]["name"], "Inv");
            assert_eq!(report["violation_validated"], true);
        }
    }
    Ok(())
}

/// VIEW does not affect simulation: the same traces, statistics and output
/// as without it, a note saying so, and an exhausted budget still stops.
#[test]
fn view_samples_as_without_it_and_budgets_still_stop() -> Result {
    use dive_api::BudgetSetting;
    use std::time::Duration;

    let file =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../dive-sim/tests/fixtures/SimView.tla");
    let (_scratch, plain) = source(
        "SimView",
        &std::fs::read_to_string(&file)?,
        "INIT Init\nNEXT Next\n",
    )?;
    for compat_tlc in [false, true] {
        let mut request = SimulateRequest::default();
        file.clone_into(&mut request.file);
        request.compat_tlc = compat_tlc;
        request.seed = Some(7);
        request.traces = 2;
        request.depth = Some(3);
        let viewed = simulate_file(&request)?.to_json();
        checked(&viewed);
        assert_eq!(viewed["result"], "sampled", "{viewed}");
        assert_eq!(
            viewed["notes"],
            serde_json::json!([
                "VIEW V does not affect simulation, which never deduplicates states."
            ])
        );
        let unviewed = simulate_file(&{
            let mut built = request.clone();
            plain.clone_into(&mut built.file);
            built
        })?
        .to_json();
        for field in ["result", "statistics", "startup_output", "runtime_output"] {
            assert_eq!(viewed[field], unviewed[field], "{field}");
        }
        for (left, right) in viewed["traces"]
            .as_array()
            .into_iter()
            .flatten()
            .zip(unviewed["traces"].as_array().into_iter().flatten())
        {
            assert_eq!(left["document"], right["document"]);
        }
        let limited = simulate_file(&{
            let mut built = request;
            built.time_limit = BudgetSetting::Explicit(Duration::from_nanos(1));
            built.max_memory = BudgetSetting::Unlimited;
            built
        })?
        .to_json();
        assert_eq!(limited["result"], "stopped", "{limited}");
        assert_eq!(limited["violation_validated"], false);
    }
    Ok(())
}

#[test]
fn the_default_engine_refuses_runtime_effects_on_core_and_never_retries() -> Result {
    for compat in [false, true] {
        let request = request("runtime-print/RuntimePrintRegister", compat);
        let reference = dive_api::simulate_file(&request)?.to_json();
        let explicit = simulate_file(&request)?.to_json();
        assert_eq!(explicit["engine"], "core");
        assert!(explicit["engine_fallback"].is_null());
        assert_eq!(explicit["result"], "unsupported");
        agreed::check_eq(
            AGREED,
            "the_default_engine_refuses_runtime_effects_on_core_and_never_retries/0",
            &(explicit["runtime_output"]),
            &(reference["runtime_output"]),
        );
        let default = dive_api::simulate_file(&request)?.to_json();
        assert_eq!(default["engine"], "core");
        assert_eq!(default["engine_requested"], "core");
        assert!(default["engine_fallback"].is_null());
        assert_eq!(default["result"], "unsupported");
        assert_eq!(default["runtime_output"], explicit["runtime_output"]);
        assert_eq!(default["statistics"], explicit["statistics"]);
    }
    let (_scratch, file) = source(
        "DeniedArgs",
        "---- MODULE DeniedArgs ----\nEXTENDS Naturals,TLC\nVARIABLE x\nInit == x = 0\nNext == TLCSet(0, PrintT(\"must-not-run\")) /\\ x' = x + 1\n====\n",
        "INIT Init\nNEXT Next\n",
    )?;
    let report = simulate_file(&{
        let mut built = SimulateRequest::default();
        built.file = file;
        built.seed = Some(0);
        built.traces = 1;
        built.depth = Some(1);
        built
    })?
    .to_json();
    assert_eq!(report["result"], "unsupported");
    assert_eq!(report["options"]["workers_used"], 1, "{report}");
    assert_eq!(report["runtime_output"], serde_json::json!([]));
    Ok(())
}

#[test]
fn native_prefix_stops_do_not_start_unbounded_independent_replay() -> Result {
    let (_scratch, file) = source(
        "Endless",
        "---- MODULE Endless ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====\n",
        "INIT Init\nNEXT Next\n",
    )?;
    for compat in [false, true] {
        let start = std::time::Instant::now();
        let report = simulate_file(&{
            let mut built = SimulateRequest::default();
            file.clone_into(&mut built.file);
            built.compat_tlc = compat;
            built.seed = Some(7);
            built.traces = 100_000;
            built.depth = Some(10);
            built.time_limit =
                dive_api::BudgetSetting::Explicit(std::time::Duration::from_millis(50));
            built.max_memory = dive_api::BudgetSetting::Unlimited;
            built
        })?
        .to_json();
        assert_eq!(report["result"], "stopped", "{report}");
        assert_eq!(report["exit_code"], 5);
        assert_eq!(report["stopped"]["phase"], "simulation");
        assert_eq!(report["violation_validated"], false);
        assert_eq!(report["model_proved"], false);
        assert!(start.elapsed() < std::time::Duration::from_secs(2));
    }
    Ok(())
}

/// `ALIAS` renders each trace's validated states beside them; the states
/// themselves are unchanged. A failed lookup, which TLC reports only when it
/// prints a trace, stays a named refusal.
#[test]
fn alias_renders_and_a_failed_lookup_refuses() -> Result {
    let text = "---- MODULE SimAlias ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3\nAlias == [y |-> x * 2]\n====\n";
    let (_scratch, file) = source(
        "SimAlias",
        text,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Alias\n",
    )?;
    let (_missing_scratch, missing) = source(
        "SimAlias",
        text,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Missing\n",
    )?;
    for compat_tlc in [false, true] {
        let mut request = SimulateRequest::default();
        file.clone_into(&mut request.file);
        request.compat_tlc = compat_tlc;
        request.seed = Some(7);
        request.traces = 3;
        request.depth = Some(10);
        let report = simulate_file(&request)?.to_json();
        assert_eq!(report["result"], "violation", "{report}");
        assert_eq!(report["observed_violation"]["name"], "Inv");
        assert_eq!(report["violation_validated"], true, "{report}");
        assert_eq!(report["notes"], serde_json::json!([]), "{report}");
        assert_eq!(
            report["traces"][0]["alias"],
            serde_json::json!([
                {"record": {"y": 0}},
                {"record": {"y": 2}},
                {"record": {"y": 4}},
                {"record": {"y": 6}}
            ]),
            "{report}"
        );
        let last = report["traces"][0]["document"]["states"]
            .as_array()
            .and_then(|states| states.last())
            .cloned()
            .unwrap_or_default();
        assert_eq!(last["values"], serde_json::json!({"x": 3}), "{report}");
        let refused = simulate_file(&{
            let mut built = request;
            missing.clone_into(&mut built.file);
            built
        })?
        .to_json();
        assert_eq!(refused["result"], "unsupported", "{refused}");
        assert_eq!(
            refused["message"], "simulation ALIAS whose definition lookup fails",
            "{refused}"
        );
    }
    Ok(())
}

/// Simulation keeps only successors inside the constraints, so the last
/// in-model state is a deadlock, as pinned TLC `-simulate` reports (#896).
#[test]
fn constraint_excluded_successors_end_in_a_validated_deadlock() -> Result {
    for (name, compat) in ["SimConstraintDeadlock", "SimLevelConstraintDeadlock"]
        .into_iter()
        .flat_map(|name| [(name, false), (name, true)])
    {
        let mut request = request(name, compat);
        request.traces = 1;
        request.depth = Some(20);
        request.seed = Some(0);
        let report = simulate_file(&request)?.to_json();
        checked(&report);
        assert_eq!(report["result"], "violation", "{name}: {report}");
        assert_eq!(report["observed_violation"]["kind"], "deadlock");
        assert_eq!(report["violation_validated"], true);
        assert_eq!(report["exit_code"], 11);
        assert_eq!(report["statistics"]["generated"], 4);
        assert_eq!(
            report["traces"][0]["tlc_states"],
            serde_json::json!([{"x": 0}, {"x": 1}, {"x": 2}])
        );
    }
    Ok(())
}

fn module(name: &str, next: &str, more: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == {next}\n{more}\n====\n"
    )
}

fn simulated(name: &str, text: &str, config: &str, compat: bool, generate: bool) -> Result<Value> {
    let (_scratch, file) = source(name, text, config)?;
    let mut request = SimulateRequest::default();
    request.file = file;
    request.compat_tlc = compat;
    request.seed = Some(0);
    request.traces = 3;
    request.depth = Some(6);
    request.generation = generate;
    Ok(simulate_file(&request)?.to_json())
}

/// An evaluation error in `Next` or in a constraint ends the run with a trace
/// up to the state the step left, as TLC's simulator does (exit 255).
#[test]
fn an_error_in_next_or_a_constraint_is_reported_with_the_trace_before_it() -> Result {
    const COUNT: &str = "x < 4 /\\ x' = x + 1";
    let next = [
        "x' = x + 1 + 0 * (1 \\div (2 - x))",
        "1 \\div (2 - x) # 7 /\\ x' = x + 1",
        "(x = 2 /\\ x' = 1 \\div 0) \\/ x' = x + 1",
        "x' = IF x = 2 THEN Head(<<>>) ELSE x + 1",
        "x' = IF x = 2 THEN [a |-> 1].b ELSE x + 1",
        "Assert(x < 2, \"stop\") /\\ x' = x + 1",
        "x' = IF x = 2 THEN x + TRUE ELSE x + 1",
        "IF x = 2 THEN (IF x THEN x' = 0 ELSE x' = 1) ELSE x' = x + 1",
        "x' = CASE x < 2 -> x + 1",
    ];
    let constraints = [
        ("C == 1 \\div (3 - x) # 9", "CONSTRAINT C"),
        ("C == Assert(x < 3, \"stop\")", "CONSTRAINT C"),
        ("C == 1 \\div (3 - x') # 9", "ACTION_CONSTRAINT C"),
        ("C == IF x = 3 THEN x ELSE TRUE", "CONSTRAINT C"),
    ];
    let models = next.iter().map(|next| (module("E", next, ""), "")).chain(
        constraints
            .iter()
            .map(|(more, config)| (module("E", COUNT, more), *config)),
    );
    for (text, constraint) in models {
        let config = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{constraint}\n");
        for compat in [false, true] {
            // A constructed step may take the other disjunct.
            for generate in [false, true] {
                if generate && text.contains("\\/") {
                    continue;
                }
                let report = simulated("E", &text, &config, compat, generate)?;
                let at = format!("{text} {compat} {generate}: {report}");
                assert_eq!(report["result"], "evaluation-error", "{at}");
                assert_eq!(report["exit_code"], if compat { 255 } else { 13 }, "{at}");
                let trace = &report["traces"][0];
                assert_eq!(trace["validation"]["result"], "valid", "{at}");
                let states = trace["document"]["states"].as_array().ok_or("states")?;
                assert_eq!(states.len(), 3, "{at}");
            }
        }
    }
    Ok(())
}

#[test]
fn a_constraint_without_a_value_on_an_initial_state_is_an_error() -> Result {
    let text = module("E", "x' = x", "C == 1 \\div x > 0");
    for compat in [false, true] {
        let report = simulated(
            "E",
            &text,
            "INIT Init\nNEXT Next\nCONSTRAINT C\n",
            compat,
            false,
        )?;
        assert_eq!(report["result"], "evaluation-error", "{report}");
        assert_eq!(
            report["exit_code"],
            if compat { 255 } else { 13 },
            "{report}"
        );
    }
    Ok(())
}

/// TLC's simulator checks invariants and step properties before it reads the
/// constraints, so the violation stands (#2659).
#[test]
fn a_violation_is_reported_where_a_constraint_has_no_value() -> Result {
    let next = "x < 4 /\\ x' = x + 1";
    for (more, config, name) in [
        (
            "C == 1 \\div (2 - x) # 9\nI == x < 2",
            "CONSTRAINT C\nINVARIANT I",
            "I",
        ),
        (
            "C == 1 \\div (2 - x') # 9\nI == x < 2",
            "ACTION_CONSTRAINT C\nINVARIANT I",
            "I",
        ),
        (
            "C == 1 \\div (2 - x') # 9\nP == [][x' # 2]_x",
            "ACTION_CONSTRAINT C\nPROPERTY P",
            "P",
        ),
        (
            "C == 1 \\div x # 9\nI == x > 0",
            "CONSTRAINT C\nINVARIANT I",
            "I",
        ),
    ] {
        let text = module("E", next, more);
        let config = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}\n");
        for compat in [false, true] {
            let report = simulated("E", &text, &config, compat, false)?;
            assert_eq!(report["result"], "violation", "{more}: {report}");
            assert_eq!(report["observed_violation"]["name"], name, "{report}");
            assert_eq!(report["violation_validated"], true, "{report}");
        }
    }
    let text = "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nvars == <<x, y>>\nInit == x = 0 /\\ y = 0\nNext == x < 3 /\\ x' = x + 1 /\\ y' = 1 - y\nSpec == Init /\\ [][Next]_vars\nAct == [][y' = y]_x\nLive == <>(y = 0)\nACon == 1 \\div (0 - x) < 5\n====\n";
    let config = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nACTION_CONSTRAINT ACon\nPROPERTY Live\nPROPERTY Act\n";
    for compat in [false, true] {
        let report = simulated("M", text, config, compat, false)?;
        assert_eq!(report["result"], "violation", "{report}");
        assert_eq!(report["observed_violation"]["name"], "Act", "{report}");
        assert_eq!(report["violation_validated"], true, "{report}");
    }
    Ok(())
}
