//! Core against the comparison kernel's case table (ADR 0172,
//! `conformance/semantics/eq3-cases.json`), in the default profile. The
//! validator's evaluator runs the same table in `dive-eval`'s `eq3_cases`
//! test.
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::symbolic::{self, Outcome, Row, Status, Strategy};
use dive_api::{CheckRequest, check_file_core_opts};
use dive_symbolic::Json;

/// The module text that evaluates `expr` in `context` (see the case table's
/// `about`): an invariant, an `Init` or `Next` guard, or an `ASSUME`.
fn module(i: usize, expr: &str, context: &str) -> String {
    let (init, next, inv) = match context {
        "init" => (
            format!("v = 0 /\\ ({expr})"),
            "UNCHANGED v".to_owned(),
            "TRUE".to_owned(),
        ),
        "next" => (
            "v = 0".to_owned(),
            format!("v < 1 /\\ ({expr}) /\\ v' = v + 1"),
            "TRUE".to_owned(),
        ),
        "assume" => (
            "v = 0".to_owned(),
            "UNCHANGED v".to_owned(),
            "TRUE".to_owned(),
        ),
        _ => (
            "v = 0".to_owned(),
            "UNCHANGED v".to_owned(),
            format!("v = 0 /\\ ({expr})"),
        ),
    };
    let assume = if context == "assume" {
        format!("ASSUME {expr}\n")
    } else {
        String::new()
    };
    let mut instances = String::new();
    if expr.contains("UG!") {
        instances.push_str("UG == INSTANCE UndirectedGraphs\n");
    }
    if expr.replace("UG!", "").contains("G!") {
        instances.push_str("G == INSTANCE Graphs\n");
    }
    if expr.contains("SE!") {
        instances.push_str("SE == INSTANCE SequencesExt\n");
    }
    if expr.contains("Fn!") {
        instances.push_str("Fn == INSTANCE Functions\n");
    }
    if expr.contains("J!") {
        instances.push_str("J == INSTANCE Json\n");
    }
    format!(
        "---- MODULE Case{i} ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\nVARIABLE v\n{instances}{assume}Init == {init}\nNext == {next}\nInv == {inv}\n====\n"
    )
}

/// The case's outcome class, and the run's message, in the default profile
/// or under `--compat=tlc`, where TLC's evaluation error is the class
/// `evaluation-error`.
fn outcome(
    dir: &std::path::Path,
    i: usize,
    expr: &str,
    context: &str,
    compat_tlc: bool,
) -> (String, String) {
    let file = dir.join(format!("Case{i}.tla"));
    std::fs::write(&file, module(i, expr, context)).expect("spec");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("config");
    let req = CheckRequest {
        config: Some(file.with_extension("cfg")),
        file,
        library_paths: vec![
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../dive-eval/tests/fixtures/community-modules"),
        ],
        compat_tlc,
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    };
    let doc = check_file_core_opts(&req, "")
        .expect("core invocation")
        .to_json();
    let message = doc["message"].as_str().unwrap_or_default().to_owned();
    let distinct = doc["statistics"]["distinct"].as_u64().unwrap_or(u64::MAX);
    let class = match (doc["verdict"].as_str().unwrap_or_default(), context) {
        ("success", "next") if distinct == 2 => "TRUE".to_owned(),
        ("success", "next") if distinct == 1 => "FALSE".to_owned(),
        ("success", "init") if distinct == 1 => "TRUE".to_owned(),
        ("success", "init") if distinct == 0 => "FALSE".to_owned(),
        ("success", "inv" | "assume") => "TRUE".to_owned(),
        ("invariant-violation", "inv") | ("assumption-failure", "assume") => "FALSE".to_owned(),
        ("evaluation-error" | "assumption-failure", _)
            if message.contains("unspecified-value: ") =>
        {
            "unspecified-value".to_owned()
        }
        ("unsupported", _) => "unsupported".to_owned(),
        ("evaluation-error", _) if compat_tlc => "evaluation-error".to_owned(),
        (other, _) => format!("{other} ({distinct} states)"),
    };
    (class, message)
}

#[test]
fn core_follows_the_case_table() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance/semantics");
    let table: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(root.join("eq3-cases.json")).expect("case table"),
    )
    .expect("JSON");
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("dive-eq3-{}-{suffix}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let mut failures = Vec::new();
    for (i, case) in table["cases"].as_array().expect("cases").iter().enumerate() {
        let expr = case["expr"].as_str().expect("expr");
        let want = case["core_now"]
            .as_str()
            .or_else(|| case["now"].as_str())
            .or_else(|| case["expect"].as_str())
            .expect("expect");
        let context = case["context"].as_str().unwrap_or("inv");
        let (got, message) = outcome(&dir, i, expr, context, false);
        if got != want {
            failures.push(format!(
                "{expr} [{context}]: want {want}, got {got}: {message}"
            ));
        }
        // The outcome under `--compat=tlc`, where the row records it.
        if let Some(want) = case["core_compat"]
            .as_str()
            .or_else(|| case["compat"].as_str())
        {
            let (got, message) = outcome(&dir, i, expr, context, true);
            if got != want {
                failures.push(format!(
                    "{expr} [{context}, --compat=tlc]: want {want}, got {got}: {message}"
                ));
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Core's verdict on a model with this initial predicate in the default
/// profile, with its distinct state count on success.
fn initial(dir: &std::path::Path, i: usize, init: &str) -> String {
    let file = dir.join(format!("Store{i}.tla"));
    std::fs::write(
        &file,
        format!(
            "---- MODULE Store{i} ----\nEXTENDS Integers, FiniteSets\nVARIABLE v\nInit == {init}\nNext == UNCHANGED v\n====\n"
        ),
    )
    .expect("spec");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("config");
    let req = CheckRequest {
        config: Some(file.with_extension("cfg")),
        file,
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    };
    let doc = check_file_core_opts(&req, "")
        .expect("core invocation")
        .to_json();
    let message = doc["message"].as_str().unwrap_or_default().to_owned();
    match doc["verdict"].as_str().unwrap_or_default() {
        "success" => format!("{} states", doc["statistics"]["distinct"]),
        "evaluation-error" if message.contains("unspecified-value: ") => {
            "unspecified-value".to_owned()
        }
        other => format!("{other}: {message}"),
    }
}

/// A record field or function-set domain whose identity TLA+ leaves open
/// stays unbuilt until something needs it; a state that would store one
/// stops with `unspecified-value`. The validator's `eq3_cases` test checks
/// the same models.
#[test]
fn a_state_storing_an_undetermined_set_stops() {
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("dive-eq3-store-{}-{suffix}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let cases = [
        ("v = [a |-> {1, TRUE}]", "unspecified-value"),
        ("v = <<[a |-> {1, TRUE}]>>", "unspecified-value"),
        ("v = [{1, TRUE} -> {0}]", "unspecified-value"),
        (
            "v = Cardinality([{1, TRUE} -> {0}]) /\\ TRUE \\in [a |-> {1, TRUE}].a",
            "1 states",
        ),
        ("v = [a |-> {1, TRUE}] /\\ FALSE", "0 states"),
    ];
    let mut failures = Vec::new();
    for (i, (init, want)) in cases.iter().enumerate() {
        let got = initial(&dir, i, init);
        if got != *want {
            failures.push(format!("{init}: want {want}, got {got}"));
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `v \in S` binds the elements of a set whose identity TLA+ leaves open as
/// written (ADR 0172 rule 1), as `\E y \in S : v = y` does; a state that
/// would store such a set stops. The validator's `eq3_cases` test checks
/// the same models.
#[test]
fn initial_states_enumerate_undetermined_sets_as_written() {
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("dive-eq3-enum-{}-{suffix}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let cases = [
        ("v \\in {TRUE, 1}", "2 states"),
        ("v \\in ({0} \\ {TRUE, 1, 0})", "0 states"),
        ("v \\in {TRUE, 1} \\cup {2}", "3 states"),
        ("v \\in UNION {{TRUE}, {1}}", "2 states"),
        ("v \\in {x \\in {TRUE, 1} : TRUE}", "2 states"),
        ("v \\in {x : x \\in {TRUE, 1}}", "2 states"),
        ("v = SUBSET {TRUE, 1}", "unspecified-value"),
        ("v = {TRUE, 1} \\X {2}", "unspecified-value"),
        ("v = {{TRUE, 1}, {2}}", "unspecified-value"),
        ("v = Cardinality({{TRUE, 1}, {2}})", "1 states"),
        ("v = [e |-> {1} \\X {TRUE, 1}]", "unspecified-value"),
        ("v = <<{1} \\X {TRUE, 1}>>", "unspecified-value"),
        (
            "v = (<<1, TRUE>> \\in [e |-> {1} \\X {TRUE, 1}].e)",
            "1 states",
        ),
    ];
    let mut failures = Vec::new();
    for (i, (init, want)) in cases.iter().enumerate() {
        let got = initial(&dir, i, init);
        if got != *want {
            failures.push(format!("{init}: want {want}, got {got}"));
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The counterexample of a successor that would store a record holding an
/// undetermined set ends in that state's `unspecified-value`, and
/// independent validation reproduces it (ADR 0172 rule 1).
#[test]
fn a_stored_undetermined_set_trace_validates() {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("dive-eq3-trace-{}-{suffix}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    for (i, next) in [
        "v' = [e |-> {TRUE, 1}]",
        "v' = <<[e |-> {TRUE, 1}]>>",
        "v' = [x \\in {1} |-> [e |-> {TRUE, 1}]]",
    ]
    .iter()
    .enumerate()
    {
        let file = dir.join(format!("Trace{i}.tla"));
        std::fs::write(
            &file,
            format!(
                "---- MODULE Trace{i} ----\nVARIABLE v\nInit == v = 0\nNext == v = 0 /\\ {next}\n====\n"
            ),
        )
        .expect("spec");
        let config = file.with_extension("cfg");
        std::fs::write(&config, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").expect("config");
        let req = CheckRequest {
            config: Some(config.clone()),
            file: file.clone(),
            workers: Some(1),
            seed: Some(0),
            fp: Some(0),
            ..CheckRequest::default()
        };
        let json = check_file_core_opts(&req, "")
            .expect("core invocation")
            .to_json();
        assert_eq!(json["verdict"], "evaluation-error", "{next}: {json:#}");
        assert!(
            json["message"]
                .as_str()
                .is_some_and(|m| m.contains("unspecified-value: ")),
            "{next}: {json:#}"
        );
        let options = TraceOptions {
            run: Some((0, 0)),
            ..TraceOptions::default()
        };
        let validator = SpecModel::load(&file, &config, &options).expect("bind validator");
        let doc = TraceDoc::from_json(&json["counterexample"]["trace"]).expect("trace");
        let validation = validator
            .try_validate(&doc)
            .expect("validation runs")
            .validation;
        assert_eq!(validation, Validation::Valid, "{next}: {json:#}");
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// A temporal subscript compares stored states by identity in the default
/// profile (ADR 0172 rule 3): the step from `<<TRUE>>` to `<<1>>` changes
/// `v`, so `WF_v(Next)` forces it, and the lasso Core reports validates.
#[test]
fn a_subscript_step_between_open_values_is_a_change() {
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("dive-eq3-wf-{}-{suffix}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let cases = [
        ("[]<>(Len(v) = 1)", "success"),
        ("<>[](Len(v) = 1)", "success"),
        ("<>(Len(v) = 2)", "liveness-violation"),
    ];
    let mut failures = Vec::new();
    for (i, (property, want)) in cases.iter().enumerate() {
        let file = dir.join(format!("Wf{i}.tla"));
        std::fs::write(
            &file,
            format!(
                "---- MODULE Wf{i} ----\nEXTENDS Sequences\nVARIABLE v\nInit == v = <<TRUE>>\nNext == v' = <<1>>\nSpec == Init /\\ [][Next]_v /\\ WF_v(Next)\nP == {property}\n====\n"
            ),
        )
        .expect("spec");
        std::fs::write(
            file.with_extension("cfg"),
            "SPECIFICATION Spec\nPROPERTY P\n",
        )
        .expect("config");
        let req = CheckRequest {
            config: Some(file.with_extension("cfg")),
            file,
            workers: Some(1),
            seed: Some(0),
            fp: Some(0),
            ..CheckRequest::default()
        };
        let json = check_file_core_opts(&req, "")
            .expect("core invocation")
            .to_json();
        let verdict = json["verdict"].as_str().unwrap_or_default();
        if verdict != *want {
            failures.push(format!("{property}: want {want}, got {json}"));
        } else if verdict == "success" && json["statistics"]["distinct"] != 2 {
            failures.push(format!("{property}: want 2 states, got {json}"));
        } else if verdict == "liveness-violation" && json["counterexample"]["validation"] != "valid"
        {
            failures.push(format!("{property}: want a valid lasso, got {json}"));
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `x' = x'` with `x'` not yet assigned is an assignment site, not an
/// equality of one expression with itself: the default profile's Leibniz
/// rule (`e = e` is TRUE) does not apply to it, and the run ends as under
/// `--compat=tlc`.
#[test]
fn a_primed_self_equality_stays_an_assignment() {
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("dive-eq3-prime-{}-{suffix}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join("Prime.tla");
    std::fs::write(
        &file,
        "---- MODULE Prime ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x'\n====\n",
    )
    .expect("spec");
    std::fs::write(file.with_extension("cfg"), "INIT Init\nNEXT Next\n").expect("config");
    let outcome = |compat_tlc| {
        let req = CheckRequest {
            config: Some(file.with_extension("cfg")),
            file: file.clone(),
            compat_tlc,
            workers: Some(1),
            seed: Some(0),
            fp: Some(0),
            ..CheckRequest::default()
        };
        let doc = dive_api::check_file(&req).expect("check runs").to_json();
        (
            doc["verdict"].clone(),
            doc["statistics"]["distinct"].clone(),
        )
    };
    let (canonical, compat) = (outcome(false), outcome(true));
    std::fs::remove_dir_all(&dir).expect("remove temporary inputs");
    assert_ne!(canonical.0, "success", "{canonical:?}");
    assert_eq!(canonical, compat);
}

/// A symbolic strategy's final row on a module and configuration.
fn symbolic_report(name: &str, module: &str, cfg: &str, strategy: Strategy) -> (Status, Row) {
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "dive-eq3-symbolic-{name}-{}-{suffix}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join(format!("{name}.tla"));
    let config = file.with_extension("cfg");
    std::fs::write(&file, module).expect("spec");
    std::fs::write(&config, cfg).expect("config");
    let mut rows = Vec::new();
    let outcome = symbolic::check(
        &symbolic::CheckRequest::new(file, config, strategy),
        &mut |row| rows.push(row.clone()),
    )
    .expect("symbolic check");
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    let Outcome::Done(status) = outcome else {
        panic!("{name}: {outcome:?}");
    };
    (status, rows.pop().expect("a final row"))
}

/// Core's report on a module and configuration in the default profile.
fn core_report(name: &str, module: &str, cfg: &str) -> serde_json::Value {
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("dive-eq3-{name}-{}-{suffix}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join(format!("{name}.tla"));
    std::fs::write(&file, module).expect("spec");
    std::fs::write(file.with_extension("cfg"), cfg).expect("config");
    let req = CheckRequest {
        config: Some(file.with_extension("cfg")),
        file,
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    };
    let doc = check_file_core_opts(&req, "")
        .expect("core invocation")
        .to_json();
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    doc
}

/// A reading whose consistency check fails (here comparing a typed model
/// value with an integer inside a set) is not dropped as inconsistent: the
/// readings stay undecided, and no verdict rests on the others alone.
#[test]
fn a_failed_consistency_check_keeps_the_reading() {
    for (i, inv) in [
        "IF {C} = <<1>> THEN {1} # <<2>> ELSE FALSE",
        "({1} = FALSE) \\/ ({C} = TRUE)",
    ]
    .iter()
    .enumerate()
    {
        let doc = core_report(
            &format!("Consistency{i}"),
            &format!(
                "---- MODULE Consistency{i} ----\nEXTENDS Integers\nCONSTANT C\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == {inv}\n====\n"
            ),
            "CONSTANT C = A_x\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        let verdict = doc["verdict"].as_str().unwrap_or_default();
        assert!(
            matches!(verdict, "unsupported" | "evaluation-error"),
            "{inv}: {doc}"
        );
    }
}

/// A subscript whose own value is open but the same before and after the
/// step does not change: `<<Next>>_(x = 1)` with `x' = x` is FALSE, so
/// the initial state deadlocks, and `[][FALSE]_(x = 1)` holds.
#[test]
fn an_open_subscript_kept_by_the_step_is_unchanged() {
    let doc = core_report(
        "OpenAngle",
        "---- MODULE OpenAngle ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = TRUE /\\ y = 0\nNext == <<y' = (y + 1) % 3 /\\ x' = x>>_(x = 1)\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    assert_eq!(doc["verdict"], "deadlock", "{doc}");
    let doc = core_report(
        "OpenBox",
        "---- MODULE OpenBox ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = TRUE /\\ y = 0\nNext == y' = (y + 1) % 3 /\\ x' = x\nSpec == Init /\\ [][Next]_<<x, y>>\nP == [][FALSE]_(x = 1)\n====\n",
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    assert_eq!(doc["verdict"], "success", "{doc}");
}

/// An operator call in a constant definition is evaluated under each reading
/// of an unspecified comparison, not answered with the result it had under
/// the first (#2583). TLC stops with exit 75 on every row.
#[test]
fn a_startup_call_is_evaluated_under_each_reading() {
    let mut wrong = Vec::new();
    for (name, definition, open) in [
        ("Differs", "~Same(0, \"b\")", true),
        ("Equals", "Same(0, \"b\")", true),
        ("Nested", "~Outer(0)", true),
        ("Inside", "\\A k \\in {0, 1} : ~Same(k, \"b\")", true),
        ("Counted", "Cardinality({Pick(0, \"b\"), 1}) = 2", true),
        // Both readings give TRUE.
        ("Either", "Same(0, \"b\") \\/ ~Same(0, \"b\")", false),
        ("Itself", "Same(0, \"b\") = Same(0, \"b\")", false),
    ] {
        let module = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\nCONSTANT C\nVARIABLE x\n\
             Same(a, b) == a = b\nOuter(a) == Same(a, \"b\")\n\
             Pick(a, b) == IF Same(a, b) THEN 1 ELSE 2\nT == {definition}\n\
             Start == x = 0\nStartT == x = 0 /\\ T\nStep == x' = x\nStepT == T /\\ x' = x\n\
             Fine == x = 0\n====\n"
        );
        for (use_, cfg) in [
            (
                "invariant",
                "CONSTANT C = 0\nINIT Start\nNEXT Step\nINVARIANT T\n",
            ),
            (
                "constant",
                "CONSTANT C <- T\nINIT Start\nNEXT Step\nINVARIANT C\n",
            ),
            (
                "init",
                "CONSTANT C = 0\nINIT StartT\nNEXT Step\nINVARIANT Fine\n",
            ),
            (
                "next",
                "CONSTANT C = 0\nINIT Start\nNEXT StepT\nINVARIANT Fine\n",
            ),
        ] {
            let doc = core_report(name, &module, cfg);
            let stopped = doc["message"]
                .as_str()
                .is_some_and(|text| text.contains("unspecified-value"));
            let right = if open {
                doc["verdict"] == "evaluation-error" && stopped
            } else {
                doc["verdict"] == "success" && doc["statistics"]["distinct"] == 1
            };
            if !right {
                wrong.push(format!("core {name} {use_}: {doc}"));
            }
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let (status, row) = symbolic_report(name, &module, cfg, strategy);
                let verdict = row.get("verdict").and_then(Json::as_str);
                let right = match status {
                    Status::Unsupported => true,
                    Status::Success => !open,
                    Status::Violation => open && verdict == Some("evaluation-error"),
                    _ => false,
                };
                if !right {
                    wrong.push(format!("symbolic {name} {use_}: {status:?} {row:?}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
