//! The validator's evaluator against the comparison kernel's case table
//! (ADR 0172, `conformance/semantics/eq3-cases.json`), in the default
//! profile. Core runs the same table in `dive-api`'s `eq3_cases` test.

#![allow(clippy::expect_used, clippy::panic, reason = "test code")]

mod harness;

use dive_eval::{AssumptionOutcome, ErrorClass, Evaluator, Options};

/// The instances a case's expression names (`G!` for Graphs, `UG!` for
/// `UndirectedGraphs`), as module definitions.
fn instances(expr: &str) -> String {
    let mut out = String::new();
    if expr.contains("UG!") {
        out.push_str("UG == INSTANCE UndirectedGraphs\n");
    }
    if expr.replace("UG!", "").contains("G!") {
        out.push_str("G == INSTANCE Graphs\n");
    }
    if expr.contains("SE!") {
        out.push_str("SE == INSTANCE SequencesExt\n");
    }
    if expr.contains("Fn!") {
        out.push_str("Fn == INSTANCE Functions\n");
    }
    if expr.contains("J!") {
        out.push_str("J == INSTANCE Json\n");
    }
    out
}

/// The community modules' directory, for the graph cases.
fn community() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/community-modules")
}

/// Writes `src` as `M.tla` in a fresh directory and loads it.
fn load(tag: &str, src: &str) -> (std::path::PathBuf, harness::Loaded) {
    let dir = std::env::temp_dir().join(format!(
        "dive-eq3-{tag}-{}-{:016x}",
        std::process::id(),
        src.bytes()
            .fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ u64::from(b))
                .wrapping_mul(0x0100_0000_01b3))
    ));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let path = dir.join("M.tla");
    std::fs::write(&path, src).expect("spec");
    let loaded = harness::load(&path, &[community()]).expect("loads");
    (dir, loaded)
}

/// The outcome of `expr` as an `ASSUME` under `opts`: under
/// `Options::tlc()`, TLC's evaluation error is the class `evaluation-error`.
fn outcome(expr: &str, opts: Options) -> String {
    let src = format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\n{}v == 0\nASSUME {expr}\n====\n",
        instances(expr)
    );
    let tag = if opts == Options::dive() {
        "assume"
    } else {
        "assume-tlc"
    };
    let (dir, loaded) = load(tag, &src);
    let model = harness::bind(&loaded, None, opts).expect("binds");
    let ev = Evaluator::new(model, opts).expect("valid evaluator context");
    let result = ev.check_assumptions(|_| false);
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    match result {
        AssumptionOutcome::AllTrue => "TRUE".to_owned(),
        AssumptionOutcome::False { .. } => "FALSE".to_owned(),
        AssumptionOutcome::Error { error, .. } => match error.class() {
            ErrorClass::Eval if error.message().starts_with("unspecified-value: ") => {
                format!("unspecified-value|{}", error.message())
            }
            ErrorClass::Unsupported => format!("unsupported|{}", error.message()),
            _ if opts != Options::dive() => format!("evaluation-error|{}", error.message()),
            other => format!("{other:?}: {}", error.message()),
        },
    }
}

/// The outcome of `expr` as an `Init` (`context` "init") or `Next` ("next")
/// guard of a one-variable model under `opts`: TRUE when the guarded state
/// is generated, FALSE when it is not.
fn guarded(expr: &str, context: &str, opts: Options) -> String {
    let (init, next) = if context == "init" {
        (format!("v = 0 /\\ ({expr})"), "UNCHANGED v".to_owned())
    } else {
        (
            "v = 0".to_owned(),
            format!("v < 1 /\\ ({expr}) /\\ v' = v + 1"),
        )
    };
    let src = format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\nVARIABLE v\n{}Init == {init}\nNext == {next}\n====\n",
        instances(expr)
    );
    let tag = if opts == Options::dive() {
        "guard"
    } else {
        "guard-tlc"
    };
    let (dir, loaded) = load(tag, &src);
    let cfg = dive_config::parse("INIT Init\nNEXT Next\n")
        .into_config()
        .expect("config");
    let bound = harness::model::bind_model(&loaded, &cfg, opts).expect("binds");
    let mut states = Vec::new();
    let result = bound.ev.init_states(&bound.inits, &mut |s| {
        states.push(dive_eval::next::StateVals::from(s.state));
        dive_eval::next::Flow::Continue
    });
    let result = result.map(|_| states.len()).and_then(|n| {
        if context == "init" {
            return Ok(n);
        }
        let mut successors = 0usize;
        for action in &bound.actions {
            for s0 in &states {
                bound.ev.next_states(action, s0, 0, &mut |_| {
                    successors += 1;
                    dive_eval::next::Flow::Continue
                })?;
            }
        }
        Ok(successors)
    });
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    match result {
        Ok(1) => "TRUE".to_owned(),
        Ok(0) => "FALSE".to_owned(),
        Ok(n) => format!("{n} states"),
        Err(e) if e.error.message().starts_with("unspecified-value: ") => {
            format!("unspecified-value|{}", e.error.message())
        }
        Err(e) if e.error.class() == ErrorClass::Unsupported => {
            format!("unsupported|{}", e.error.message())
        }
        Err(e) if opts != Options::dive() => format!("evaluation-error|{}", e.error.message()),
        Err(e) => format!("{:?}: {}", e.error.class(), e.error.message()),
    }
}

#[test]
fn the_validator_follows_the_case_table() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/semantics/eq3-cases.json");
    let table: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(path).expect("case table")).expect("JSON");
    let mut failures = Vec::new();
    for case in table["cases"].as_array().expect("cases") {
        let expr = case["expr"].as_str().expect("expr");
        let want = case["validator_now"]
            .as_str()
            .or_else(|| case["now"].as_str())
            .or_else(|| case["expect"].as_str())
            .expect("expect");
        let context = case["context"].as_str().unwrap_or("inv");
        let run = |opts| match context {
            "init" | "next" => guarded(expr, context, opts),
            _ => outcome(expr, opts),
        };
        let got = run(Options::dive());
        // An outcome may carry its message after `|`.
        let (class, message) = got.split_once('|').unwrap_or((&got, ""));
        if class != want {
            failures.push(format!(
                "{expr} [{context}]: want {want}, got {class}: {message}"
            ));
        }
        // The outcome under `--compat=tlc`, where the row records it.
        if let Some(want) = case["validator_compat"]
            .as_str()
            .or_else(|| case["compat"].as_str())
        {
            let got = run(Options::tlc());
            let (class, message) = got.split_once('|').unwrap_or((&got, ""));
            if class != want {
                failures.push(format!(
                    "{expr} [{context}, --compat=tlc]: want {want}, got {class}: {message}"
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// An expression with an effect beside an open equality is evaluated once or
/// has no value, also where another operand would decide (#2913). Core's tests
/// are `core_effects_once` in `dive-api`.
#[test]
fn an_effect_beside_an_open_equality_has_no_value() {
    for effect in ["TLCSet(1, 1)", "PrintT(1)", "Print(1, TRUE)"] {
        for expr in [
            format!("(1 = TRUE) \\/ {effect}"),
            format!("(1 # TRUE) => {effect}"),
            format!("(IF 1 = TRUE THEN {effect} ELSE FALSE) \\/ TRUE"),
            format!("(Cardinality(IF {effect} THEN {{TRUE, 1}} ELSE {{}}) = 2) \\/ TRUE"),
            format!("\\E y \\in {{1, 2}} : IF y = 1 THEN 1 = TRUE ELSE {effect}"),
        ] {
            for expr in [format!("~({expr})"), expr] {
                let got = outcome(&expr, Options::dive());
                assert!(
                    got.starts_with("unsupported|") || got.starts_with("unspecified-value|"),
                    "{expr}: {got}"
                );
            }
        }
        // The effect happened once before the open operand, whichever reading
        // holds, so another operand decides.
        let expr = format!("(IF {effect} THEN 1 = TRUE ELSE FALSE) \\/ TRUE");
        assert_eq!(outcome(&expr, Options::dive()), "TRUE", "{expr}");
        // What stands before the open operand decides.
        let expr = format!("{effect} \\/ 1 = TRUE");
        assert_eq!(outcome(&expr, Options::dive()), "TRUE", "{expr}");
    }
    let raised = "TLCSet(1, 0) /\\ ((IF TLCSet(1, TLCGet(1) + 1) THEN 1 = TRUE ELSE FALSE) \\/ TRUE) /\\ TLCGet(1) =";
    assert_eq!(outcome(&format!("{raised} 1"), Options::dive()), "TRUE");
    for wrong in [0, 2] {
        let expr = format!("{raised} {wrong}");
        assert_eq!(outcome(&expr, Options::dive()), "FALSE", "{expr}");
    }
    // The set is evaluated once and is not one of the open values.
    let counted = "TLCSet(1, 0) /\\ ({TRUE, 1} \\in (IF TLCSet(1, TLCGet(1) + 1) THEN {} ELSE {})) \\in BOOLEAN /\\ TLCGet(1) =";
    assert_eq!(outcome(&format!("{counted} 1"), Options::dive()), "TRUE");
    assert_eq!(outcome(&format!("{counted} 2"), Options::dive()), "FALSE");
}

/// Numbers the calls of [`initial`]: tests run in parallel in one process,
/// and a per-call number keeps two inputs from sharing a directory.
static CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// The outcome of a model's initial states in the default profile: their
/// number, or the `unspecified-value` error.
fn initial(init: &str) -> String {
    let src = format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE v\nInit == {init}\n====\n"
    );
    let call = CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("dive-eq3-store-{}-{call}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let path = dir.join("M.tla");
    std::fs::write(&path, &src).expect("spec");
    let loaded = harness::load(&path, &[]).expect("loads");
    let cfg = dive_config::parse("INIT Init\nNEXT Init\n")
        .into_config()
        .expect("config");
    let bound = harness::model::bind_model(&loaded, &cfg, Options::dive()).expect("binds");
    let mut states = 0usize;
    let result = bound.ev.init_states(&bound.inits, &mut |_| {
        states += 1;
        dive_eval::next::Flow::Continue
    });
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    match result {
        Ok(_) => format!("{states} states"),
        Err(e) if e.error.message().starts_with("unspecified-value: ") => {
            "unspecified-value".to_owned()
        }
        Err(e) => format!("{:?}: {}", e.error.class(), e.error.message()),
    }
}

/// A record field or function-set domain whose identity TLA+ leaves open
/// stays unbuilt until something needs it; a state that would store one
/// stops with `unspecified-value`.
#[test]
fn a_state_storing_an_undetermined_set_stops() {
    assert_eq!(initial("v = [a |-> {1, TRUE}]"), "unspecified-value");
    assert_eq!(initial("v = <<[a |-> {1, TRUE}]>>"), "unspecified-value");
    assert_eq!(initial("v = [{1, TRUE} -> {0}]"), "unspecified-value");
    assert_eq!(
        initial("v = Cardinality([{1, TRUE} -> {0}]) /\\ TRUE \\in [a |-> {1, TRUE}].a"),
        "1 states"
    );
    assert_eq!(initial("v = [a |-> {1, TRUE}] /\\ FALSE"), "0 states");
}

/// `v \in S` binds the elements of a set whose identity TLA+ leaves open as
/// written (ADR 0172 rule 1); a state that would store such a set stops.
/// Core's `eq3_cases` test checks the same models.
#[test]
fn initial_states_enumerate_undetermined_sets_as_written() {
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
    for (init, want) in cases {
        assert_eq!(initial(init), want, "{init}");
    }
}

/// The outcome of `claim` as an initial predicate over the typed model values
/// `a` and `c`, `b` of another type and the untyped `m`.
fn with_models(claim: &str) -> String {
    let src = format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nCONSTANTS a, b, c, m\nVARIABLE v\nInit == v = 0 /\\ {claim}\nNext == UNCHANGED v\n====\n"
    );
    let (dir, loaded) = load("typed", &src);
    let cfg =
        dive_config::parse("CONSTANTS a = A_1 c = A_2 b = B_1 m = free\nINIT Init\nNEXT Next\n")
            .into_config()
            .expect("config");
    let bound = harness::model::bind_model(&loaded, &cfg, Options::dive()).expect("binds");
    let mut states = 0usize;
    let result = bound.ev.init_states(&bound.inits, &mut |_| {
        states += 1;
        dive_eval::next::Flow::Continue
    });
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    match result {
        Ok(_) => (states == 1).to_string(),
        Err(e) if e.error.message().starts_with("unspecified-value: ") => "open".to_owned(),
        Err(e) => format!("{:?}", e.error.class()),
    }
}

/// A typed model value beside a value outside its type leaves the size of a
/// set open, as `TRUE` beside `1` does (#2806). Core's
/// `core_typed_model_sets` test checks the same.
#[test]
fn a_typed_model_value_leaves_the_size_of_a_mixed_set_open() {
    for other in ["1", "\"A_1\"", "TRUE", "{1}", "<<1>>", "b"] {
        for (claim, want) in [
            ("Cardinality({a, Q}) = 2", "open"),
            ("Cardinality({a} \\cup {Q}) = 2", "open"),
            ("Cardinality({k \\in {a, Q} : TRUE}) = 2", "open"),
            ("{a, Q} = {a}", "Eval"),
            ("a = Q", "Eval"),
            ("a \\in {Q, a}", "true"),
            ("Cardinality({a, Q}) \\in {1, 2}", "true"),
            ("Cardinality({a, Q}) > 2", "false"),
            ("Cardinality({<<a>>, <<Q>>}) = 2", "open"),
            ("Cardinality({<<a, 2>>, <<Q, 3>>}) = 2", "true"),
            ("{b, {TRUE, b}} = {Q}", "false"),
            ("[k \\in {a, Q} |-> 0][Q] = 0", "true"),
        ] {
            let claim = claim.replace('Q', other);
            assert_eq!(with_models(&claim), want, "{claim}");
        }
    }
    for claim in [
        "Cardinality({a, c}) = 2",
        "Cardinality({a, m, c}) = 3",
        "Cardinality({m, 1}) = 2",
    ] {
        assert_eq!(with_models(claim), "true", "{claim}");
    }
}
