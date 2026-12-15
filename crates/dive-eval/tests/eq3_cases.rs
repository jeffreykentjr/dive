//! The validator's evaluator against the comparison kernel's case table
//! (ADR 0172, `conformance/semantics/eq3-cases.json`), in the default
//! profile. Core runs the same table in `dive-api`'s `eq3_cases` test.

#![allow(clippy::expect_used, clippy::panic, reason = "test code")]

mod harness;

use std::sync::Arc;

use dive_eval::{AssumptionOutcome, ErrorClass, Evaluator, Options};

fn outcome(expr: &str) -> String {
    let src = format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\nv == 0\nASSUME {expr}\n====\n"
    );
    let analysis = dive_sema::analyze_source("M.tla", &src, &dive_sema::Options::default());
    assert!(analysis.accepted(), "front end rejects:\n{src}");
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lowers"));
    let loaded = harness::Loaded {
        ir,
        root_text: src.clone(),
    };
    let opts = Options::dive();
    let model = harness::bind(&loaded, None, opts).expect("binds");
    let ev = Evaluator::new(model, opts).expect("valid evaluator context");
    match ev.check_assumptions(|_| false) {
        AssumptionOutcome::AllTrue => "TRUE".to_owned(),
        AssumptionOutcome::False { .. } => "FALSE".to_owned(),
        AssumptionOutcome::Error { error, .. } => match error.class() {
            ErrorClass::Eval if error.message().starts_with("unspecified-value: ") => {
                "unspecified-value".to_owned()
            }
            ErrorClass::Unsupported => "unsupported".to_owned(),
            other => format!("{other:?}: {}", error.message()),
        },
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
        let got = outcome(expr);
        if got != want {
            failures.push(format!("{expr}: want {want}, got {got}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The outcome of a model's initial states in the default profile: their
/// number, or the `unspecified-value` error.
fn initial(init: &str) -> String {
    let src = format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE v\nInit == {init}\n====\n"
    );
    let dir = std::env::temp_dir().join(format!(
        "dive-eq3-store-{}-{}",
        std::process::id(),
        src.len()
    ));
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
