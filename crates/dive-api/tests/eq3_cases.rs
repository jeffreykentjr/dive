//! Core against the comparison kernel's case table (ADR 0172,
//! `conformance/semantics/eq3-cases.json`), in the default profile. The
//! validator's evaluator runs the same table in `dive-eval`'s `eq3_cases`
//! test.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file_core_opts};

fn outcome(dir: &std::path::Path, i: usize, expr: &str) -> String {
    let file = dir.join(format!("Case{i}.tla"));
    std::fs::write(
        &file,
        format!(
            "---- MODULE Case{i} ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == v = 0 /\\ ({expr})\n====\n"
        ),
    )
    .expect("spec");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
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
        "success" => "TRUE".to_owned(),
        "invariant-violation" => "FALSE".to_owned(),
        "evaluation-error" if message.contains("unspecified-value: ") => {
            "unspecified-value".to_owned()
        }
        "unsupported" => "unsupported".to_owned(),
        other => format!("{other}: {message}"),
    }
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
        let got = outcome(&dir, i, expr);
        if got != want {
            failures.push(format!("{expr}: want {want}, got {got}"));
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
