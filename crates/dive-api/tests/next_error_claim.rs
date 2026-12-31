//! An error of `Next`, or a successor that leaves a variable unassigned, is
//! reported beside every temporal property, for every kind of state value and
//! any number of states: the trace's steps are valid and `Next` raises the
//! error in its last state (#2940).
//!
//! Every exit code was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

const CONSTANTS: &str = "CONSTANTS a = a\n b = b\n P = {a, b}\n";

/// `n` counts up beside a variable that keeps `value`; `bad` is a conjunct of
/// `Next`.
fn module(value: &str, bad: &str, extra: &str) -> String {
    format!(
        r"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
CONSTANTS P, a, b
VARIABLES n, s
vars == <<n, s>>
Init == n = 0 /\ s = {value}
Next == n < 400 /\ n' = n + 1 /\ {bad}
{extra}
====
"
    )
}

fn check(source: &str, config: &str, compat_tlc: bool, workers: usize) -> (i32, Value) {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-next-claim-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    std::fs::write(&file, source).expect("module");
    let cfg = file.with_extension("cfg");
    std::fs::write(&cfg, config).expect("cfg");
    let request = CheckRequest {
        config: Some(cfg),
        file,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    (
        report.exit_code_for(ExitConvention::Tlc).into(),
        report.to_json(),
    )
}

/// The run ends with an error exit and a valid trace of `length` states.
fn reported(source: &str, config: &str, exits: &[i32], length: usize) -> Value {
    let mut trace = Value::Null;
    for workers in [1, 4] {
        let (exit, json) = check(source, config, false, workers);
        let context = format!("{source}\n{config}\n{workers}: {json}");
        assert!(exits.contains(&exit), "exit {exit}: {context}");
        assert!(
            ["evaluation-error", "assertion-failure", "incomplete-state"]
                .contains(&json["verdict"].as_str().expect("verdict")),
            "{context}"
        );
        let word = &json["counterexample"];
        assert_eq!(word["length"], length, "{context}");
        assert_eq!(word["validation"], "valid", "{context}");
        trace = word["trace"].clone();
    }
    trace
}

fn validate(source: &str, config: &str, trace: &Value) -> Validation {
    let model =
        SpecModel::from_source("M.tla", source, config, &TraceOptions::default()).expect("model");
    let doc = TraceDoc::from_json(trace).expect("document");
    model.try_validate(&doc).expect("validation").validation
}

const PROPERTIES: [&str; 5] = [
    "<>(n = 3)",
    "[]<>(n = 3)",
    "(n = 1) ~> (n = 3)",
    "<>(s # {} /\\ n = 3)",
    "[](n < 9) /\\ <>[](n = 3)",
];

fn temporal(property: &str, fair: bool) -> (String, String) {
    let fair = if fair { " /\\ WF_vars(Next)" } else { "" };
    (
        format!("Spec == Init /\\ [][Next]_vars{fair}\nQ == {property}"),
        format!("{CONSTANTS}SPECIFICATION Spec\nPROPERTY Q\nCHECK_DEADLOCK FALSE\n"),
    )
}

#[test]
fn an_error_of_next_is_reported_beside_a_temporal_property() {
    for (i, property) in PROPERTIES.into_iter().enumerate() {
        for at in [0, 1] {
            let (extra, config) = temporal(property, i % 2 == at);
            for bad in [
                "[k |-> 1].kk = 1",
                r"[i \in {1} |-> 1][n + 5] = 1",
                r#""u" + 1 = 2"#,
                r#"Assert(FALSE, "no")"#,
                r"1 \div 0 = 1",
            ] {
                let bad = format!("(n = {at} => {bad}) /\\ s' = s");
                let source = module("{a}", &bad, &extra);
                reported(&source, &config, &[14, 75, 255], at + 1);
            }
        }
    }
}

#[test]
fn a_forgotten_variable_is_reported_beside_a_temporal_property() {
    for (i, property) in PROPERTIES.into_iter().enumerate() {
        for at in [0, 1] {
            let (extra, config) = temporal(property, i % 2 == at);
            let source = module("{a}", &format!("(n = {at} \\/ s' = s)"), &extra);
            let trace = reported(&source, &config, &[75], at + 2);
            let mut forged = trace.clone();
            *forged
                .pointer_mut("/ending/endpoint/assignments/n")
                .expect("the assigned variable") = json!(7);
            assert!(
                matches!(validate(&source, &config, &forged), Validation::Invalid(_)),
                "{forged}"
            );
            let right = module("{a}", "s' = s", &extra);
            assert_ne!(validate(&right, &config, &trace), Validation::Valid);
        }
    }
}

/// `VIEW`, `SYMMETRY`, constraints, properties and a long search do not take
/// part in the claim.
#[test]
fn an_error_of_next_is_reported_in_every_configuration() {
    let safety = format!("{CONSTANTS}INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
    for (extra, more, at) in [
        ("V == n", "VIEW V\n", 1),
        ("V == <<n, s>>", "VIEW V\n", 1),
        ("Sym == Permutations(P)", "SYMMETRY Sym\n", 1),
        ("C == n < 5", "CONSTRAINT C\n", 1),
        ("C == n' > n", "ACTION_CONSTRAINT C\n", 1),
        ("Q == [][n' > n]_vars", "PROPERTY Q\n", 1),
        ("I == n < 500", "INVARIANT I\n", 300),
    ] {
        for value in ["{a}", "[p \\in P |-> {p}]", "<<[k |-> {a}]>>"] {
            let source = module(
                value,
                &format!("(n = {at} => 1 \\div 0 = 1) /\\ s' = s"),
                extra,
            );
            reported(&source, &format!("{safety}{more}"), &[255], at + 1);
        }
    }
}

/// The successors that `Next` generates before the error are no part of the
/// claim either.
#[test]
fn an_error_after_other_successors_is_reported() {
    let config = format!("{CONSTANTS}INIT Init\nNEXT Next\nINVARIANT I\nCHECK_DEADLOCK FALSE\n");
    let source = module(
        "{a}",
        r"(s' = s \/ s' = {} \/ (n = 1 /\ s = {a} /\ s' = {1 \div 0}))",
        "I == n < 500",
    );
    let trace = reported(&source, &config, &[255], 2);
    assert_eq!(trace["version"], 11, "{trace}");
    assert_eq!(trace["ending"]["endpoint"]["stage"], "evaluation-error");
    assert_eq!(trace["ending"]["endpoint"]["place"], "next");
    assert_eq!(validate(&source, &config, &trace), Validation::Valid);
}

#[test]
fn the_claim_is_refuted_where_next_does_not_raise_the_error() {
    let (extra, config) = temporal("<>(n = 3)", true);
    let config = format!("{config}INVARIANT I\n");
    // Another successor comes first, so the order of the search is open.
    let bad = |bad: &str| {
        module(
            "{a}",
            &format!(r"(s' = {{a, b}} \/ ({bad} /\ s' = s))"),
            &format!("{extra}\nI == n < 500"),
        )
    };
    let source = bad(r"(n = 1 => 1 \div 0 = 1)");
    let trace = reported(&source, &config, &[255], 2);
    assert_eq!(trace["version"], 11, "{trace}");
    for (pointer, value) in [
        ("/states/0/values/n", json!(1)),
        ("/states/1/values/n", json!(2)),
        ("/ending/ec", json!("GENERAL")),
        ("/ending/endpoint/source/start", json!(0)),
        ("/ending/endpoint/source/module", json!("Other")),
    ] {
        let mut forged = trace.clone();
        *forged.pointer_mut(pointer).expect("field") = value;
        assert!(
            matches!(validate(&source, &config, &forged), Validation::Invalid(_)),
            "{pointer}: {forged}"
        );
    }
    // The last state is one where `Next` has a value.
    let mut short = trace.clone();
    short["states"].as_array_mut().expect("states").truncate(1);
    short["length"] = json!(1);
    assert!(matches!(
        validate(&source, &config, &short),
        Validation::Invalid(_)
    ));
    // The same path in a model without the error, or with another one there.
    for other in [
        bad(r"(n = 1 => 1 \div 1 = 1)"),
        bad(r"(n = 1 => <<1>>[0] = 1)"),
        bad(r"(n = 2 => 1 \div 0 = 1)"),
    ] {
        assert!(
            matches!(validate(&other, &config, &trace), Validation::Invalid(_)),
            "{other}"
        );
    }
    // The form belongs to its version, and an unknown place is not read.
    for (pointer, value) in [
        ("/version", json!(1)),
        ("/ending/endpoint/place", json!("elsewhere")),
    ] {
        let mut wrong = trace.clone();
        *wrong.pointer_mut(pointer).expect("field") = value;
        assert!(TraceDoc::from_json(&wrong).is_err(), "{wrong}");
    }
}

/// `--compat=tlc` keeps its named refusal where another error may come first
/// (D-053).
#[test]
fn compat_refuses_an_error_that_a_temporal_error_may_precede() {
    let (extra, config) = temporal(r"<>(n = 1 /\ 1 \div (n - 1) = 1)", false);
    let source = module("{a}", r"(n = 1 => <<1>>[0] = 1) /\ s' = s", &extra);
    let (_, json) = check(&source, &config, true, 1);
    assert_eq!(json["verdict"], "unsupported", "{json}");
    reported(&source, &config, &[75, 255], 2);
}
