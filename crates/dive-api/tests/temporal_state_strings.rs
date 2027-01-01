//! A counterexample to a temporal property whose states hold strings that the
//! specification makes in a state, as by `ToString`, is reported with a trace
//! that validates (#3031).
//!
//! Every exit code was run on pinned TLC tlc-2026.10.06.014338, one worker.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::Value;

/// Values of `s` with a string made from `n`: alone, and in each kind of value.
const VALUES: [&str; 7] = [
    "ToString(n)",
    r#""n" \o ToString(n)"#,
    r#"Tail("nx" \o ToString(n))"#,
    r#"{"x", "n" \o ToString(n), a}"#,
    r#"<<n, [k |-> "n" \o ToString(n)], a>>"#,
    r#"[t \in {"n" \o ToString(n), "k"} |-> t]"#,
    r#"[t \in {<<"n" \o ToString(n), 1>>, <<"b", n>>} |-> <<t, {a}>>]"#,
];

const FAIR: &str = r" /\ WF_vars(Next)";

fn module(value: &str, fairness: &str, property: &str) -> String {
    format!(
        r#"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
CONSTANTS a, b
VARIABLES n, s
vars == <<n, s>>
Init == n = 0 /\ s = ""
Next == n < 3 /\ n' = n + 1 /\ s' = ({value})
Spec == Init /\ [][Next]_vars{fairness}
View == <<n, s>>
Swap == Permutations({{a, b}})
P == {property}
====
"#
    )
}

const CONFIG: &str =
    "CONSTANTS a = a\n b = b\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY P\n";

fn check(source: &str, config: &str, workers: usize) -> (i32, Value) {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-state-strings-{}-{}",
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
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    (
        report.exit_code_for(ExitConvention::Tlc).into(),
        report.to_json(),
    )
}

fn validate(source: &str, config: &str, trace: &Value) -> Validation {
    let options = TraceOptions {
        run: Some((0, 0)),
        ..TraceOptions::default()
    };
    let model = SpecModel::from_source("M.tla", source, config, &options).expect("model");
    let doc = TraceDoc::from_json(trace).expect("document");
    model.try_validate(&doc).expect("validation").validation
}

/// The run ends with `exit` and the same valid trace at 1 and 4 workers.
fn reported(source: &str, config: &str, exit: i32) -> Value {
    let mut traces = Vec::new();
    for workers in [1, 4] {
        let (actual, json) = check(source, config, workers);
        let context = format!("{source}\n{config}\n{workers}: {json}");
        assert_eq!(actual, exit, "{context}");
        let word = &json["counterexample"];
        assert_eq!(word["validation"], "valid", "{context}");
        traces.push(word["trace"].clone());
    }
    assert_eq!(traces[0], traces[1], "{source}");
    assert_eq!(validate(source, config, &traces[0]), Validation::Valid);
    traces.swap_remove(0)
}

#[test]
fn a_violation_with_a_string_made_in_a_state_is_reported() {
    for value in VALUES {
        for (fairness, property, exit) in [
            (FAIR, "<>(n = 7)", 13),
            (FAIR, "[]<>(n = 2)", 13),
            (FAIR, "(n = 1) ~> (n = 7)", 13),
            ("", "[](n = 1 => [](n = 1))", 12),
        ] {
            reported(&module(value, fairness, property), CONFIG, exit);
        }
    }
}

/// The property reads the string itself.
#[test]
fn a_property_of_a_string_made_in_a_state_has_its_value() {
    let source = |property: &str| module(r#""n" \o ToString(n)"#, FAIR, property);
    reported(&source(r#"[]<>(s = "n" \o ToString(1))"#), CONFIG, 13);
    let (exit, json) = check(&source(r#"<>[](s = "n" \o ToString(2))"#), CONFIG, 1);
    assert_eq!(exit, 0, "{json}");
}

#[test]
fn a_view_or_a_symmetry_keeps_the_violation() {
    for line in ["VIEW View\n", "SYMMETRY Swap\n"] {
        let source = module(VALUES[3], FAIR, "<>(n = 7)");
        reported(&source, &format!("{CONFIG}{line}"), 13);
    }
}

/// A loop through states with new strings.
#[test]
fn a_loop_with_a_string_made_in_a_state_is_reported() {
    let source = module(r#""n" \o ToString(n)"#, FAIR, "<>(n = 7)")
        .replace("n < 3 /\\ n' = n + 1", "n' = (n + 1) % 3");
    reported(&source, CONFIG, 13);
}

/// An error at a state or on a step that only a later state needs (#2955). TLC
/// exits 255 on the second property because it does not accept its form
/// (D-048).
#[test]
fn an_error_with_a_string_made_in_a_state_is_reported() {
    for value in VALUES {
        for property in [
            "(n = 2) ~> ([k |-> s].kk = 1)",
            r"[]((n = 2) => []<><<[k |-> s].kk = 1>>_vars)",
            r"<>((n = 2 => [k |-> s].kk = 1) /\ n = 7)",
        ] {
            reported(&module(value, FAIR, property), CONFIG, 255);
        }
    }
}

/// A trace with a string that the specification does not make there.
#[test]
fn another_string_in_the_trace_is_refuted() {
    for (fairness, property, exit) in [
        (FAIR, "<>(n = 7)", 13),
        ("", "[](n = 1 => [](n = 1))", 12),
        (FAIR, "(n = 2) ~> ([k |-> s].kk = 1)", 255),
    ] {
        let source = module(r#""n" \o ToString(n)"#, fairness, property);
        let trace = reported(&source, CONFIG, exit);
        for other in ["\"zz\"", "\"n7\"", "{\"model\":\"n1\"}"] {
            let text = trace.to_string();
            assert!(text.contains("\"n1\""), "{text}");
            let forged = serde_json::from_str(&text.replace("\"n1\"", other)).expect("JSON");
            let answer = validate(&source, CONFIG, &forged);
            assert!(
                matches!(answer, Validation::Invalid(_)),
                "{other}: {answer:?}\n{source}"
            );
        }
    }
}
