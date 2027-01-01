//! An error of a part of a temporal property or a fairness condition is
//! reported with a trace that validates: the trace's steps are valid, the part
//! raises the error in the last state or on the last step, and a property
//! needs its value there (#2940).
//!
//! Every exit code was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0. TLC gives some of these errors another
//! evaluation-error exit (D-061).
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

const CONFIG: &str =
    "CONSTANTS a = a\n b = b\n P = {a, b}\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY Q\n";

/// The place, the fairness condition, the property, and the length of the
/// trace to the error, which `n = 2` raises.
const PARTS: [(&str, &str, &str, usize); 9] = [
    ("temporal-state", "WF_vars(Next)", r"<>(@ /\ n = 3)", 3),
    ("temporal-state", "WF_vars(Next)", r"[]<>(@ /\ n = 5)", 3),
    (
        "temporal-state",
        "WF_vars(Next)",
        r"(n = 1) ~> (@ /\ n = 3)",
        3,
    ),
    (
        "temporal-state",
        "WF_vars(Next)",
        r"(@ /\ n = 2) ~> (n = 3)",
        3,
    ),
    (
        "temporal-state",
        "WF_vars(Next)",
        r"\A p \in P : <>(@ /\ n = 3 /\ p \in P)",
        3,
    ),
    ("temporal-state", r"WF_vars(@ /\ Next)", "<>(n = 5)", 3),
    (
        "temporal-state",
        r"SF_vars(@ /\ Next)",
        "(n = 1) ~> (n = 5)",
        3,
    ),
    (
        "temporal-step",
        "WF_vars(Next)",
        r"[]<><<@ /\ n > 9>>_vars",
        4,
    ),
    (
        "temporal-step",
        "WF_vars(Next)",
        r"<>[][@ /\ n > 9]_vars",
        4,
    ),
];

const ERRORS: [&str; 6] = [
    "[k |-> n].kk = 1",
    r"[i \in {1} |-> i][n + 5] = 1",
    r#""u" + n = 2"#,
    r#"Assert(n > 9, "no")"#,
    r"1 \div (n - 2) = 1",
    "Head(<<>>) = n",
];
const ERROR: &str = "[k |-> n].kk = 1";

fn module(value: &str, fairness: &str, property: &str) -> String {
    format!(
        r"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
CONSTANTS P, a, b
VARIABLES n, s
vars == <<n, s>>
Init == n = 0 /\ s = {value}
Next == n < 5 /\ n' = n + 1 /\ s' = s
Spec == Init /\ [][Next]_vars /\ {fairness}
Q == {property}
====
"
    )
}

fn placed(part: usize, value: &str, error: &str) -> (String, usize) {
    let (_, fairness, property, length) = PARTS[part];
    let bad = format!("(n = 2 => {error})");
    (
        module(
            value,
            &fairness.replace('@', &bad),
            &property.replace('@', &bad),
        ),
        length,
    )
}

fn check(source: &str, config: &str, workers: usize, compat_tlc: bool) -> (i32, Value) {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-temporal-claim-{}-{}",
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
fn reported(source: &str, config: &str, length: usize) -> Value {
    let mut trace = Value::Null;
    for workers in [1, 4] {
        let (exit, json) = check(source, config, workers, false);
        let context = format!("{source}\n{config}\n{workers}: {json}");
        assert!([14, 75, 76, 255].contains(&exit), "exit {exit}: {context}");
        let word = &json["counterexample"];
        assert_eq!(word["length"], length, "{context}");
        assert_eq!(word["validation"], "valid", "{context}");
        let place = json["cause"]["location"].as_str().unwrap_or_default();
        assert!(place.ends_with(" of module M"), "{context}");
        assert!(json["cause"]["code"].is_u64(), "{context}");
        trace = word["trace"].clone();
    }
    assert_eq!(validate(source, config, &trace), Validation::Valid);
    trace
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

#[test]
fn an_error_of_a_temporal_part_is_reported_with_a_valid_trace() {
    for (part, (place, ..)) in PARTS.into_iter().enumerate() {
        for (i, error) in ERRORS.into_iter().enumerate() {
            let value = ["0", "{a}", r"[p \in P |-> {p}]"][i % 3];
            let (source, length) = placed(part, value, error);
            let trace = reported(&source, CONFIG, length);
            assert_eq!(trace["ending"]["endpoint"]["place"], place, "{source}");
        }
    }
}

#[test]
fn an_error_of_a_temporal_part_is_reported_beside_other_settings() {
    for part in [0, 2, 5, 7] {
        for (extra, more) in [
            ("I == n < 9", "INVARIANT I\n"),
            ("I == [][n' > n]_vars", "PROPERTY I\n"),
            ("I == <>(n = 4)", "PROPERTY I\n"),
            ("I == Permutations(P)", "SYMMETRY I\n"),
            ("I == n < 5", "CONSTRAINT I\n"),
        ] {
            let (source, length) = placed(part, "{a}", ERROR);
            let source = source.replace("\n====", &format!("\n{extra}\n===="));
            reported(&source, &format!("{CONFIG}{more}"), length);
        }
    }
}

/// `<<A>>_v` is false on a step that changes nothing, without a value of `A`,
/// so the property is violated, as in TLC.
#[test]
fn an_action_that_fails_on_a_stuttering_step_is_no_error() {
    let source = module(
        "0",
        "WF_vars(Next)",
        &format!(r"[]<><<(n = 5 => {ERROR}) /\ n > 9>>_vars"),
    )
    .replace("n < 5", "n < 6")
    .replace("n' = n + 1", "n' = (IF n = 5 THEN 5 ELSE n + 1)");
    for workers in [1, 4] {
        let (exit, json) = check(&source, CONFIG, workers, false);
        assert_eq!(exit, 13, "{json}");
        assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
    }
}

#[test]
fn a_long_path_to_the_error_is_reported() {
    let source = module(
        "{a}",
        "WF_vars(Next)",
        &format!(r"<>((n = 3000 => {ERROR}) /\ n = 4000)"),
    )
    .replace("n < 5", "n < 5000");
    reported(&source, CONFIG, 3001);
}

/// The state after the step leaves the property open.
#[test]
fn an_error_of_a_step_before_the_deciding_state_is_reported() {
    let property = format!(r"<>(n = 4) \/ []<><<(n = 2 => {ERROR}) /\ n > 9>>_vars");
    reported(&module("{a}", "WF_vars(Next)", &property), CONFIG, 4);
}

/// The part fails in every state, first where no property needs it.
#[test]
fn an_error_that_matters_only_in_a_later_state_is_reported() {
    for (property, length) in [
        ("(n = 1) ~> (@)", 2),
        (r"[]((n = 4) => <>(@))", 5),
        (r"[]((n = 2) => []<><<@>>_vars)", 4),
        (r"\A i \in {9, 3} : (n = i) ~> (@)", 4),
        // Another part than the one that fails first.
        (r"((n = 9) ~> (@)) /\ ((n = 2) ~> (Head(<<>>) = n))", 3),
    ] {
        let source = module("{a}", "WF_vars(Next)", &property.replace('@', ERROR));
        reported(&source, CONFIG, length);
    }
}

/// The state and the path to it do not depend on the number of workers.
#[test]
fn a_later_error_has_one_trace_at_every_worker_count() {
    let source = module(
        "{a}",
        "WF_vars(Next)",
        &format!("(n = 1 /\\ s = {{b}}) ~> ({ERROR})"),
    )
    .replace(
        "n' = n + 1 /\\ s' = s",
        "n' \\in {n, n + 1} /\\ s' \\in {{a}, {b}, {a, b}}",
    );
    let trace = |workers| {
        let (_, json) = check(&source, CONFIG, workers, false);
        let word = &json["counterexample"];
        assert_eq!(word["validation"], "valid", "{json}");
        assert_eq!(word["length"], 2, "{json}");
        word["trace"].clone()
    };
    let one = trace(1);
    for workers in [2, 4, 8] {
        assert_eq!(trace(workers), one, "{workers} workers");
    }
}

/// The search for such a state is bounded.
#[test]
fn a_long_search_for_a_state_that_needs_the_part_is_refused_by_name() {
    let source = module("{a}", "WF_vars(Next)", &format!("(n = 3000) ~> ({ERROR})"))
        .replace("n < 5", "n < 3000");
    for workers in [1, 4] {
        let (exit, json) = check(&source, CONFIG, workers, false);
        assert_eq!(exit, 3, "{json}");
        assert!(json.to_string().contains("no property needs it"), "{json}");
        assert!(json["counterexample"].is_null(), "{json}");
    }
}

/// Counts subsets of `1..k`: many steps of a loop for one value.
fn costly(k: usize) -> String {
    format!(r"Cardinality({{t \in SUBSET (1..{k}) : Cardinality(t) = n}}) >= 0 /\ {ERROR}")
}

/// A costly part is evaluated once in each state of the paths, and what it
/// costs counts toward the bound.
#[test]
fn a_costly_part_is_evaluated_once_in_each_state() {
    let last = |n: usize, part: &str| {
        module("{a}", "WF_vars(Next)", &format!("(n = {n}) ~> ({part})"))
            .replace("n < 5", &format!("n < {n}"))
            .replace("Sequences, TLC", "Sequences, FiniteSets, TLC")
    };
    reported(&last(60, &costly(9)), CONFIG, 61);
    for workers in [1, 4] {
        let (exit, json) = check(&last(400, &costly(13)), CONFIG, workers, false);
        assert_eq!(exit, 3, "{json}");
        assert!(json.to_string().contains("passed 1000000 steps"), "{json}");
        assert!(json["counterexample"].is_null(), "{json}");
    }
}

/// One state with many successors, each on a step where the part fails.
#[test]
fn a_step_part_is_tried_on_every_step_of_a_wide_state() {
    let wide = |property: &str| {
        module("{a}", "WF_vars(Next)", &property.replace('@', ERROR))
            .replace("n' = n + 1", "n = 0 /\\ n' \\in 1..20000")
    };
    let (exit, json) = check(&wide(r"(n = 0 - 1) ~> []<><<@>>_vars"), CONFIG, 1, false);
    assert_eq!(exit, 3, "{json}");
    assert!(!json.to_string().contains("steps of evaluation"), "{json}");
    assert!(json["counterexample"].is_null(), "{json}");
}

/// A part that no property needs is not an error of the property.
#[test]
fn an_error_of_a_part_that_no_property_needs_is_not_reported() {
    for property in [
        r"(n = 9) => <>((n = 2 => @) /\ n = 3)",
        "(n = 9) ~> (@)",
        r"(n = 0) \/ <>((n = 2 => @) /\ n = 3)",
        r"<>(n = 1) \/ <>((n = 2 => @) /\ n = 3)",
        // The state the step leads to makes the property true.
        r"<>(n = 3) \/ []<><<(n = 2 => @) /\ n > 9>>_vars",
        r"<>(n = 3) \/ <>[][(n = 2 => @) /\ n > 9]_vars",
    ] {
        let source = module("{a}", "WF_vars(Next)", &property.replace('@', ERROR));
        for workers in [1, 4] {
            let (exit, json) = check(&source, CONFIG, workers, false);
            assert!([0, 3].contains(&exit), "exit {exit}: {source}\n{json}");
            assert!(json["counterexample"].is_null(), "{json}");
        }
    }
}

#[test]
fn compat_keeps_the_refusal() {
    for part in [0, 5, 7] {
        let (source, _) = placed(part, "{a}", ERROR);
        let (exit, json) = check(&source, CONFIG, 1, true);
        assert_eq!(exit, 3, "{source}\n{json}");
    }
}

/// TLC evaluates a constant part before the initial states.
#[test]
fn a_constant_part_without_a_value_is_an_error_without_a_trace() {
    let property = r"<>((LET z == [k |-> 1].kk = 1 IN n = 2 => z) /\ n = 3)";
    let source = module("{a}", "WF_vars(Next)", property);
    let (exit, json) = check(&source, CONFIG, 1, false);
    assert!([255].contains(&exit), "exit {exit}: {json}");
    assert!(json["counterexample"].is_null(), "{json}");
}

#[test]
fn the_claim_is_refuted_where_the_part_does_not_raise_the_error() {
    for part in [0, 2, 3, 5, 7, 8] {
        let (source, length) = placed(part, "{a}", ERROR);
        let trace = reported(&source, CONFIG, length);
        let refuted = |source: &str, trace: &Value| {
            let answer = validate(source, CONFIG, trace);
            assert!(
                matches!(answer, Validation::Invalid(_)),
                "{part}: {answer:?}\n{source}\n{trace}"
            );
        };
        for (pointer, value) in [
            ("/states/0/values/n", json!(4)),
            ("/ending/ec", json!("TLC_MODULE_DIVISION_BY_ZERO")),
            ("/ending/endpoint/source/start", json!(0)),
            ("/ending/endpoint/source/module", json!("Other")),
        ] {
            let mut forged = trace.clone();
            *forged.pointer_mut(pointer).expect("field") = value;
            refuted(&source, &forged);
        }
        for other in [
            "next",
            "constraint",
            "action-constraint",
            "action-property",
            "view",
            "temporal-state",
            "temporal-step",
        ] {
            if other != PARTS[part].0 {
                let mut forged = trace.clone();
                forged["ending"]["endpoint"]["place"] = json!(other);
                refuted(&source, &forged);
            }
        }
        // The same path where the part has a value, and one that ends before
        // the error.
        refuted(&source.replace(".kk", ".k"), &trace);
        refuted(&source.replace("n = 2 =>", "n = 7 =>"), &trace);
        let mut short = trace.clone();
        short["states"].as_array_mut().expect("states").pop();
        refuted(&source, &short);
    }
}

/// The validator decides on its own whether a property needs the part.
#[test]
fn the_claim_is_refuted_where_no_property_needs_the_part() {
    let needed = [vec!["(n = 0) =>", r"(n = 9) \/"], vec![r"<>(n = 4) \/"]];
    let decided = [
        vec!["(n = 9) =>", r"(n = 0) \/", r"<>(n = 1) \/"],
        vec!["(n = 9) =>", r"<>(n = 2) \/", r"<>(n = 3) \/"],
    ];
    for (i, part) in [0, 7].into_iter().enumerate() {
        let (source, length) = placed(part, "{a}", ERROR);
        let trace = reported(&source, CONFIG, length);
        let behind = |guard: &str| {
            let source = source.replace("Q == ", &format!("Q == {guard} "));
            // The error's own position moves with the text before it.
            let start = source.find("[k |-> n].kk").expect("the error's source");
            let mut trace = trace.clone();
            trace["ending"]["endpoint"]["source"]["start"] = json!(start);
            trace["ending"]["endpoint"]["source"]["end"] = json!(start + "[k |-> n].kk".len());
            validate(&source, CONFIG, &trace)
        };
        for guard in &needed[i] {
            assert_eq!(behind(guard), Validation::Valid, "{part}: {guard}");
        }
        for guard in &decided[i] {
            let answer = behind(guard);
            assert!(
                matches!(answer, Validation::Invalid(_)),
                "{part}: {guard}: {answer:?}"
            );
        }
    }
}
