//! A violated temporal property is reported when another one cannot be
//! evaluated, in both orders of the configuration, with that error as a note.
//! TLC reports the error there, with exit 255 (D-053).
//!
//! Every TLC exit named here was run on pinned TLC tlc-2026.10.06.014338, jar
//! SHA-256 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d,
//! one worker, seed 0, fp 0.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

const ERROR: &str = "[f |-> n].g = 1";

fn module(fairness: &str, properties: &[(&str, &str)]) -> String {
    let definitions = properties
        .iter()
        .map(|(name, body)| format!("{name} == {body}\n"))
        .collect::<Vec<_>>()
        .concat();
    format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\n\
         Next == n < 3 /\\ n' = n + 1\nView == <<n>>\n\
         Spec == Init /\\ [][Next]_n{fairness}\n{definitions}====\n"
    )
}

fn config(order: &[&str]) -> String {
    let lines = order
        .iter()
        .map(|name| format!("PROPERTY {name}\n"))
        .collect::<Vec<_>>()
        .concat();
    format!("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n{lines}")
}

fn check(source: &str, config: &str, workers: usize, compat_tlc: bool) -> (i32, Value) {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-beside-error-{}-{}",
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

fn validate(source: &str, config: &str, report: &Value) -> Validation {
    let options = TraceOptions {
        run: Some((0, 0)),
        ..TraceOptions::default()
    };
    let model = SpecModel::from_source("M.tla", source, config, &options).expect("model");
    let doc = TraceDoc::from_json(report).expect("document");
    model.try_validate(&doc).expect("validation").validation
}

/// The report with `exit` and a valid trace, the same with 1 and 4 workers.
fn reported(source: &str, config: &str, exit: i32) -> Value {
    let mut all = Vec::new();
    for workers in [1, 4] {
        let (actual, json) = check(source, config, workers, false);
        let at = format!("{source}\n{config}\n{workers}: {json}");
        assert_eq!(actual, exit, "{at}");
        assert_eq!(json["counterexample"]["validation"], "valid", "{at}");
        assert_eq!(validate(source, config, &json), Validation::Valid, "{at}");
        all.push(json);
    }
    for field in ["counterexample", "unevaluated_properties", "properties"] {
        assert_eq!(all[0][field], all[1][field], "{source}\n{config}");
    }
    all.remove(0)
}

/// How many notes of the report start with `start`.
fn notes(json: &Value, start: &str) -> usize {
    let notes = json["notes"].as_array().expect("notes");
    let told = |note: &&Value| note.as_str().is_some_and(|text| text.starts_with(start));
    notes.iter().filter(told).count()
}

/// The report says that `property` has no value on the counterexample, and so
/// does the trace.
fn names_error(json: &Value, property: &str) {
    let open = &json["unevaluated_properties"];
    assert_eq!(open.as_array().map(Vec::len), Some(1), "{json}");
    assert_eq!(open[0]["property"], property, "{json}");
    let place = open[0]["cause"]["location"].as_str().unwrap_or_default();
    assert!(place.ends_with(" of module M"), "{json}");
    let start =
        format!("The temporal property {property} cannot be evaluated on this behavior, at ");
    assert_eq!(notes(json, &start), 1, "{json}");
    let trace = &json["counterexample"]["trace"];
    assert_eq!(trace["unevaluated"], json!([property]), "{json}");
}

/// TLC ends each of these with exit 255 in both orders, and so does dive. When
/// the violated property comes first, a note names it.
#[test]
fn an_error_is_reported_beside_a_violation_in_both_orders() {
    let index = "[]<>(n = 0 => <<1>>[n + 7] = 1)";
    let leads = format!("(n = 2) ~> ({ERROR})");
    let step = format!("[]<><<{ERROR}>>_n");
    for (fairness, violated, error, length) in [
        (" /\\ WF_n(Next)", "<>(n = 9)", index, 1),
        (" /\\ WF_n(Next)", "<>(n = 7)", &leads, 3),
        (" /\\ WF_n(Next)", "(n = 1) ~> (n = 7)", &step, 2),
    ] {
        let source = module(fairness, &[("P", violated), ("Q", error)]);
        let first = reported(&source, &config(&["Q", "P"]), 255);
        let second = reported(&source, &config(&["P", "Q"]), 255);
        for field in ["counterexample", "message", "error_site", "tlc"] {
            assert_eq!(first[field], second[field], "{source}");
        }
        assert_eq!(second["counterexample"]["length"], length, "{second}");
        let note = "The temporal property P is violated too.";
        assert_eq!((notes(&first, note), notes(&second, note)), (0, 1));
        // `--compat=tlc` refuses the error, as without `P`.
        for order in [["P", "Q"], ["Q", "P"]] {
            let (exit, json) = check(&source, &config(&order), 1, true);
            assert_eq!(exit, 3, "{json}");
        }
    }
}

/// The behavior that violates `P` stays at `n = 0`. It has no value for a part
/// of `Q`, but `Q` needs that part only on one that reaches `n = 2`.
#[test]
fn an_error_that_another_behavior_shows_is_reported() {
    let source = module(
        "",
        &[("P", "<>(n = 7)"), ("Q", &format!("(n = 2) ~> ({ERROR})"))],
    );
    let first = reported(&source, &config(&["Q", "P"]), 255);
    let second = reported(&source, &config(&["P", "Q"]), 255);
    for field in ["counterexample", "message", "error_site"] {
        assert_eq!(first[field], second[field], "{source}");
    }
    assert_eq!(second["counterexample"]["length"], 3, "{second}");
    let note = "The temporal property P is violated too.";
    assert_eq!(notes(&second, note), 1, "{second}");
}

/// No behavior has `n = 9`, so no property needs the part that fails, and the
/// error has no trace that shows it. The violation that is found stays. TLC
/// exits 255.
#[test]
fn a_violation_stays_beside_an_error_that_cannot_be_confirmed() {
    let source = module(
        " /\\ WF_n(Next)",
        &[("P", "<>(n = 7)"), ("Q", &format!("(n = 9) ~> ({ERROR})"))],
    );
    let config = config(&["P", "Q"]);
    let json = reported(&source, &config, 13);
    assert_eq!(json["properties"], json!(["P"]), "{json}");
    names_error(&json, "Q");

    // Without the list, the trace claims that `Q` holds on it, which is so
    // whatever the part of `Q` is. It is not so for the other claims.
    let mut silent = json["counterexample"]["trace"].clone();
    silent["version"] = json!(1);
    silent.as_object_mut().expect("trace").remove("unevaluated");
    assert_eq!(validate(&source, &config, &silent), Validation::Valid);
    let mut wrong = silent.clone();
    wrong["properties"] = json!(["P", "Q"]);
    assert!(matches!(
        validate(&source, &config, &wrong),
        Validation::Invalid(_)
    ));
    for (right, left_out) in [
        (format!("(n = 0) ~> ({ERROR})"), true),
        ("<>(n = 9)".into(), false),
    ] {
        let source = module(" /\\ WF_n(Next)", &[("P", "<>(n = 7)"), ("Q", &right)]);
        let verdict = validate(&source, &config, &silent);
        if left_out {
            assert!(matches!(verdict, Validation::Unsupported(_)), "{verdict:?}");
        } else {
            assert!(matches!(verdict, Validation::Invalid(_)), "{verdict:?}");
        }
    }
}

/// Every property that is false on the behavior is named.
#[test]
fn the_violated_properties_are_complete_beside_an_error() {
    for (error, exit) in [("(n = 2)", 255), ("(n = 9)", 13)] {
        let source = module(
            " /\\ WF_n(Next)",
            &[
                ("P", "<>(n = 7)"),
                ("Q", &format!("{error} ~> ({ERROR})")),
                ("R", "[]<>(n = 1)"),
                ("T", "<>(n = 3)"),
            ],
        );
        let json = reported(&source, &config(&["P", "Q", "R", "T"]), exit);
        if exit == 13 {
            assert_eq!(json["properties"], json!(["P", "R"]), "{json}");
            names_error(&json, "Q");
        } else {
            let note = "The temporal properties P, R are violated too.";
            assert_eq!(notes(&json, note), 1, "{json}");
        }
    }
}

/// The behavior that violates `P` stays at `n = 0`, where `Q` has a value.
#[test]
fn an_error_on_another_behavior_does_not_replace_the_violation() {
    let source = module(
        "",
        &[
            ("P", "<>(n = 7)"),
            ("Q", &format!("[]<>(n = 2 => {ERROR})")),
        ],
    );
    let json = reported(&source, &config(&["P", "Q"]), 13);
    assert!(json["unevaluated_properties"].is_null(), "{json}");
    reported(&source, &config(&["Q", "P"]), 255);
}

/// Nothing is violated, so the error is all there is to report.
#[test]
fn an_error_beside_a_property_that_holds_is_the_result() {
    let source = module(
        " /\\ WF_n(Next)",
        &[("P", "<>(n = 3)"), ("Q", &format!("(n = 2) ~> ({ERROR})"))],
    );
    for order in [["P", "Q"], ["Q", "P"]] {
        let json = reported(&source, &config(&order), 255);
        assert_eq!(notes(&json, "The temporal propert"), 0, "{json}");
    }
}

/// The behavior of a violation under a `VIEW` shows the error too.
#[test]
fn an_error_under_a_view_is_reported_beside_a_violation() {
    let source = module(
        " /\\ WF_n(Next)",
        &[("P", "<>(n = 7)"), ("Q", &format!("(n = 2) ~> ({ERROR})"))],
    );
    let config = format!("{}VIEW View\n", config(&["P", "Q"]));
    let json = reported(&source, &config, 255);
    let note = "The temporal property P is violated too.";
    assert_eq!(notes(&json, note), 1, "{json}");
}

/// `Next` is never enabled, so the behavior only stutters, where `[A]_v` is TRUE
/// whatever `A` is. TLC exits 13 on every one.
#[test]
fn an_action_property_without_a_value_on_a_stuttering_step() {
    let source = |next: &str, property: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\nNext == {next}\n\
             Spec == Init /\\ [][Next]_n\nBox(c, v) == [][c]_v\nP == {property}\n\
             Q == [](n = 0 => <>(n = 1))\n====\n"
        )
    };
    for property in [
        "[][1 \\div n' < 9]_n",
        "[][1 \\div n < 9]_<<n>>",
        "[][[f |-> n].g = 1]_n",
        "[][TRUE]_n /\\ [][1 \\div n' < 9]_n",
        "\\A i \\in {1, 2} : [][i > 0 /\\ 1 \\div n' < 9]_n",
        "LET B == 1 \\div n' < 9 IN [][B]_n",
        "Box(1 \\div n' < 9, n)",
        "[][1 \\div n' < 9]_(1 \\div n)",
    ] {
        for order in [["P", "Q"], ["Q", "P"]] {
            let source = source("n = 1 /\\ n' = 0", property);
            let json = reported(&source, &config(&order), 13);
            assert_eq!(json["property"], "Q", "{property}: {json}");
            assert_eq!(check(&source, &config(&order), 1, true).0, 13, "{property}");
        }
        // A step that changes `n` needs the value. TLC exits 255.
        let back = source("n' = 1 - n", property);
        let (exit, json) = check(&back, &config(&["P", "Q"]), 1, false);
        assert!(
            exit != 0 && exit != 4 && exit != 13,
            "{property}: {exit} {json}"
        );
    }
}
