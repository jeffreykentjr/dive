//! A temporal property that is violated whatever the value of a part that
//! cannot be evaluated is reported as violated, with a note on that part.
//!
//! Every TLC exit named here was run on pinned TLC tlc-2026.10.06.014338, jar
//! SHA-256 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d,
//! one worker, seed 0, fp 0.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::Value;

const STAY: &str = "n' = n";
const FLIP: &str = "n' = 1 - n";
const CONFIG: &str = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY P\n";

fn module(next: &str, properties: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\nNext == {next}\n\
         Spec == Init /\\ [][Next]_n\n{properties}\n====\n"
    )
}

fn check(source: &str, config: &str, workers: usize, compat_tlc: bool) -> (i32, Value) {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-whatever-part-{}-{}",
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

fn validate(source: &str, config: &str, trace: &Value) -> Validation {
    let options = TraceOptions {
        run: Some((0, 0)),
        ..TraceOptions::default()
    };
    let model = SpecModel::from_source("M.tla", source, config, &options).expect("model");
    let doc = TraceDoc::from_json(trace).expect("document");
    model.try_validate(&doc).expect("validation").validation
}

/// The report with `exit`, the same with 1 and 4 workers, and a valid trace
/// when there is one.
fn reported(source: &str, config: &str, exit: i32) -> Value {
    let (actual, json) = check(source, config, 1, false);
    assert_eq!(actual, exit, "{source}: {json}");
    let (actual, other) = check(source, config, 4, false);
    assert_eq!(actual, exit, "{source}: {other}");
    assert_eq!(json["counterexample"], other["counterexample"], "{source}");
    assert_eq!(json["notes"], other["notes"], "{source}");
    if exit != 0 && exit != 3 {
        assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
        assert_eq!(validate(source, config, &json), Validation::Valid, "{json}");
    }
    json
}

/// Whether a note says that the violation does not depend on the part.
fn noted(json: &Value) -> bool {
    let notes = json["notes"].as_array().expect("notes");
    notes.iter().filter_map(Value::as_str).any(|note| {
        note.starts_with("A part of the temporal property P cannot be evaluated, at line ")
            && note.ends_with("The behavior violates P whatever the value of that part.")
    })
}

/// TLC reads `[]<>A \/ []<>B` as `[]<>(A \/ B)`, from the left, and exits 13.
#[test]
fn a_recurring_part_is_not_read_where_an_earlier_one_is_true() {
    for next in [STAY, FLIP] {
        let source = module(next, "P == ~([]<>(n = 0) \\/ []<>(1 \\div n = 0))");
        let json = reported(&source, CONFIG, 13);
        assert!(!noted(&json), "{json}");
        assert_eq!(check(&source, CONFIG, 1, true).0, 13);
        // The other order, and the opposite property: TLC exits 255.
        for property in [
            "P == ~([]<>(1 \\div n = 0) \\/ []<>(n = 0))",
            "P == ~([]<>([f |-> n].g = 1) \\/ []<>(n = 0))",
        ] {
            reported(&module(next, property), CONFIG, 255);
        }
    }
    let opposite = "P == []<>(n = 0) \\/ []<>(1 \\div n = 0)";
    reported(&module(STAY, opposite), CONFIG, 255);
    reported(&module(FLIP, opposite), CONFIG, 255);
    // The part is read where the earlier one is false. TLC exits 255.
    let source = module(FLIP, "P == ~([]<>(n = 0) \\/ []<>([f |-> n].g = 1))");
    reported(&source, CONFIG, 255);
}

/// The part is in the action of a fairness condition. TLC exits 13.
#[test]
fn fairness_of_an_action_without_a_value() {
    let flip = "n < 2 /\\ n' = 1 - n";
    let action = "(1 \\div n = 1) /\\ n' = (n + 1) % 3";
    let fair = |source: &str| source.replace("[][Next]_n", "[][Next]_n /\\ WF_n(Next)");
    let source = fair(&module(
        flip,
        &format!("P == ~([]<>(n < 1) \\/ WF_n({action}))"),
    ));
    let json = reported(&source, CONFIG, 13);
    // The same trace does not violate the opposite property.
    let holds = source.replace("P == ~(", "P == (");
    assert!(matches!(
        validate(&holds, CONFIG, &json),
        Validation::Invalid(_)
    ));
    // Without the left side the property depends on the part.
    let open = source.replace("[]<>(n < 1)", "[]<>(n > 1)");
    assert!(matches!(
        validate(&open, CONFIG, &json),
        Validation::Unsupported(_)
    ));
    let fork = "(n = 0 /\\ n' \\in {1, 2}) \\/ (n = 2 /\\ n' = 0)";
    let property =
        format!("P == ~(~[](n = 1) => ([]<>((n < 0) => ~(1 \\div n = 1)) \\/ WF_n({action})))");
    reported(&module(fork, &property), CONFIG, 13);
}

/// The first state refutes the property alone. TLC exits 12.
#[test]
fn a_prefix_that_violates_a_property_whatever_a_part_is() {
    for next in [STAY, FLIP] {
        for part in ["[]<>(1 \\div n = 0)", "<>[](1 \\div n = 0)"] {
            let source = module(next, &format!("P == ~(<>(n = 0) \\/ {part})"));
            let json = reported(&source, CONFIG, 12);
            assert!(noted(&json), "{json}");
            assert_eq!(json["counterexample"]["length"], 1, "{json}");
            assert_eq!(check(&source, CONFIG, 1, true).0, 3);
            // The opposite property holds whatever the part is, which dive
            // does not decide. TLC exits 255.
            let source = module(next, &format!("P == <>(n = 0) \\/ {part}"));
            assert!(!noted(&reported(&source, CONFIG, 3)));
        }
    }
}

/// No behavior has `n = 1`, so the right side does not matter. TLC exits 255.
#[test]
fn a_periodic_violation_whatever_a_part_is() {
    let leads = "((n = 1) ~> (1 \\div n = 0))";
    let source = module(STAY, &format!("P == ~([]<>(n = 0) \\/ {leads})"));
    let json = reported(&source, CONFIG, 13);
    assert!(noted(&json), "{json}");
    let lone = module(STAY, &format!("P == {leads}"));
    assert!(!noted(&reported(&lone, CONFIG, 3)));
    // A trace that claims what depends on the part is not confirmed.
    let claim = &json["counterexample"]["trace"];
    for property in [leads, "<>(1 \\div n = 0)", "[]<>(1 \\div n = 0)"] {
        let source = module(STAY, &format!("P == {property}"));
        assert_ne!(validate(&source, CONFIG, claim), Validation::Valid);
    }
}
