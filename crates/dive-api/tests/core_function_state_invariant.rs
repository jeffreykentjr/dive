//! Invariant evaluation errors over function-, sequence-, record- and set-valued
//! states keep their independently proved identity (#1769).
#![allow(clippy::expect_used, reason = "pinned corpus and golden fixtures")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::Value;
use std::path::PathBuf;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn source(name: &str) -> PathBuf {
    root().join(format!(
        "conformance/corpus/function-state-invariant-errors/specifications/{name}/{name}.tla"
    ))
}

fn golden(name: &str) -> Value {
    let path = root().join(format!(
        "conformance/golden/tlc-2026.10.06.014338/function-state-invariant-errors/specifications/{name}/{name}.cfg.json"
    ));
    serde_json::from_str(&std::fs::read_to_string(path).expect("official golden"))
        .expect("golden JSON")
}

fn check(name: &str, compat_tlc: bool, workers: usize) -> dive_api::CheckReport {
    let path = source(name);
    check_file(&CheckRequest {
        file: path.clone(),
        config: Some(path.with_extension("cfg")),
        compat_tlc,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    })
    .expect("check")
}

#[test]
fn bounded_states_report_the_golden_invariant_error_with_a_validated_word() {
    for name in [
        "FcnStateIndex",
        "SeqStateIndex",
        "NestedFcnState",
        "RecordOfFcnState",
        "SetStateIndex",
    ] {
        let golden = golden(name);
        let result = &golden["result"];
        assert_eq!(result["verdict"], "evaluation-error", "{name}");
        assert_eq!(result["error_codes"][0], 2111, "{name}");
        let path = source(name);
        for compat_tlc in [false, true] {
            let model = SpecModel::load(
                &path,
                &path.with_extension("cfg"),
                &TraceOptions {
                    compat_tlc,
                    run: Some((0, 0)),
                    ..TraceOptions::default()
                },
            )
            .expect("model");
            for workers in [1, 4] {
                let at = format!("{name}/{compat_tlc}/{workers}");
                let report = check(name, compat_tlc, workers);
                assert_eq!(
                    i64::from(report.exit_code_for(ExitConvention::Tlc)),
                    result["exit_code"].as_i64().expect("physical exit"),
                    "{at}"
                );
                let report = report.to_json();
                assert_eq!(
                    report["tlc"]["code"], result["verdict_code"],
                    "{at}: {report:#}"
                );
                assert_eq!(report["tlc"]["reported"], 2111, "{at}");
                assert_eq!(report["tlc"]["verified"], true, "{at}");
                let counts = &result["counts"];
                assert_eq!(
                    report["statistics"]["distinct"], counts["distinct_states"],
                    "{at}"
                );
                assert_eq!(report["statistics"]["depth"], counts["depth"], "{at}");
                if workers == 1 {
                    assert_eq!(
                        report["statistics"]["generated"], counts["states_generated"],
                        "{at}"
                    );
                }
                let word = TraceDoc::from_json(&report["counterexample"]["trace"])
                    .expect("invariant error word");
                let (proof, class) = model
                    .invariant_error_class(&word, None)
                    .expect("independent replay");
                assert_eq!(proof.validation, Validation::Valid, "{at}");
                let class = class.expect("certificate");
                assert_eq!(class.reported_code(), 2111, "{at}");
                assert_eq!(
                    i64::from(class.deciding_code()),
                    result["verdict_code"].as_i64().expect("deciding code"),
                    "{at}"
                );
            }
        }
    }
}

#[test]
fn changing_a_stored_set_member_breaks_the_error_word() {
    let name = "SetStateIndex";
    let path = source(name);
    let model = SpecModel::load(&path, &path.with_extension("cfg"), &TraceOptions::default())
        .expect("model");
    let report = check(name, false, 1).to_json();
    let mut word = TraceDoc::from_json(&report["counterexample"]["trace"]).expect("error word");
    // Both sets make CHOOSE fail at x = 2. Only one is unchanged by Next.
    word.states[2].insert("s".into(), serde_json::json!({"set": [0]}));
    let (proof, class) = model
        .invariant_error_class(&word, None)
        .expect("independent replay");
    assert_ne!(proof.validation, Validation::Valid);
    assert!(class.is_none());
}
