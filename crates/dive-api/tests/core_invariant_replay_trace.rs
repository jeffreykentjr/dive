//! A successor invariant error whose TLC diagnostic replay decides another
//! class publishes only a word that validates independently (#1781).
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
        "conformance/corpus/invariant-replay-errors/specifications/{name}/{name}.tla"
    ))
}

fn golden(name: &str) -> Value {
    let path = root().join(format!(
        "conformance/golden/tlc-2026.10.06.014338/invariant-replay-errors/specifications/{name}/{name}.cfg.json"
    ));
    serde_json::from_str(&std::fs::read_to_string(path).expect("official golden"))
        .expect("golden JSON")
}

fn model(name: &str, compat_tlc: bool) -> SpecModel {
    let path = source(name);
    SpecModel::load(
        &path,
        &path.with_extension("cfg"),
        &TraceOptions {
            compat_tlc,
            run: Some((0, 0)),
            ..TraceOptions::default()
        },
    )
    .expect("model")
}

/// Check `name`, assert the golden's class, exit and counts, and return the
/// report with its validated invariant error word.
fn checked(name: &str, compat_tlc: bool, workers: usize) -> (Value, TraceDoc) {
    let at = format!("{name}/{compat_tlc}/{workers}");
    let result = golden(name)["result"].clone();
    assert_eq!(result["verdict"], "evaluation-error", "{at}");
    let path = source(name);
    let report = check_file(&CheckRequest {
        file: path.clone(),
        config: Some(path.with_extension("cfg")),
        compat_tlc,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    })
    .expect("check");
    assert_eq!(
        i64::from(report.exit_code_for(ExitConvention::Tlc)),
        result["exit_code"].as_i64().expect("physical exit"),
        "{at}"
    );
    let report = report.to_json();
    assert_eq!(report["verdict"], "evaluation-error", "{at}: {report:#}");
    assert_eq!(report["tlc"]["reported"], 2111, "{at}");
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
    let trace = &report["counterexample"]["trace"];
    assert_eq!(
        trace["ending"]["kind"], "invariant-error",
        "{at}: {trace:#}"
    );
    assert_eq!(trace["ending"]["name"], "Inv", "{at}");
    let word = TraceDoc::from_json(trace).expect("invariant error word");
    assert_eq!(
        model(name, compat_tlc).validate(&word).validation,
        Validation::Valid,
        "{at}"
    );
    (report, word)
}

/// The golden's deciding class: TLC's diagnostic replay meets the tuple
/// error again on a value with a source, `TLC_FINGERPRINT_EXCEPTION`.
const FINGERPRINT: i64 = 2147;

#[test]
fn an_unverified_replay_class_publishes_a_validated_named_word() {
    for name in ["InvReplayTupleIndex", "InvReplaySetState"] {
        let code = golden(name)["result"]["verdict_code"]
            .as_i64()
            .expect("deciding code");
        assert_eq!(code, FINGERPRINT, "{name}");
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let at = format!("{name}/{compat_tlc}/{workers}");
                let (report, _) = checked(name, compat_tlc, workers);
                // Core's replay class is not TLC's here: it stays unverified,
                // and the published word validates independently.
                assert_eq!(report["tlc"]["verified"], false, "{at}: {report:#}");
            }
        }
    }
}
