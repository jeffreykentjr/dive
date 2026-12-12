//! The harness, not the document, decides which search produced a word.
#![allow(clippy::expect_used, reason = "fixed test sources")]

use super::{validate_counterexample, validate_simulated_counterexample};
use crate::tlc::result::OracleResult;
use dive_api::trace::{Ending, SpecModel, TraceDoc, TraceOptions};
use serde_json::json;

/// TLC proves `Inv`: `x = 7` is discovered at level 2. The word
/// `0, 1, 0, 7` reaches it at position 4, so it violates `Inv` only if its
/// levels are read as positions.
const SOURCE: &str = "---- MODULE Forged ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x \\/ (x = 0 /\\ x' = 7)\nInv == x # 7 \\/ TLCGet(\"level\") # 4\n====\n";

fn model() -> SpecModel {
    SpecModel::from_source(
        "Forged.tla",
        SOURCE,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &TraceOptions {
            run: Some((0, 0)),
            ..TraceOptions::default()
        },
    )
    .expect("model")
}

fn claimed(simulation: bool) -> OracleResult {
    let mut doc = TraceDoc::behavior([0, 1, 0, 7].iter().map(|x| json!({ "x": x })).collect())
        .expect("word")
        .with_ending(Ending::Invariant("Inv".into()));
    if simulation {
        doc = doc.with_simulation();
    }
    serde_json::from_value(json!({
        "verdict": "safety-violation",
        "verdict_code": 2110,
        "error_class": "TLC_INVARIANT_VIOLATED_BEHAVIOR",
        "exit_code": 12,
        "exit_status": "VIOLATION_SAFETY",
        "violated_property": "Inv",
        "counts": {"distinct_states": null, "states_generated": null,
                   "states_left_on_queue": null, "depth": null},
        "fingerprint_collision": null,
        "trace": {"length": 4, "ending": {"kind": "finite"}, "json": doc.to_json(), "steps": null},
        "error_codes": [2110, 2121],
        "warning_codes": [],
        "unresolved_modules": [],
        "note": null
    }))
    .expect("result")
}

#[test]
fn a_model_check_word_cannot_claim_simulation_levels() {
    let model = model();
    let forged = claimed(true);
    let proof = validate_counterexample(&model, &forged, &forged);
    assert!(proof.refuted && !proof.validated, "{proof:?}");
    // Read as a breadth-first counterexample, the word is invalid too.
    let plain = claimed(false);
    let proof = validate_counterexample(&model, &plain, &plain);
    assert!(!proof.validated, "{proof:?}");
}

#[test]
fn a_requested_simulation_reads_positions_and_requires_the_claim() {
    let model = model();
    let sampled = claimed(true);
    let proof = validate_simulated_counterexample(&model, &sampled, &sampled);
    assert!(proof.validated, "{proof:?}");
    let unclaimed = claimed(false);
    let proof = validate_simulated_counterexample(&model, &unclaimed, &unclaimed);
    assert!(proof.refuted && !proof.validated, "{proof:?}");
}
