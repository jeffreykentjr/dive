//! A constant definition used as an action through a `LET` definition has its
//! start-up value, as in TLC (issue #2263).
#![allow(clippy::expect_used, reason = "checked-in fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

/// Compares `name` of `module` in one profile with its TLC golden.
fn matches_tlc(module: &str, name: &str, compat_tlc: bool) {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let relative = format!("let-constant-action/specifications/{module}");
    let spec = repo.join("conformance/corpus").join(&relative);
    let golden = repo
        .join("conformance/golden/tlc-2026.10.06.014338")
        .join(&relative);
    let expected: Value = serde_json::from_str(
        &std::fs::read_to_string(golden.join(format!("{name}.cfg.json"))).expect("golden"),
    )
    .expect("JSON");
    let report = check_file(&CheckRequest {
        file: spec.join(format!("{module}.tla")),
        config: Some(spec.join(format!("{name}.cfg"))),
        workers: Some(1),
        compat_tlc,
        seed: Some(0),
        fp: Some(0),
        ..Default::default()
    })
    .expect("check");
    let doc = report.to_json();
    assert_eq!(doc["engine"], "core", "{doc:#}");
    let counts = &expected["result"]["counts"];
    for (count, want) in [
        ("generated", &counts["states_generated"]),
        ("distinct", &counts["distinct_states"]),
    ] {
        assert!(want.is_u64(), "{name}: {expected:#}");
        assert_eq!(&doc["statistics"][count], want, "{name}/{compat_tlc}");
    }
}

#[test]
fn generated_counts_match_tlc_in_both_profiles() {
    for name in [
        "Direct",
        "Named",
        "Chained",
        "Exists",
        "LetOne",
        "Parameter",
        "Wrapped",
        "Unfolded",
        "Stated",
        "StatedNamed",
        "StatedThrough",
        "StatedParameter",
        "Passed",
        "PassedNamed",
        "PassedLambda",
        "Instanced",
    ] {
        for compat_tlc in [false, true] {
            matches_tlc("LetConstantAction", name, compat_tlc);
        }
    }
}

/// Computing `Big` would enumerate 9^9 functions.
#[test]
fn a_large_set_named_through_let_is_not_enumerated() {
    for name in ["Unreached", "Member", "InitMember"] {
        matches_tlc("LetBigConstant", name, false);
    }
}
