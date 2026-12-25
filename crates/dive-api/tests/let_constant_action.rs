//! A constant definition used as an action through a `LET` definition has its
//! start-up value, as in TLC (issue #2263).
#![allow(clippy::expect_used, reason = "checked-in fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

#[test]
fn generated_counts_match_tlc_in_both_profiles() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let spec = repo.join("conformance/corpus/let-constant-action/specifications/LetConstantAction");
    let golden = repo.join(
        "conformance/golden/tlc-2026.10.06.014338/let-constant-action/specifications/LetConstantAction",
    );
    for name in [
        "Direct",
        "Named",
        "Chained",
        "Exists",
        "LetOne",
        "Parameter",
        "Wrapped",
        "Unfolded",
    ] {
        let expected: Value = serde_json::from_str(
            &std::fs::read_to_string(golden.join(format!("{name}.cfg.json"))).expect("golden"),
        )
        .expect("JSON");
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: spec.join("LetConstantAction.tla"),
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
            for count in ["generated", "distinct"] {
                let want = match count {
                    "generated" => &expected["result"]["counts"]["states_generated"],
                    _ => &expected["result"]["counts"]["distinct_states"],
                };
                assert!(want.is_u64(), "{name}: {expected:#}");
                assert_eq!(&doc["statistics"][count], want, "{name}/{compat_tlc}");
            }
        }
    }
}
