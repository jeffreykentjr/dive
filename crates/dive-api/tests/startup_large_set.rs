//! A constant set too large to enumerate, named where nothing enumerates
//! it, is not converted into the core's store (issue #2272).
#![allow(clippy::expect_used, reason = "checked-in fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

#[test]
fn large_constant_sets_match_tlc_in_both_profiles() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let spec = repo.join("conformance/corpus/startup-large-set/specifications/LargeSet");
    let golden = repo
        .join("conformance/golden/tlc-2026.10.06.014338/startup-large-set/specifications/LargeSet");
    for name in ["Unreached", "Member", "Union", "InTuple", "InRecord"] {
        let expected: Value = serde_json::from_str(
            &std::fs::read_to_string(golden.join(format!("{name}.cfg.json"))).expect("golden"),
        )
        .expect("JSON");
        let counts = &expected["result"]["counts"];
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: spec.join("LargeSet.tla"),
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
            for (count, want) in [
                ("generated", &counts["states_generated"]),
                ("distinct", &counts["distinct_states"]),
            ] {
                assert!(want.is_u64(), "{name}: {expected:#}");
                assert_eq!(&doc["statistics"][count], want, "{name}/{compat_tlc}");
            }
        }
    }
}
