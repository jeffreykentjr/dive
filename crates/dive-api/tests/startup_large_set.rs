//! A constant set too large to enumerate, named where nothing enumerates
//! it, is not converted into the core's store (issue #2272).
#![allow(clippy::expect_used, reason = "checked-in fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::Value;

#[test]
fn large_constant_sets_match_tlc_in_both_profiles() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let spec = repo.join("conformance/corpus/startup-large-set/specifications/LargeSet");
    let golden = repo
        .join("conformance/golden/tlc-2026.10.06.014338/startup-large-set/specifications/LargeSet");
    for name in ["Unreached", "Member", "Union"] {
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

/// An infinite domain makes accidental enumeration visible without allocating
/// a huge finite set. The filter predicate still has to run on each member.
#[test]
fn selected_filters_stay_lazy() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-projected-set-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Projected.tla");
    let config = dir.join("Projected.cfg");
    std::fs::write(
        &file,
        r"---- MODULE Projected ----
EXTENDS Naturals
VARIABLE x
Big == {i \in Nat : i < 2}
T == <<[r |-> Big], 0>>
R == [a |-> <<1, <<Big>>>>]
F == [a \in 1..2 |-> [k |-> Big]]
Init == x = 0
Step == x < 3 /\ x' = x + 1
Tuple == x \in T[1].r /\ Step
Record == x \in R.a[2][1] /\ Step
Function == x \in F[2].k /\ Step
Negative == x \notin T[1].r /\ Step
BadDomain == x \in F[3].k /\ Step
Sibling == x \in <<1 \div x, Big>>[2] /\ Step
====",
    )?;
    // Pinned TLC at one worker. Never skip an out-of-domain application
    // or an error in another tuple component to get to the filter.
    let cases = [
        ("Tuple", 3, 0),
        ("Record", 3, 0),
        ("Function", 3, 0),
        ("Negative", 1, 0),
        ("BadDomain", 1, 75),
        ("Sibling", 1, 255),
    ];
    for (next, depth, exit) in cases {
        std::fs::write(
            &config,
            format!("INIT Init\nNEXT {next}\nCHECK_DEADLOCK FALSE\n"),
        )?;
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(config.clone()),
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                compat_tlc,
                ..Default::default()
            })?;
            let doc = report.to_json();
            let status = report.exit_code_for(ExitConvention::Tlc);
            assert_eq!(status, exit, "{next}: {doc}");
            for field in ["distinct", "generated", "depth"] {
                assert_eq!(doc["statistics"][field], depth, "{next}: {doc}");
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}
