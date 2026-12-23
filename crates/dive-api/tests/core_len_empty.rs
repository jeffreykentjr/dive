//! Empty-domain functions are sequences for Len (#527).
#![allow(clippy::expect_used, reason = "test fixtures")]
#[path = "support/agreed.rs"]
mod agreed;
const AGREED: &str = include_str!("fixtures/agreed/core_len_empty.json");

use dive_api::{CheckRequest, ExitConvention, check_file, check_file_core_opts};
use serde_json::{Value, json};
use std::path::PathBuf;

fn observed(report: &dive_api::CheckReport) -> Value {
    let doc = report.to_json();
    json!({"verdict":doc["verdict"],"property":doc["property"],"code":doc["tlc"]["code"],
        "error_class":doc["tlc"]["name"],"exit":report.exit_code_for(ExitConvention::Tlc),
        "distinct":doc["statistics"]["distinct"],"generated":doc["statistics"]["generated"],
        "depth":doc["statistics"]["depth"]})
}

#[test]
fn empty_functions_match_pinned_len_results_without_fallback() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/core-len-empty");
    let oracle: Value =
        serde_json::from_str(include_str!("fixtures/core-len-empty/oracle.json")).expect("oracle");
    for (name, expected) in oracle["cases"].as_object().expect("cases") {
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let file = root.join(format!("{name}.tla"));
                let req = CheckRequest {
                    config: Some(file.with_extension("cfg")),
                    file,
                    compat_tlc,
                    workers: Some(workers),
                    seed: Some(0),
                    fp: Some(0),
                    ..CheckRequest::default()
                };
                {
                    let report = check_file(&req).expect("check");
                    assert_eq!(
                        observed(&report),
                        *expected,
                        "{name}/{compat_tlc}/{workers}"
                    );
                    assert_eq!(report.to_json()["engine"], "core");
                }
                for opts in ["-fold,-memo", "-hashcons"] {
                    let report = check_file_core_opts(&req, opts).expect("ablation");
                    assert_eq!(
                        observed(&report),
                        *expected,
                        "{name}/{compat_tlc}/{workers}/{opts}"
                    );
                }
            }
        }
    }
}

#[test]
fn empty_nonfunctions_and_nonsequence_domains_do_not_become_sequences() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/core-len-empty");
    for name in ["EmptySet", "NonSequenceDomain", "Scalar"] {
        for compat_tlc in [false, true] {
            let file = root.join(format!("{name}.tla"));
            let req = CheckRequest {
                config: Some(file.with_extension("cfg")),
                file,
                compat_tlc,
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                ..CheckRequest::default()
            };
            let reference = check_file(&req).expect("reference");
            assert_ne!(reference.to_json()["verdict"], "success");
            let core = check_file(&req).expect("core");
            assert_eq!(core.to_json()["verdict"], "evaluation-error", "{name}");
            agreed::check_eq(
                AGREED,
                "empty_nonfunctions_and_nonsequence_domains_do_not_become_sequences/0",
                &(observed(&core)),
                &(observed(&reference)),
            );
            assert_eq!(core.to_json()["tlc"]["verified"], false);
        }
    }
}

#[test]
fn wrong_kinds_of_operand_are_evaluation_errors() {
    let dir = std::env::temp_dir().join(format!("dive-tuple-binder-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join("TupleBinder.tla");
    let cfg = file.with_extension("cfg");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("config");
    // A tuple binder over non-tuples, folded while compiling and then during
    // the search; `UNION` of a non-set, which did not terminate.
    for inv in [
        r"\A <<v>> \in {0, 1} : v \in {0, 1}",
        r"\A <<v>> \in {x, 1} : v \in {0, 1}",
        r"UNION 0 = {}",
        r"UNION x = {}",
    ] {
        std::fs::write(
            &file,
            format!(
                "---- MODULE TupleBinder ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == {inv}\n====\n"
            ),
        )
        .expect("spec");
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(cfg.clone()),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check");
            assert_eq!(report.to_json()["verdict"], "evaluation-error", "{inv}");
            assert_eq!(report.exit_code_for(ExitConvention::Tlc), 75, "{inv}");
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}
