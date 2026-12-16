//! Pinned receiver-preserving Product scalar operations and demanded errors.
#![allow(
    clippy::expect_used,
    reason = "pinned primary fixtures and model checks"
)]

use dive_api::{CheckRequest, ExitConvention, check_file, check_file_core_opts};
use serde_json::{Value, json};
use std::path::PathBuf;

const MIXED_COMPAT: &str = "a set of values of different shapes under --compat=tlc, where TLC's checked comparison may fail or answer by its asymmetric rules (C1–C5; the exact port is not built)";

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn request(name: &str, compat_tlc: bool) -> CheckRequest {
    let file = root().join(format!(
        "conformance/corpus/product-operations/specifications/{name}/{name}.tla"
    ));
    CheckRequest {
        config: Some(file.with_extension("cfg")),
        file,
        compat_tlc,
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    }
}
fn facts(report: &dive_api::CheckReport) -> Value {
    let d = report.to_json();
    json!({"verdict":d["verdict"],"code":d["tlc"]["code"],"distinct":d["statistics"]["distinct"],
        "generated":d["statistics"]["generated"],"depth":d["statistics"]["depth"],
        "exit":report.exit_code_for(ExitConvention::Tlc)})
}

#[test]
fn concrete_product_operations_match_pinned_successes_and_preserve_alias_history() {
    for name in [
        "OrdinaryProductCardinality",
        "OrdinaryProductFinite",
        "OrdinaryProductEquality",
        "OrdinaryTupleProductCardinality",
        "OrdinaryProductTupleMember",
        "OrdinaryProductFunctionMember",
        "ConcreteFactorTree",
        "FiniteRawAxisHistory",
        "EmptyFunctionRangeHistory",
        "FiniteFunctionDomainHistory",
        "SingletonFunctionDomainHistory",
        "InfiniteLeftFiniteAnswer",
        "InfiniteRightFiniteAnswer",
        "InfiniteNestedFiniteAnswer",
    ] {
        let path=root().join(format!("conformance/golden/tlc-2026.10.06.014338/product-operations/specifications/{name}/{name}.cfg.json"));
        let d: Value = serde_json::from_slice(&std::fs::read(path).expect("generated primary"))
            .expect("golden JSON");
        let r = &d["result"];
        assert_eq!(r["verdict"], "success");
        let expected = json!({"verdict":"success","code":r["verdict_code"],"exit":r["exit_code"],
            "distinct":r["counts"]["distinct_states"],"generated":r["counts"]["states_generated"],"depth":r["counts"]["depth"]});
        for compat in [false, true] {
            let req = request(name, compat);
            for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
                let core = check_file_core_opts(&req, switches).expect("Core check");
                assert_eq!(core.to_json()["engine"], "core");
                if compat
                    && matches!(
                        name,
                        "FiniteRawAxisHistory"
                            | "EmptyFunctionRangeHistory"
                            | "FiniteFunctionDomainHistory"
                            | "SingletonFunctionDomainHistory"
                    )
                {
                    assert_eq!(core.verdict(), "unsupported");
                    assert_eq!(core.exit_code_for(ExitConvention::Tlc), 3);
                    assert_eq!(core.to_json()["message"], MIXED_COMPAT);
                } else {
                    assert_eq!(facts(&core), expected, "{name}/{compat}/{switches}");
                }
            }
        }
    }
}

#[test]
fn an_infinite_axis_does_not_hide_a_later_scalar_finiteness_error() {
    for compat in [false, true] {
        let req = request("InfiniteThenScalar", compat);
        assert!(!root().join("conformance/golden/tlc-2026.10.06.014338/product-operations/specifications/InfiniteThenScalar/InfiniteThenScalar.cfg.json").exists());
        // Only the retired reference engine reported this unverified
        // finiteness error (75); Core refuses the factor by name (#791, #910).
        for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
            let core = check_file_core_opts(&req, switches).expect("Core check");
            let d = core.to_json();
            assert_eq!(d["verdict"], "unsupported");
            assert_eq!(core.exit_code_for(ExitConvention::Tlc), 3);
            assert!(
                d["message"]
                    .as_str()
                    .is_some_and(|s| s.contains("unproved factor shape or size"))
            );
        }
    }
}

#[test]
fn sizing_keeps_product_membership_receiver_and_demands_nonempty_axis_sizes() {
    for compat in [false, true] {
        let req = request("SizedProductReceiver", compat);
        let default = check_file(&req).expect("Core check");
        let expected = default.to_json();
        assert_eq!(expected["verdict"], "evaluation-error");
        // TLC fails on the non-tuple; the default profile stops because
        // TLA+ does not say whether 0 is one of the pairs (ADR 0172).
        let cause = if compat {
            "non-tuple"
        } else {
            "unspecified-value: membership of 0 in a set of tuples"
        };
        assert!(
            expected["message"]
                .as_str()
                .is_some_and(|s| s.contains(cause)),
            "{expected}"
        );
        assert_eq!(expected["tlc"]["verified"], false);
        for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
            let core = check_file_core_opts(&req, switches).expect("Core check");
            let d = core.to_json();
            assert_eq!(core.exit_code_for(ExitConvention::Tlc), 75);
            assert_eq!(d["verdict"], expected["verdict"]);
            assert_eq!(d["tlc"], expected["tlc"]);
            assert_eq!(d["message"], expected["message"]);
        }
        let req = request("DemandedRawProductSize", compat);
        assert!(!root().join("conformance/golden/tlc-2026.10.06.014338/product-operations/specifications/DemandedRawProductSize/DemandedRawProductSize.cfg.json").exists());
        if !compat {
            // `{x, TRUE} \X {x}` has one or two elements whatever TRUE = x
            // means, so its size is positive under every reading.
            let expected = json!({"verdict":"success", "code":2193, "exit":0, "distinct":3, "generated":3, "depth":3});
            for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
                let core = check_file_core_opts(&req, switches).expect("canonical Core check");
                assert_eq!(facts(&core), expected, "{switches}");
            }
            continue;
        }
        // Only the retired reference engine reported TLC's unverified 2154
        // error here; Core refuses the mixed-shape set by name (#791, #910).
        for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
            let core = check_file_core_opts(&req, switches).expect("Core check");
            let d = core.to_json();
            assert_eq!(d["verdict"], "unsupported");
            assert_eq!(core.exit_code_for(ExitConvention::Tlc), 3);
            assert_eq!(d["message"], MIXED_COMPAT);
        }
    }
}
