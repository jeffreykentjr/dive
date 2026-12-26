//! A guard the configuration replaces by a definition is walked, so the
//! states generated are TLC's (#2271).
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::symbolic::{self, Json, PathReceipt, Row, Strategy};
use dive_api::{CheckRequest, check_file};

fn file(name: &str) -> PathBuf {
    let corpus = if name == "IndexedInit" {
        "indexed-init-guard"
    } else {
        "replaced-guard"
    };
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus")
        .join(corpus)
        .join("specifications")
        .join(name)
        .join(format!("{name}.tla"))
}

#[test]
fn replaced_guards_generate_what_tlc_generates() {
    for (name, generated) in [
        ("ReplacedConstant", 5),
        ("ReplacedDefinition", 5),
        ("ReplacedInWalkedBody", 5),
        ("ReplacedFunction", 5),
        ("IndexedInit", 5),
        ("ReplacedExists", 5),
        ("ReplacedInit", 4),
        ("UnreplacedDefinition", 3),
    ] {
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file(name).with_extension("cfg")),
                file: file(name),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], "success", "{name}");
            assert_eq!(report["statistics"]["generated"], generated, "{name}");
        }
    }
}

/// The symbolic engine counts the same where the guard is a disjunction of
/// the next-state relation.
#[test]
fn the_symbolic_strategy_walks_a_replaced_disjunction() {
    for name in [
        "ReplacedConstant",
        "ReplacedDefinition",
        "ReplacedInWalkedBody",
    ] {
        let request = symbolic::CheckRequest::new(
            file(name),
            file(name).with_extension("cfg"),
            Strategy::Symbolic,
        );
        let mut rows: Vec<Row> = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).expect("check");
        let row = rows.pop().expect("a row");
        assert_eq!(row.get("verdict"), Some(&Json::from("success")), "{name}");
        assert_eq!(row.get("generated"), Some(&Json::from(5_u64)), "{name}");
    }
}

/// Where the walk cannot give more witnesses, a replaced guard stays the test
/// it was: after every variable is assigned, and under a condition.
#[test]
fn a_replaced_disjunction_stays_a_test_where_it_cannot_branch() {
    for name in [
        "ReplacedAfterAssignment",
        "ReplacedInConjunctionAfter",
        "ReplacedInBranchAfter",
        "ReplacedInImplicationAfter",
    ] {
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            let request =
                symbolic::CheckRequest::new(file(name), file(name).with_extension("cfg"), strategy);
            let mut rows: Vec<Row> = Vec::new();
            symbolic::check(&request, &mut |row| rows.push(row.clone())).expect("check");
            let row = rows.pop().expect("a row");
            let verdict = row.get("verdict");
            assert!(
                verdict == Some(&Json::from("success"))
                    || verdict == Some(&Json::from("bounded-safe")),
                "{name}: {row:?}"
            );
        }
    }
}

/// A partial function fails at index zero. An ordinary read of index one
/// succeeds, but a direct guard before the assignment builds both entries.
#[test]
fn initial_guard_checks_the_function_before_selecting_an_entry() {
    let folder = file("IndexedInit")
        .parent()
        .expect("model folder")
        .with_file_name("PartialInit");
    for (name, fails) in [
        ("Before", true),
        ("Direct", true),
        ("Finite", true),
        ("Infinite", false),
        ("LazyUnion", false),
        ("EagerUnion", true),
        ("After", false),
        ("Test", false),
    ] {
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(folder.join(format!("{name}.cfg"))),
                file: folder.join("PartialInit.tla"),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check");
            let doc = report.to_json();
            let exit = report.exit_code_for(dive_api::ExitConvention::Tlc);
            if fails {
                assert_eq!(doc["verdict"], "evaluation-error", "{name}: {doc}");
                assert_eq!(exit, 75, "{name}: {doc}");
                // D-074 pins both diagnostic classes. The cause, verdict,
                // exit and counts must agree in both profiles.
                let golden = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                    .join("../../conformance/golden/tlc-2026.10.06.014338/indexed-init-guard")
                    .join(format!("specifications/PartialInit/{name}.cfg.json"));
                let oracle: serde_json::Value =
                    serde_json::from_slice(&std::fs::read(golden).expect("golden")).expect("JSON");
                let result = &oracle["result"];
                assert_eq!(result["error_class"], "TLC_FINGERPRINT_EXCEPTION");
                assert_eq!(result["verdict_code"], 2147);
                assert_eq!(doc["tlc"]["name"], "TLC_NESTED_EXPRESSION", "{doc}");
                assert_eq!(doc["tlc"]["code"], 2103);
                assert_eq!(doc["tlc"]["verified"], false);
                assert!(doc["message"].as_str().expect("cause").contains("2179"));
                for field in ["generated", "distinct", "depth"] {
                    assert_eq!(doc["statistics"][field], 0, "{name}: {doc}");
                }
            } else {
                assert_eq!(doc["verdict"], "success", "{name}: {doc}");
                assert_eq!(exit, 0, "{name}: {doc}");
                assert_eq!(doc["statistics"]["generated"], 2, "{name}: {doc}");
                assert_eq!(doc["statistics"]["distinct"], 1, "{name}: {doc}");
                assert_eq!(doc["statistics"]["depth"], 1, "{name}: {doc}");
            }
        }
    }
}
