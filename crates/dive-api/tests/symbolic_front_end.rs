//! Specification forms the symbolic front end admits (#2068, #1980), against
//! the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Json, PathReceipt, Row, Strategy};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

#[test]
fn admitted_forms_agree_with_tlc() {
    // Ignoring what each model states changes its count: only the first
    // initial predicate reaches six states, the replaced definitions leave
    // the type invariant, and a module-scoped `Nat` in place of the global
    // one reaches 16 states, not 11.
    for model in [
        "InitConjunction",
        "OverrideOperator",
        "OverrideScoped",
        "OverrideBoolean",
        "OverrideStdValue",
    ] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-front-end/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-front-end/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        let request = CheckRequest::new(
            directory.join(format!("{model}.tla")),
            directory.join(format!("{model}.cfg")),
            Strategy::Symbolic,
        );
        let mut rows: Vec<Row> = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let [row] = rows.as_slice() else {
            panic!("{model}: {rows:?}");
        };
        assert_eq!(expected["verdict"], "success", "{model}");
        assert_eq!(
            row.get("verdict"),
            Some(&Json::from("success")),
            "{model}: {row:?}"
        );
        for (field, count) in [("distinct", "distinct_states"), ("depth", "depth")] {
            let value = expected["counts"][count].as_u64().unwrap();
            assert_eq!(row.get(field), Some(&Json::from(value)), "{model}: {row:?}");
        }
    }
}

/// A constant operator the configuration replaces by a definition is that
/// definition, applied or passed to another operator.
#[test]
fn replaced_constant_operators_agree_with_tlc() {
    for model in ["ConstantOperator", "ConstantOperatorViolated"] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-front-end/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-front-end/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        let count = |name: &str| Json::from(expected["counts"][name].as_u64().unwrap());
        let request = CheckRequest::new(
            directory.join(format!("{model}.tla")),
            directory.join(format!("{model}.cfg")),
            Strategy::Symbolic,
        );
        let mut rows: Vec<Row> = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let row = rows.pop().expect("a row");
        if expected["verdict"] == "success" {
            assert_eq!(
                row.get("verdict"),
                Some(&Json::from("success")),
                "{model}: {row:?}"
            );
            assert_eq!(row.get("distinct"), Some(&count("distinct_states")));
        } else {
            assert_eq!(
                row.get("verdict"),
                Some(&Json::from("invariant-violation")),
                "{model}: {row:?}"
            );
            assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        }
        assert_eq!(row.get("depth"), Some(&count("depth")), "{model}: {row:?}");
    }
}

/// TLC gives `H <- B` the body of `B` although `B` has an entry of its own,
/// and violates `Safe`, as the strategies must.
#[test]
fn a_substitution_takes_the_body_of_a_configured_target() {
    let directory =
        repository("conformance/corpus/symbolic-front-end/specifications/OverrideChained");
    let golden = std::fs::read_to_string(repository(
        "conformance/golden/tlc-2026.10.06.014338/symbolic-front-end/specifications/OverrideChained/OverrideChained.cfg.json",
    ))
    .unwrap();
    let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
    assert_eq!(golden["result"]["verdict"], "safety-violation");
    let request = CheckRequest::new(
        directory.join("OverrideChained.tla"),
        directory.join("OverrideChained.cfg"),
        Strategy::Symbolic,
    );
    let mut rows: Vec<Row> = Vec::new();
    symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    let row = rows.pop().expect("a row");
    assert_eq!(
        row.get("verdict"),
        Some(&Json::from("invariant-violation")),
        "{row:?}"
    );
}

/// `Len <- M1` reaches `Len` where `WITH` names it, in both symbolic
/// strategies, whichever way the invariant is written (#2230).
#[test]
fn a_replaced_standard_operator_reaches_a_substitution_by_with() {
    for (model, golden_verdict, symbolic_verdict, path_verdict) in [
        (
            "PassedStandardOperator",
            "safety-violation",
            "invariant-violation",
            "invariant-violation",
        ),
        (
            "PassedStandardOperatorHolds",
            "success",
            "success",
            "bounded-safe",
        ),
    ] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-front-end/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-front-end/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        assert_eq!(golden["result"]["verdict"], golden_verdict, "{model}");
        for (strategy, expected) in [
            (Strategy::Symbolic, symbolic_verdict),
            (
                Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
                path_verdict,
            ),
        ] {
            let request = CheckRequest::new(
                directory.join(format!("{model}.tla")),
                directory.join(format!("{model}.cfg")),
                strategy,
            );
            let mut rows: Vec<Row> = Vec::new();
            symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            let row = rows.pop().expect("a row");
            assert_eq!(
                row.get("verdict"),
                Some(&Json::from(expected)),
                "{model}: {row:?}"
            );
        }
    }
}

/// `Nat <- Mine` leaves a named instance's `Nat` alone, so TLC violates `Inv`,
/// as both symbolic strategies must (#2178).
#[test]
fn a_replaced_standard_operator_leaves_a_named_instance_alone() {
    let directory = repository(
        "conformance/corpus/substitution-precedence/specifications/NamedInstanceReplacement",
    );
    let golden = std::fs::read_to_string(repository(
        "conformance/golden/tlc-2026.10.06.014338/substitution-precedence/specifications/NamedInstanceReplacement/NamedInstanceReplacement.cfg.json",
    ))
    .unwrap();
    let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
    assert_eq!(golden["result"]["verdict"], "safety-violation");
    for strategy in ["symbolic", "symbolic-path"] {
        let mut request = CheckRequest::new(
            directory.join("NamedInstanceReplacement.tla"),
            directory.join("NamedInstanceReplacement.cfg"),
            Strategy::Symbolic,
        );
        if strategy == "symbolic-path" {
            request.strategy = Strategy::symbolic_path(vec![2], None, PathReceipt::default());
        }
        let mut rows: Vec<Row> = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let row = rows.pop().expect("a row");
        assert_eq!(
            row.get("verdict"),
            Some(&Json::from("invariant-violation")),
            "{strategy}: {row:?}"
        );
    }
}
