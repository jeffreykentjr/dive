//! A guard definition with an unused `LET` value of the state, against the
//! generated counts of the pinned TLC.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, Row, Status, Strategy};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

#[test]
fn unused_let_values_count_as_tlc_does() {
    for model in [
        "UnusedExists",
        "UnusedOr",
        "UnusedConstant",
        "NamedConstant",
        "PassedOperator",
        "PassedLambda",
        "PassedInFunction",
        "AppliedOperator",
        "PassedStateLambda",
        "NamedTwice",
        "ReferencedConstant",
        "ConstantImplies",
        "InlineImplies",
    ] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-let-level/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-let-level/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let request = CheckRequest::new(
            directory.join(format!("{model}.tla")),
            directory.join(format!("{model}.cfg")),
            Strategy::Symbolic,
        );
        let mut rows: Vec<Row> = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let row = rows.pop().expect("a row");
        assert!(
            matches!(outcome, Outcome::Done(Status::Success)),
            "{model}: {outcome:?} {row:?}"
        );
        let generated = golden["result"]["counts"]["states_generated"]
            .as_u64()
            .unwrap();
        assert_eq!(
            row.get("generated"),
            Some(&Json::from(generated)),
            "{model}: {row:?}"
        );
    }
}

#[test]
fn a_state_reference_in_an_unused_let_prevents_startup_evaluation() {
    let relative = "let-constant-action/specifications/LetConstantAction";
    let directory = repository(&format!("conformance/corpus/{relative}"));
    for name in ["Stated", "StatedThrough"] {
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/{relative}/{name}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let request = CheckRequest::new(
                directory.join("LetConstantAction.tla"),
                directory.join(format!("{name}.cfg")),
                strategy,
            );
            let mut rows: Vec<Row> = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            let row = rows.pop().expect("a row");
            assert!(
                matches!(outcome, Outcome::Done(Status::Success)),
                "{name}: {outcome:?} {row:?}"
            );
            for (field, key) in [
                ("generated", "states_generated"),
                ("distinct", "distinct_states"),
                ("depth", "depth"),
            ] {
                let count = golden["result"]["counts"][key].as_u64().unwrap();
                assert_eq!(row.get(field), Some(&Json::from(count)), "{name}: {row:?}");
            }
        }
    }
}
