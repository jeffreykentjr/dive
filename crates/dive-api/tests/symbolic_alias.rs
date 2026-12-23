//! `ALIAS` in a symbolic check (#1984), against the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::ExitConvention;
use dive_api::symbolic::{self, CheckRequest, ExitStatus, Json, Outcome, Row, Strategy};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

#[test]
fn an_alias_leaves_the_verdict_and_counts_tlc_reports() {
    for model in ["AliasHolds", "AliasViolation"] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-alias/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-alias/specifications/{model}/{model}.cfg.json"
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
        let mut exit = ExitStatus::default();
        let outcome = symbolic::check(&request, &mut |row| {
            exit.observe(row);
            rows.push(row.clone());
        })
        .unwrap();
        let Outcome::Done(status) = outcome else {
            panic!("{model}: {outcome:?}");
        };
        let row = rows.last().unwrap();
        let Some(Json::Str(verdict)) = row.get("verdict") else {
            panic!("{model}: {row:?}");
        };
        // The harness calls an invariant violation a safety violation.
        let harness = match verdict.as_str() {
            "invariant-violation" => "safety-violation",
            other => other,
        };
        assert_eq!(expected["verdict"], harness, "{model}: {row:?}");
        assert_eq!(
            expected["exit_code"],
            exit.code(status, ExitConvention::Tlc),
            "{model}"
        );
        assert_eq!(
            row.get("not_applied"),
            Some(&Json::Array(vec![Json::from("ALIAS")])),
            "{model}"
        );
        if verdict == "success" {
            let distinct = expected["counts"]["distinct_states"].as_u64().unwrap();
            assert_eq!(row.get("distinct"), Some(&Json::from(distinct)), "{model}");
        }
    }
}
