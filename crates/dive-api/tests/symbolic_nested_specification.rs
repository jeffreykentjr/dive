//! A `SPECIFICATION` whose conjuncts name other definitions, against the
//! pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::ExitConvention;
use dive_api::symbolic::{self, CheckRequest, ExitStatus, Outcome, Row, Strategy};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

#[test]
fn nested_specifications_agree_with_tlc() {
    for model in ["NestedSpec", "NestedSpecBad", "NamedBoxBad"] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-nested-specification/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-nested-specification/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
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
            panic!("{model}: {outcome:?} {rows:?}");
        };
        assert_eq!(
            Some(u64::from(exit.code(status, ExitConvention::Tlc))),
            golden["result"]["exit_code"].as_u64(),
            "{model}: {rows:?}"
        );
    }
}
