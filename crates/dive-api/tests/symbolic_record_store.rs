//! A record chosen as one value and stored in a function of records,
//! against the pinned TLC's goldens.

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
fn a_chosen_record_is_stored_as_tlc_does() {
    for model in ["RecordStore", "RecordStoreBad"] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-record-store/specifications/{model}"
        ));
        let request = CheckRequest::new(
            directory.join(format!("{model}.tla")),
            directory.join(format!("{model}.cfg")),
            Strategy::Symbolic,
        );
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-record-store/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        let mut rows: Vec<Row> = Vec::new();
        let mut exit = ExitStatus::default();
        let outcome = symbolic::check(&request, &mut |row| {
            exit.observe(row);
            rows.push(row.clone());
        })
        .unwrap();
        let row = rows.pop().expect("a row");
        let Outcome::Done(status) = outcome else {
            panic!("{model}: {outcome:?} {row:?}");
        };
        assert_eq!(
            Some(u64::from(exit.code(status, ExitConvention::Tlc))),
            expected["exit_code"].as_u64(),
            "{model}: {row:?}"
        );
        if expected["verdict"] == "success" {
            for (field, name) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                let count = Json::from(expected["counts"][name].as_u64().unwrap());
                assert_eq!(row.get(field), Some(&count), "{model}: {row:?}");
            }
        } else {
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::from(true)),
                "{model}: {row:?}"
            );
            assert_eq!(
                row.get("depth"),
                Some(&Json::from(expected["trace"]["length"].as_u64().unwrap())),
                "{model}: {row:?}"
            );
        }
    }
}
