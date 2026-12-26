//! A specification with several initial predicates (#2068), against the
//! pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Json, Row, Strategy};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

#[test]
fn several_initial_predicates_are_conjoined_as_tlc_does() {
    // Reading only the first predicate would reach six states, not four.
    for model in ["InitConjunction"] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-front-end/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-front-end/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let request = CheckRequest::new(
                directory.join(format!("{model}.tla")),
                directory.join(format!("{model}.cfg")),
                strategy,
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
            for (field, count) in [
                ("generated", "states_generated"),
                ("distinct", "distinct_states"),
                ("depth", "depth"),
            ] {
                let value = expected["counts"][count].as_u64().unwrap();
                assert_eq!(row.get(field), Some(&Json::from(value)), "{model}: {row:?}");
            }
        }
    }
}
