//! Specification forms the symbolic front end admits (#2068, #1980), against
//! the pinned TLC's goldens.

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
