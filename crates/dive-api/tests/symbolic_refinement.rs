//! A specification used as a property, in the `symbolic` and
//! `symbolic-path` strategies, against the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Outcome, PathReceipt, Row, Strategy,
};

const MODELS: [&str; 13] = [
    "RefineStutter",
    "RefineStutterBad",
    "RefineHolds",
    "RefineInitBad",
    "RefineStepBad",
    "RefineLeavesConstraint",
    "RefineRejectedStep",
    "RefineInitOutside",
    "RefineTwo",
    "RefineIdentity",
    "RefineIdentityBad",
    "RefineWithConstant",
    "RefineCfgScoped",
];

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

#[test]
fn refinement_agrees_with_tlc() {
    let mut failures = Vec::new();
    for model in MODELS {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-refinement/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-refinement/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![7], None, PathReceipt::default()),
        ] {
            let searches = matches!(strategy, Strategy::Symbolic);
            let request = CheckRequest::new(
                directory.join(format!("{model}.tla")),
                directory.join(format!("{model}.cfg")),
                strategy,
            );
            let mut rows: Vec<Row> = Vec::new();
            let mut exit = ExitStatus::default();
            let outcome = symbolic::check(&request, &mut |row| {
                exit.observe(row);
                rows.push(row.clone());
            })
            .unwrap();
            let row = rows.pop().expect("a row");
            let Outcome::Done(status) = outcome else {
                failures.push(format!("{model}: {outcome:?} {row:?}"));
                continue;
            };
            let code = u64::from(exit.code(status, ExitConvention::Tlc));
            if Some(code) != expected["exit_code"].as_u64() {
                failures.push(format!("{model} {searches}: exit {code}, {row:?}"));
                continue;
            }
            if expected["verdict"] == "success" {
                if searches {
                    for (field, name) in [
                        ("distinct", "distinct_states"),
                        ("generated", "states_generated"),
                        ("depth", "depth"),
                    ] {
                        let count = Json::from(expected["counts"][name].as_u64().unwrap());
                        if row.get(field) != Some(&count) {
                            failures.push(format!("{model}: {field}, {row:?}"));
                        }
                    }
                }
                continue;
            }
            let name = row
                .get("ending")
                .and_then(|ending| ending.get("name"))
                .and_then(Json::as_str);
            if name != expected["violated_property"].as_str()
                || row.get("trace_validated") != Some(&Json::from(true))
                || row.get("depth")
                    != Some(&Json::from(expected["trace"]["length"].as_u64().unwrap()))
            {
                failures.push(format!("{model} {searches}: {row:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
