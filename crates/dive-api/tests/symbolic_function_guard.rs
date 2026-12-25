//! Guards that apply a top-level function, against the goldens of TLC: the
//! generated count shows each path.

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
fn function_guards_agree_with_tlc() {
    for model in [
        "StateFunction",
        "StateFunctionBad",
        "StateConstructor",
        "StateConstructorBad",
        "TwoArguments",
        "TwoArgumentsBad",
        "ConstantFunction",
        "ConstantFunctionBad",
        "FunctionArm",
        "FunctionArmBad",
    ] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-function-guard/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-function-guard/specifications/{model}/{model}.cfg.json"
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
                assert_eq!(row.get(field), Some(&count), "{model}: {field} {row:?}");
            }
        }
    }
}
