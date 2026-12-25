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
use dive_api::symbolic::{self, CheckRequest, ExitStatus, Json, Outcome, Row, Status, Strategy};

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
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            matches_golden(model, model, strategy);
        }
    }
}

#[test]
fn a_passed_operator_can_determine_a_function_at_startup() {
    for name in ["Named", "Inline", "State", "Mixed", "Bad"] {
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            matches_golden("PassedFunction", name, strategy);
        }
    }
}

fn matches_golden(module: &str, name: &str, strategy: Strategy) {
    let relative = format!("symbolic-function-guard/specifications/{module}");
    let directory = repository(&format!("conformance/corpus/{relative}"));
    let golden = std::fs::read_to_string(repository(&format!(
        "conformance/golden/tlc-2026.10.06.014338/{relative}/{name}.cfg.json"
    )))
    .unwrap();
    let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
    let request = CheckRequest::new(
        directory.join(format!("{module}.tla")),
        directory.join(format!("{name}.cfg")),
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
        panic!("{name}: {outcome:?} {row:?}");
    };
    let expected = &golden["result"];
    assert_eq!(
        Some(u64::from(exit.code(status, ExitConvention::Tlc))),
        expected["exit_code"].as_u64(),
        "{name}: {row:?}"
    );
    if expected["verdict"] == "success" {
        assert!(matches!(status, Status::Success), "{name}: {row:?}");
        for (field, key) in [
            ("generated", "states_generated"),
            ("distinct", "distinct_states"),
            ("depth", "depth"),
        ] {
            let count = expected["counts"][key].as_u64().unwrap();
            assert_eq!(row.get(field), Some(&Json::from(count)), "{name}: {row:?}");
        }
    } else {
        assert_eq!(expected["verdict"], "safety-violation");
        assert_eq!(status, Status::Violation, "{name}: {row:?}");
        assert_eq!(
            row.get("ending")
                .and_then(|ending| ending.get("name"))
                .and_then(Json::as_str),
            expected["violated_property"].as_str(),
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::from(true)),
            "{name}: {row:?}"
        );
    }
}
