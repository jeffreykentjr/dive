//! Action properties, `PROPERTY [][A]_v`, in the `symbolic` and
//! `symbolic-path` strategies (#1972), against the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Outcome, PathReceipt, Row, Status, Strategy,
};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

fn golden(model: &str) -> serde_json::Value {
    let text = std::fs::read_to_string(repository(&format!(
        "conformance/golden/tlc-2026.10.06.014338/symbolic-step/specifications/{model}/{model}.cfg.json"
    )))
    .unwrap();
    serde_json::from_str::<serde_json::Value>(&text).unwrap()["result"].clone()
}

fn request(model: &str, strategy: Strategy) -> CheckRequest {
    let directory = repository(&format!(
        "conformance/corpus/symbolic-step/specifications/{model}"
    ));
    CheckRequest::new(
        directory.join(format!("{model}.tla")),
        directory.join(format!("{model}.cfg")),
        strategy,
    )
}

/// The row of `strategy` on `model` and the process status `dive check` gives.
fn run(model: &str, strategy: Strategy) -> (Row, u8) {
    let mut rows: Vec<Row> = Vec::new();
    let mut exit = ExitStatus::default();
    let outcome = symbolic::check(&request(model, strategy), &mut |row| {
        exit.observe(row);
        rows.push(row.clone());
    })
    .unwrap();
    let row = rows.pop().expect("a row");
    let Outcome::Done(status) = outcome else {
        panic!("{model}: {outcome:?} {row:?}");
    };
    (row, exit.code(status, ExitConvention::Tlc))
}

fn path(bound: u32, induction: Option<u32>) -> Strategy {
    Strategy::symbolic_path(vec![bound], induction, PathReceipt::default())
}

/// The verdict, violated name, exit code and validated counterexample of the
/// golden, whose trace has as many states.
fn agrees(model: &str, strategy: Strategy) {
    let expected = golden(model);
    let (row, exit) = run(model, strategy);
    assert_eq!(
        Some(u64::from(exit)),
        expected["exit_code"].as_u64(),
        "{model}: {row:?}"
    );
    let verdict = match expected["verdict"].as_str().unwrap() {
        "safety-violation" => "invariant-violation",
        other => other,
    };
    assert_eq!(
        row.get("verdict"),
        Some(&Json::from(verdict)),
        "{model}: {row:?}"
    );
    let ending = row.get("ending").expect("an ending");
    assert_eq!(
        ending.get("name").and_then(Json::as_str),
        expected["violated_property"].as_str(),
        "{model}: {row:?}"
    );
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

const VIOLATED: [&str; 6] = [
    // The only violating step returns to a state already reached.
    "StepBackEdge",
    // Another action reaches the violating successor from the same layer and
    // keeps the property.
    "StepSharedSuccessor",
    // The violating successor is outside the `CONSTRAINT`.
    "StepOutsideConstraint",
    // The invariant the successor fails is reported first.
    "StepInvariantFirst",
    // One state has both violations: TLC reports the one whose action comes
    // first.
    "StepActionFirst",
    "StepInvariantEarlier",
];

#[test]
fn the_search_agrees_with_tlc() {
    for model in VIOLATED {
        agrees(model, Strategy::Symbolic);
    }
    // An `ACTION_CONSTRAINT` rejects the violating step, which is checked.
    agrees("StepRejected", Strategy::Symbolic);
    for model in ["StepHolds", "StepReachableOnly"] {
        let expected = golden(model);
        assert_eq!(expected["verdict"], "success", "{model}");
        let (row, exit) = run(model, Strategy::Symbolic);
        assert_eq!(exit, 0, "{model}: {row:?}");
        for (field, name) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
            ("depth", "depth"),
        ] {
            let count = Json::from(expected["counts"][name].as_u64().unwrap());
            assert_eq!(row.get(field), Some(&count), "{model}: {row:?}");
        }
    }
}

#[test]
fn the_bounded_path_agrees_with_tlc() {
    for model in VIOLATED {
        agrees(model, path(6, None));
    }
    // An `ACTION_CONSTRAINT` rejects the violating step, which is checked.
    agrees("StepRejected", path(6, None));
    let (row, exit) = run("StepHolds", path(6, None));
    assert_eq!(
        row.get("verdict"),
        Some(&Json::from("bounded-safe")),
        "{row:?}"
    );
    assert_eq!(exit, 0, "{row:?}");
    // One step short of the violation.
    let (row, _) = run("StepBackEdge", path(3, None));
    assert_eq!(
        row.get("verdict"),
        Some(&Json::from("bounded-safe")),
        "{row:?}"
    );
}

/// The induction step reads the steps too: a property that holds only on the
/// reachable states is not proved.
#[test]
fn induction_reads_the_steps() {
    let (row, exit) = run("StepHolds", path(1, Some(1)));
    assert_eq!(
        row.get("verdict"),
        Some(&Json::from("inductive-safety")),
        "{row:?}"
    );
    assert_eq!(exit, 0, "{row:?}");
    let (row, exit) = run("StepReachableOnly", path(2, Some(2)));
    assert_eq!(
        row.get("verdict"),
        Some(&Json::from("induction-inconclusive")),
        "{row:?}"
    );
    assert_ne!(exit, 0, "{row:?}");
}

/// The other strategies do not read the steps, so `auto` hands the model to
/// Core and `compiled` refuses it.
#[test]
fn other_strategies_leave_action_properties_to_core() {
    for strategy in [Strategy::auto(1), Strategy::compiled(1)] {
        let mut rows: Vec<Row> = Vec::new();
        let outcome = symbolic::check(&request("StepBackEdge", strategy), &mut |row| {
            rows.push(row.clone());
        })
        .unwrap();
        assert!(
            matches!(
                outcome,
                Outcome::UseCore { .. } | Outcome::Done(Status::Unsupported)
            ),
            "{outcome:?} {rows:?}"
        );
    }
}
