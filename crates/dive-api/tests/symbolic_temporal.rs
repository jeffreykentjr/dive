//! Temporal properties and fairness in the `symbolic` strategy (#1973),
//! against the pinned TLC's goldens.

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

fn request(model: &str, strategy: Strategy) -> CheckRequest {
    let directory = repository(&format!(
        "conformance/corpus/symbolic-temporal/specifications/{model}"
    ));
    CheckRequest::new(
        directory.join(format!("{model}.tla")),
        directory.join(format!("{model}.cfg")),
        strategy,
    )
}

/// The verdict, exit code and, on success, counts of the golden. Each
/// fairness that a holding model has is what keeps the violated one of the
/// same specification from holding.
#[test]
fn the_search_agrees_with_tlc() {
    for model in [
        "FairCounter",
        "UnfairCounter",
        "WeakGate",
        "StrongGate",
        "FairProcs",
        "UnfairProcs",
        "LassoPrefix",
        "ConstrainedLasso",
        "PartialAction",
        "PartialActionBad",
        "RecordBound",
        "RecordBoundBad",
        "DisabledAngle",
        "DisabledAngleBad",
        "InferredStutter",
        "InferredHolds",
        "InferredEnabled",
        "InferredLasso",
        "InferredLoop",
        "InferredBeyondClaim",
        "InferredBeyondAssumed",
        "InferredBeyondField",
        "InferredBeyondStrong",
        "InferredBeyondWeak",
        "DeclaredBeyondClaim",
        "DeclaredWideClaim",
    ] {
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-temporal/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        let mut rows: Vec<Row> = Vec::new();
        let mut exit = ExitStatus::default();
        let outcome = symbolic::check(&request(model, Strategy::Symbolic), &mut |row| {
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
        assert_eq!(
            row.get("verdict").and_then(Json::as_str),
            expected["verdict"].as_str(),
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
            // TLC writes several names as `Second, Every, and Follows`.
            let mut names: Vec<&str> = expected["violated_property"]
                .as_str()
                .unwrap()
                .split([',', ' '])
                .filter(|name| !name.is_empty() && *name != "and")
                .collect();
            names.sort_unstable();
            let Some(Json::Object(trace)) = row.get("trace") else {
                panic!("{model}: no trace in {row:?}");
            };
            let Some(Json::Array(claimed)) = trace.get(&"properties".to_owned()) else {
                panic!("{model}: no names in {row:?}");
            };
            let mut claimed: Vec<&str> = claimed.iter().filter_map(Json::as_str).collect();
            claimed.sort_unstable();
            assert_eq!(claimed, names, "{model}: {row:?}");
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::from(true)),
                "{model}: {row:?}"
            );
        }
    }
}

/// The other strategies do not search for cycles: none reports success.
#[test]
fn other_strategies_leave_temporal_properties_to_core() {
    for strategy in [
        Strategy::auto(1),
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
    ] {
        let mut rows: Vec<Row> = Vec::new();
        let outcome = symbolic::check(&request("FairCounter", strategy), &mut |row| {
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

/// TLC stops when it evaluates an atom that is undefined in a state; the
/// search refuses by name instead of building a behavior from it.
#[test]
fn an_atom_undefined_in_a_reached_state_is_refused() {
    let mut rows: Vec<Row> = Vec::new();
    let mut exit = ExitStatus::default();
    let outcome = symbolic::check(&request("PartialAtom", Strategy::Symbolic), &mut |row| {
        exit.observe(row);
        rows.push(row.clone());
    })
    .unwrap();
    let row = rows.pop().expect("a row");
    let Outcome::Done(status) = outcome else {
        panic!("{outcome:?} {row:?}");
    };
    assert_eq!(exit.code(status, ExitConvention::Tlc), 3, "{row:?}");
    assert_eq!(
        row.get("verdict"),
        Some(&Json::from("unsupported")),
        "{row:?}"
    );
}
