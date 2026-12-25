//! `ACTION_CONSTRAINT` in the exhaustive symbolic search and `symbolic-path`
//! (#2071), against the
//! pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, PathReceipt, Row, Status, Strategy};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

fn request(model: &str, strategy: Strategy) -> CheckRequest {
    let directory = repository(&format!(
        "conformance/corpus/symbolic-action/specifications/{model}"
    ));
    CheckRequest::new(
        directory.join(format!("{model}.tla")),
        directory.join(format!("{model}.cfg")),
        strategy,
    )
}

/// A rejected step is counted and its successor checked, it keeps a state
/// from being a deadlock, and a counterexample takes it only last.
#[test]
fn action_constraints_agree_with_tlc() {
    for model in [
        "ActionCounts",
        "ActionWitness",
        "ActionRejectedState",
        "ActionNoDeadlock",
        "ActionUnchanged",
    ] {
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-action/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        let count = |name: &str| Json::from(expected["counts"][name].as_u64().unwrap());
        let mut rows: Vec<Row> = Vec::new();
        symbolic::check(&request(model, Strategy::Symbolic), &mut |row| {
            rows.push(row.clone());
        })
        .unwrap();
        let row = rows.pop().expect("a row");
        if expected["verdict"] == "success" {
            assert_eq!(
                row.get("verdict"),
                Some(&Json::from("success")),
                "{model}: {row:?}"
            );
            for (field, name) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                assert_eq!(row.get(field), Some(&count(name)), "{model}: {row:?}");
            }
        } else {
            assert_eq!(expected["verdict"], "safety-violation", "{model}");
            assert_eq!(
                row.get("verdict"),
                Some(&Json::from("invariant-violation")),
                "{model}: {row:?}"
            );
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::from(true)),
                "{model}"
            );
            assert_eq!(row.get("depth"), Some(&count("depth")), "{model}: {row:?}");
        }
    }
}

/// The other strategies do not apply it, so they refuse it and `auto` hands
/// the model to Core.
#[test]
fn other_strategies_leave_action_constraints_to_core() {
    for strategy in [Strategy::auto(1), Strategy::compiled(1)] {
        let mut rows: Vec<Row> = Vec::new();
        let outcome = symbolic::check(&request("ActionCounts", strategy), &mut |row| {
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

fn path(model: &str, bound: u32, k_induction: Option<u32>) -> Row {
    let strategy = Strategy::symbolic_path(vec![bound], k_induction, PathReceipt::default());
    let mut rows: Vec<Row> = Vec::new();
    symbolic::check(&request(model, strategy), &mut |row| rows.push(row.clone())).unwrap();
    rows.pop().expect("a row")
}

/// The path strategy finds what TLC finds, within its bound.
#[test]
fn symbolic_path_applies_action_constraints() {
    // TLC reaches the violation of each of these at this depth.
    for (model, states) in [
        ("ActionWitness", 3),
        ("ActionRejectedState", 4),
        ("ActionUnchanged", 7),
    ] {
        let row = path(model, states - 1, None);
        assert_eq!(
            row.get("verdict"),
            Some(&Json::from("invariant-violation")),
            "{model}: {row:?}"
        );
        assert_eq!(
            row.get("path_depth"),
            Some(&Json::from(u64::from(states - 1))),
            "{model}: {row:?}"
        );
        assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        let row = path(model, states - 2, None);
        assert_eq!(row.get("verdict"), Some(&Json::from("bounded-safe")));
    }
    // Rejected steps reach no layer. `x = 2` only has a rejected step, so no
    // execution is longer, and it is no deadlock.
    for (model, verdict) in [
        ("ActionCounts", "bounded-safe"),
        ("ActionNoDeadlock", "executions-too-short"),
    ] {
        let row = path(model, 12, None);
        assert_eq!(
            row.get("verdict"),
            Some(&Json::from(verdict)),
            "{model}: {row:?}"
        );
    }
}

/// An unsafe state that only a rejected step reaches is still a step the
/// induction has to exclude.
#[test]
fn induction_reads_rejected_successors() {
    let folder = std::env::temp_dir().join(format!("dive-action-induction-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(
        folder.join("Step.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Small\nACTION_CONSTRAINT Allowed\n\
         CHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    // `x = 3` is unreachable and safe; its only step that leaves `Small` is
    // rejected. Without it the step is inductive.
    for (jump, verdict) in [
        ("x = 3 /\\ x' = 9", "induction-inconclusive"),
        ("x = 3 /\\ x' = 2", "inductive-safety"),
    ] {
        std::fs::write(
            folder.join("Step.tla"),
            format!(
                "---- MODULE Step ----\nEXTENDS Naturals\nVARIABLE x\n\
                 TypeOK == x \\in 0..9\nSmall == x < 9\nInit == x = 0\n\
                 Next == \\/ x < 2 /\\ x' = x + 1\n        \\/ {jump}\n\
                 Allowed == x' < 9\n====\n"
            ),
        )
        .unwrap();
        let request = CheckRequest::new(
            folder.join("Step.tla"),
            folder.join("Step.cfg"),
            Strategy::symbolic_path(vec![4], Some(1), PathReceipt::default()),
        );
        let mut rows: Vec<Row> = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let row = rows.pop().expect("a row");
        assert_eq!(row.get("verdict"), Some(&Json::from(verdict)), "{row:?}");
    }
    std::fs::remove_dir_all(&folder).unwrap();
}
