//! A model with no behavior, checked by the symbolic strategies (#2068),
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

/// The rows of a symbolic check of an assumption model and its exit code.
fn check(model: &str, strategy: Strategy) -> (Vec<Row>, u8) {
    let directory =
        repository("conformance/corpus/assumption-reporting/specifications/Assumptions");
    let request = CheckRequest::new(
        directory.join(format!("{model}.tla")),
        directory.join(format!("{model}.cfg")),
        strategy,
    );
    let mut rows = Vec::new();
    let mut exit = ExitStatus::default();
    let outcome = symbolic::check(&request, &mut |row| {
        exit.observe(row);
        rows.push(row.clone());
    })
    .unwrap();
    let Outcome::Done(status) = outcome else {
        panic!("{model} did not finish: {outcome:?}");
    };
    (rows, exit.code(status, ExitConvention::Tlc))
}

/// The pinned TLC's result for an assumption model.
fn golden(model: &str) -> serde_json::Value {
    let path = repository(&format!(
        "conformance/golden/tlc-2026.10.06.014338/assumption-reporting/specifications/Assumptions/{model}.cfg.json"
    ));
    let text = std::fs::read_to_string(path).unwrap();
    serde_json::from_str::<serde_json::Value>(&text).unwrap()["result"].take()
}

#[test]
fn models_without_behavior_agree_with_tlc() {
    for model in ["NoBehavior", "NoBehaviorFalse", "NoBehaviorError"] {
        let expected = golden(model);
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::compiled(4),
        ] {
            let (rows, code) = check(model, strategy);
            let [row] = rows.as_slice() else {
                panic!("{model}: {rows:?}");
            };
            let Some(Json::Str(verdict)) = row.get("verdict") else {
                panic!("{model}: {row:?}");
            };
            assert_eq!(expected["verdict"], verdict.as_str(), "{model}");
            assert_eq!(expected["exit_code"], code, "{model}");
            assert!(row.get("seed").and_then(Json::as_int).is_some(), "{row:?}");
            if verdict == "success" {
                assert_eq!(row.get("generated"), Some(&Json::from(0_u64)), "{model}");
                assert_eq!(row.get("depth"), Some(&Json::from(0_u64)), "{model}");
                assert_eq!(row.get("distinct"), Some(&Json::from(0_u64)), "{model}");
                assert_eq!(expected["counts"]["distinct_states"], 0, "{model}");
            }
        }
    }
}

#[test]
fn a_model_with_a_behavior_is_not_answered_by_evaluation() {
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (rows, _) = check("AllTrue", strategy);
        let [row] = rows.as_slice() else {
            panic!("{rows:?}");
        };
        assert_ne!(row.get("distinct"), Some(&Json::from(0_u64)), "{row:?}");
    }
}

/// A path receipt is evidence about a search; a model with no behavior has
/// none, so a request to verify or write one is not answered by evaluation.
#[test]
fn a_path_receipt_is_not_skipped() {
    let directory =
        repository("conformance/corpus/assumption-reporting/specifications/Assumptions");
    let file = std::env::temp_dir().join(format!(
        "dive-behaviorless-receipt-{}.json",
        std::process::id()
    ));
    for receipt in [
        PathReceipt::new(None, Some(file.clone())),
        PathReceipt::new(Some(file.clone()), None),
    ] {
        let request = CheckRequest::new(
            directory.join("NoBehavior.tla"),
            directory.join("NoBehavior.cfg"),
            Strategy::symbolic_path(vec![2], None, receipt),
        );
        let mut rows: Vec<Row> = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        assert_ne!(outcome, Outcome::Done(Status::Success), "{rows:?}");
        assert!(!file.exists(), "{rows:?}");
    }
}

#[test]
fn a_constant_random_choice_replays_in_core() {
    let directory =
        std::env::temp_dir().join(format!("dive-constant-random-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let file = directory.join("Model.tla");
    let config = directory.join("Model.cfg");
    std::fs::write(
        &file,
        r"---- MODULE Model ----
EXTENDS Naturals, TLC
CONSTANT K
Pick == RandomElement(1..1000)
ASSUME PrintT(K)
====
",
    )
    .unwrap();
    std::fs::write(&config, "CONSTANT K <- Pick\n").unwrap();
    let request = CheckRequest::new(file.clone(), config.clone(), Strategy::compiled(1));
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    assert_eq!(outcome, Outcome::Done(Status::Success), "{rows:?}");
    let [row] = rows.as_slice() else {
        panic!("{rows:?}");
    };
    let seed = i64::try_from(row.get("seed").and_then(Json::as_int).unwrap()).unwrap();
    let core = dive_api::check_file(&dive_api::CheckRequest {
        file,
        config: Some(config),
        seed: Some(seed),
        ..dive_api::CheckRequest::default()
    })
    .unwrap()
    .to_json();
    std::fs::remove_dir_all(directory).unwrap();
    let output = core["output"].as_array().unwrap();
    assert_eq!(output.len(), 1, "{core}");
    assert_eq!(
        row.get("output"),
        Some(&Json::Array(vec![Json::from(output[0].as_str().unwrap())]))
    );
}
