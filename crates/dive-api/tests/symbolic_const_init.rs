//! `--const-init` (#1974): one symbolic check over a family of constant
//! values, against the pinned TLC's goldens for the same family written with
//! its constants as variables.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, Row, Status, Strategy};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

fn directory(model: &str) -> PathBuf {
    repository("conformance/corpus/symbolic-const-init/specifications").join(model)
}

/// The pinned TLC's result for the twin of `model`.
fn golden(model: &str) -> serde_json::Value {
    let path = repository(&format!(
        "conformance/golden/tlc-2026.10.06.014338/symbolic-const-init/specifications/{model}/{model}Twin.cfg.json"
    ));
    let text = std::fs::read_to_string(path).unwrap();
    serde_json::from_str::<serde_json::Value>(&text).unwrap()["result"].take()
}

fn check(model: &str) -> (Status, Row) {
    let directory = directory(model);
    let mut request = CheckRequest::new(
        directory.join(format!("{model}.tla")),
        directory.join(format!("{model}.cfg")),
        Strategy::Symbolic,
    );
    request.const_init = Some("ConstInit".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    let Outcome::Done(status) = outcome else {
        panic!("{model} did not finish: {outcome:?}");
    };
    let [row] = rows.as_slice() else {
        panic!("{model}: {rows:?}");
    };
    (status, row.clone())
}

fn number(row: &Row, key: &str) -> u64 {
    let value = row.get(key).and_then(Json::as_int).unwrap();
    u64::try_from(value).unwrap()
}

#[test]
fn a_family_that_holds_counts_what_tlc_counts() {
    let (status, row) = check("ConstHolds");
    let expected = golden("ConstHolds");
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(expected["verdict"], "success");
    assert_eq!(
        number(&row, "distinct"),
        expected["counts"]["distinct_states"]
    );
    assert_eq!(
        number(&row, "generated"),
        expected["counts"]["states_generated"]
    );
    assert_eq!(number(&row, "depth"), expected["counts"]["depth"]);
    // Three values of `N` by three nonempty sets, less `N = 2` without "a".
    assert_eq!(number(&row, "instances"), 8);
    assert_eq!(number(&row, "excluded_by_assume"), 1);
}

/// Only the members with `N = 3` violate, so a family cut short would pass.
#[test]
fn a_violation_of_one_member_names_its_constants() {
    let (status, row) = check("ConstViolated");
    let expected = golden("ConstViolated");
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(expected["verdict"], "safety-violation");
    let ending = row
        .get("ending")
        .and_then(|ending| ending.get("name"))
        .and_then(Json::as_str);
    assert_eq!(ending, expected["violated_property"].as_str());
    assert_eq!(number(&row, "depth"), expected["counts"]["depth"]);
    assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
    assert_eq!(row.get("shortest"), Some(&Json::from(true)));
    let constants = row.get("constants").unwrap();
    assert_eq!(constants.get("N"), Some(&Json::from(3_u64)), "{row:?}");
}

#[test]
fn a_constant_without_a_bound_is_refused_by_name() {
    let directory = directory("ConstHolds");
    let mut request = CheckRequest::new(
        directory.join("ConstHolds.tla"),
        directory.join("ConstHolds.cfg"),
        Strategy::Symbolic,
    );
    request.const_init = Some("TypeOK".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    assert_eq!(outcome, Outcome::Done(Status::Unsupported), "{rows:?}");
}
