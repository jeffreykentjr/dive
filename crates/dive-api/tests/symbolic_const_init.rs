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

use dive_api::symbolic::{self, CheckRequest, Json, Mode, Outcome, Row, Status, Strategy};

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

/// Checks the module `body` with its family `ConstInit` and the invariant `Inv`.
fn check_source(name: &str, body: &str, mode: Mode) -> (Status, Row) {
    let directory = std::env::temp_dir().join(format!(
        "dive-const-init-test-{name}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&directory).unwrap();
    let module = directory.join(format!("{name}.tla"));
    let config = directory.join(format!("{name}.cfg"));
    std::fs::write(
        &module,
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\n{body}\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
    )
    .unwrap();
    let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
    request.const_init = Some("ConstInit".to_owned());
    request.mode = mode;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    std::fs::remove_dir_all(&directory).unwrap();
    let Outcome::Done(status) = outcome else {
        panic!("{name} did not finish: {outcome:?}");
    };
    let [row] = rows.as_slice() else {
        panic!("{name}: {rows:?}");
    };
    (status, row.clone())
}

/// `N = 0` has no initial state, which the symbolic engine refuses.
const ONE_REFUSED: &str = "ConstInit == N \\in 0..1
Init == x \\in 1..N
Next == UNCHANGED x
TypeOK == x \\in 0..1";

#[test]
fn a_refused_member_keeps_the_family_from_succeeding() {
    let body = format!("{ONE_REFUSED}\nInv == TRUE");
    let (status, row) = check_source("Refused", &body, Mode::Search);
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(row.get("verdict"), Some(&Json::from("unsupported")));
    assert_eq!(
        row.get("constants").and_then(|c| c.get("N")),
        Some(&Json::from(0_u64))
    );

    let body = format!("{ONE_REFUSED}\nInv == x # 1");
    let (status, row) = check_source("RefusedAndViolated", &body, Mode::Search);
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("shortest"), Some(&Json::from(false)));
}

/// With `N = 3` the unreachable state 2 steps to a state that breaks `Inv`.
#[test]
fn an_inconclusive_member_keeps_the_family_from_being_proved() {
    let body = "ConstInit == N \\in 2..3
Init == x = 0
Next == x' = IF x < 2 THEN 1 ELSE N
TypeOK == x \\in 0..3
Inv == x # 3";
    let (status, row) = check_source("Inconclusive", body, Mode::ProveInductive);
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        row.get("constants").and_then(|c| c.get("N")),
        Some(&Json::from(3_u64))
    );
}

/// The refusal comes before any member is checked: its row is not a member's.
#[test]
fn a_family_beyond_the_limit_is_refused_before_it_runs() {
    for (name, bound) in [
        ("Wide", "N \\in 1..1000000000"),
        ("WideSubsets", "N \\subseteq 1..1000000000"),
        (
            "WideProduct",
            "N \\in {a * 1000 + b : a \\in 1..200, b \\in 1..200}",
        ),
    ] {
        let body = format!(
            "ConstInit == {bound}\nInit == x = 0\nNext == UNCHANGED x\nTypeOK == x = 0\nInv == TRUE"
        );
        let (status, row) = check_source(name, &body, Mode::Search);
        assert_eq!(status, Status::Unsupported, "{row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap();
        assert!(reason.contains("more than 10000 assignments"), "{reason}");
        assert_eq!(row.get("instances"), None);
    }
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
