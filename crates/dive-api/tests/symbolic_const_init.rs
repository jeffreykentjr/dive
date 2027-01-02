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

/// The family and each member use the selected roles even when the
/// configuration names neither of them.
#[test]
fn selected_predicates_apply_to_the_whole_family() {
    let model = "ConstViolated";
    let config = std::env::temp_dir().join(format!("dive-family-{}.cfg", std::process::id()));
    std::fs::write(
        &config,
        "CONSTANT Limit = 3\nINVARIANT TypeOK\nINVARIANT Bounded\n",
    )
    .unwrap();
    let mut request = CheckRequest::new(
        directory(model).join("ConstViolated.tla"),
        config.clone(),
        Strategy::Symbolic,
    );
    request.const_init = Some("ConstInit".to_owned());
    let output = config.with_extension("run");
    request.run_dir = Some(output.clone());
    request.revisions[0].predicates.init = Some("Init".to_owned());
    request.revisions[0].predicates.next = Some("Next".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    std::fs::remove_file(config).unwrap();
    assert!(output.join("violation.json").exists(), "{rows:?}");
    assert!(!output.join("violation2.json").exists());
    std::fs::remove_dir_all(output).unwrap();
    assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
    let [row] = rows.as_slice() else {
        panic!("expected one family result: {rows:?}");
    };
    assert_eq!(number(row, "depth"), golden(model)["counts"]["depth"]);
    assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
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
    check_configured(name, &format!("CONSTANT N\n{body}"), "", mode)
}

/// Checks the module `body`, which declares its constants, with `entries`
/// added to the configuration.
fn check_configured(name: &str, body: &str, entries: &str, mode: Mode) -> (Status, Row) {
    let directory = std::env::temp_dir().join(format!(
        "dive-const-init-test-{name}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&directory).unwrap();
    let module = directory.join(format!("{name}.tla"));
    let config = directory.join(format!("{name}.cfg"));
    std::fs::write(
        &module,
        format!("---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(
        &config,
        format!("{entries}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n"),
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

/// `N = 0` has no initial state. Pinned TLC, with `N` a variable, generates
/// two states and finds one.
const ONE_EMPTY: &str = "ConstInit == N \\in 0..1
Init == x \\in 1..N
Next == UNCHANGED x
TypeOK == x \\in 0..1";

#[test]
fn a_member_without_initial_states_adds_nothing_to_the_family() {
    let body = format!("{ONE_EMPTY}\nInv == TRUE");
    let (status, row) = check_source("Empty", &body, Mode::Search);
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(number(&row, "distinct"), 1);
    assert_eq!(number(&row, "generated"), 2);
    assert_eq!(number(&row, "depth"), 1);
    assert_eq!(number(&row, "instances"), 2);

    let body = format!("{ONE_EMPTY}\nInv == x # 1");
    let (status, row) = check_source("EmptyAndViolated", &body, Mode::Search);
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(number(&row, "depth"), 1);
    assert_eq!(row.get("shortest"), Some(&Json::from(true)));
    assert_eq!(
        row.get("constants").and_then(|c| c.get("N")),
        Some(&Json::from(1_u64))
    );
}

/// `N = 0` takes a choice among members of two kinds, which no strategy orders.
const ONE_REFUSED: &str = "ConstInit == N \\in 0..1
Init == x = 1
Next == x' = IF N = 0 THEN (CHOOSE v \\in {1, TRUE} : TRUE) ELSE x
TypeOK == x \\in 0..1";

#[test]
fn a_refused_member_keeps_the_family_from_succeeding() {
    let body = format!("{ONE_REFUSED}\nInv == TRUE");
    let (status, row) = check_source("Refused", &body, Mode::Search);
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(row.get("verdict"), Some(&Json::from("unsupported")));
    assert_eq!(
        row.get("reason"),
        Some(&Json::from("incomparable finite values"))
    );
    assert_eq!(
        row.get("constants").and_then(|c| c.get("N")),
        Some(&Json::from(0_u64))
    );

    let body = format!("{ONE_REFUSED}\nInv == x # 1");
    let (status, row) = check_source("RefusedAndViolated", &body, Mode::Search);
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("shortest"), Some(&Json::from(false)));
}

/// `N = 0` takes an unbounded `CHOOSE`, where TLC stops with an evaluation
/// error. `N = 1` never reads it.
#[test]
fn a_member_that_reads_an_unbounded_choice_gives_its_error() {
    let choice = "(CHOOSE v : v \\notin 0..1)";
    let body = ONE_REFUSED.replace("(CHOOSE v \\in {1, TRUE} : TRUE)", choice);
    assert!(body.contains(choice));
    let (status, row) = check_source("Unbounded", &format!("{body}\nInv == TRUE"), Mode::Search);
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("verdict"), Some(&Json::from("evaluation-error")));
    assert_eq!(row.get("tlc_exit_status"), Some(&Json::from(75_u64)));
    assert_eq!(row.get("reason"), Some(&Json::from("unbounded CHOOSE")));
    assert_eq!(
        row.get("constants").and_then(|c| c.get("N")),
        Some(&Json::from(0_u64))
    );
    let body = body.replace("0..1\nInit", "1..1\nInit");
    let (status, row) = check_source("Bounded", &format!("{body}\nInv == TRUE"), Mode::Search);
    assert_eq!(status, Status::Success, "{row:?}");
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

/// Counts up to `N`; `Inv` holds only while `N <= 2`.
const COUNTER: &str = "Init == x = 0
Next == x' = IF x < N THEN x + 1 ELSE x
TypeOK == x \\in 0..5
Inv == x < 3";

/// `ConstInit`, its conjuncts and what they read are the definitions the
/// configuration substitutes for them, as TLC reads them.
#[test]
fn a_family_is_read_through_the_configuration_substitutions() {
    let bounds = "Narrow == N \\in 1..2\nWide == N \\in 1..5";
    for (name, const_init, entry) in [
        ("Conjunct", "ConstInit == Narrow", "CONSTANT Narrow <- Wide"),
        ("Root", "ConstInit == Narrow", "CONSTANT ConstInit <- Wide"),
        (
            "Filter",
            "Small == N <= 2\nConstInit == N \\in 1..5 /\\ Small",
            "CONSTANT Small <- Any\n",
        ),
    ] {
        let body = format!("CONSTANT N\n{bounds}\nAny == TRUE\n{const_init}\n{COUNTER}");
        let (status, row) = check_configured(name, &body, entry, Mode::Search);
        assert_eq!(status, Status::Violation, "{name}: {row:?}");
        assert_eq!(number(&row, "instances"), 5, "{name}");
        assert_eq!(
            row.get("constants").and_then(|c| c.get("N")),
            Some(&Json::from(3_u64)),
            "{name}"
        );
    }
    let body = format!("CONSTANT N\n{bounds}\nConstInit == Wide\n{COUNTER}");
    let (status, row) =
        check_configured("Narrowed", &body, "CONSTANT Wide <- Narrow", Mode::Search);
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(number(&row, "instances"), 2);
}

/// A substituted domain that reads a constant bounded later would see its
/// placeholder and cut the family.
#[test]
fn a_substituted_bound_that_reads_a_later_constant_is_refused() {
    let definitions = "Dom == 1..2\nOther == 1..(C + 2)";
    for (name, declared, const_init, entry) in [
        (
            "Definition",
            "CONSTANT N, C",
            "ConstInit == N \\in Dom /\\ C \\in 1..3",
            "CONSTANT Dom <- Other",
        ),
        (
            "Constant",
            "CONSTANT N, C, D",
            "ConstInit == N \\in D /\\ C \\in 1..3",
            "CONSTANT D <- Other",
        ),
    ] {
        let body = format!("{declared}\n{definitions}\n{const_init}\n{COUNTER}");
        let (status, row) = check_configured(name, &body, entry, Mode::Search);
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap();
        assert!(reason.contains("reads C"), "{name}: {reason}");
    }
    let body =
        format!("CONSTANT N, C\n{definitions}\nConstInit == C \\in 1..3 /\\ N \\in Dom\n{COUNTER}");
    let (status, row) = check_configured("Ordered", &body, "CONSTANT Dom <- Other", Mode::Search);
    assert_eq!(status, Status::Violation, "{row:?}");
    // `N` ranges over `1..(C + 2)`.
    assert_eq!(number(&row, "instances"), 12);
}

#[test]
fn a_family_keeps_the_warnings_of_its_members() {
    let body = format!("CONSTANT N\nConstInit == N \\in 1..2\nTrue == TRUE\n{COUNTER}");
    let (status, row) = check_configured("Warned", &body, "INVARIANT True", Mode::Search);
    assert_eq!(status, Status::Success, "{row:?}");
    let Some(Json::Array(warnings)) = row.get("warnings") else {
        panic!("{row:?}");
    };
    assert_eq!(warnings.len(), 1, "{warnings:?}");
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

/// The limits end the evaluation of a constant that no run finishes, whether
/// the members are being listed or checked (#2681).
#[test]
fn the_limits_stop_the_evaluation_of_constants() {
    let folder = std::env::temp_dir().join(format!("dive-family-limits-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    // Without `N` it is evaluated when the member is bound.
    let fixed = r"\A a \in 1..60000 : \A b \in 1..60000 : a + b > 0";
    let slow = r"\A a \in 1..60000 : \A b \in 1..60000 : a + b > N - N";
    for (name, bound, assumed, guard) in [
        (
            "Bound",
            format!("N \\in {{1, 2}} /\\ ({slow})"),
            "TRUE",
            "TRUE",
        ),
        ("Assume", "N \\in {1, 2}".into(), slow, "TRUE"),
        ("Guard", "N \\in {1, 2}".into(), "TRUE", fixed),
    ] {
        let module = folder.join(format!("{name}.tla"));
        std::fs::write(
            &module,
            format!(
                "---- MODULE {name} ----\nEXTENDS Integers\nCONSTANT N\nVARIABLE x\nPick == {bound}\nASSUME {assumed}\n\
                 Slow == {guard}\nInit == x = 0\nNext == Slow /\\ x < N /\\ x' = x + 1\n====\n"
            ),
        )
        .unwrap();
        let config = module.with_extension("cfg");
        std::fs::write(&config, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
        let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
        request.const_init = Some("Pick".to_owned());
        request.budget.time_limit = Some(std::time::Duration::from_millis(500));
        let started = std::time::Instant::now();
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        assert_eq!(outcome, Outcome::Done(Status::Stopped), "{name}: {rows:?}");
        let late = started.elapsed();
        assert!(
            late < std::time::Duration::from_secs(20),
            "{name}: {late:?}"
        );
    }
    std::fs::remove_dir_all(&folder).unwrap();
}
