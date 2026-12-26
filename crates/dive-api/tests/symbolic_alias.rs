//! `ALIAS` and `VIEW` in a symbolic check (#1984), against the pinned TLC's
//! goldens.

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
fn an_alias_leaves_the_verdict_and_counts_tlc_reports() {
    for model in ["AliasHolds", "AliasViolation"] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-alias/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-alias/specifications/{model}/{model}.cfg.json"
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
        let Outcome::Done(status) = outcome else {
            panic!("{model}: {outcome:?}");
        };
        let row = rows.last().unwrap();
        let Some(Json::Str(verdict)) = row.get("verdict") else {
            panic!("{model}: {row:?}");
        };
        // The harness calls an invariant violation a safety violation.
        let harness = match verdict.as_str() {
            "invariant-violation" => "safety-violation",
            other => other,
        };
        assert_eq!(expected["verdict"], harness, "{model}: {row:?}");
        assert_eq!(
            expected["exit_code"],
            exit.code(status, ExitConvention::Tlc),
            "{model}"
        );
        assert_eq!(
            row.get("not_applied"),
            Some(&Json::Array(vec![Json::from("ALIAS")])),
            "{model}"
        );
        if verdict == "success" {
            let distinct = expected["counts"]["distinct_states"].as_u64().unwrap();
            assert_eq!(row.get("distinct"), Some(&Json::from(distinct)), "{model}");
        }
    }
}

/// TLC under `VIEW Parity` visits two views and reports success. The check
/// visits every state and reports what TLC reports without the `VIEW`.
#[test]
fn a_view_does_not_hide_a_state_from_the_check() {
    let golden = |model: &str| {
        let text = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-alias/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        serde_json::from_str::<serde_json::Value>(&text).unwrap()["result"].take()
    };
    assert_eq!(golden("ViewHides")["verdict"], "success");
    assert_eq!(golden("ViewNone")["verdict"], "safety-violation");
    let directory = repository("conformance/corpus/symbolic-alias/specifications/ViewHides");
    let mut request = CheckRequest::new(
        directory.join("ViewHides.tla"),
        directory.join("ViewHides.cfg"),
        Strategy::Symbolic,
    );
    let mut rows: Vec<Row> = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
    let row = rows.last().unwrap();
    assert_eq!(row.get("verdict"), Some(&Json::from("invariant-violation")));
    assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
    assert_eq!(
        row.get("not_applied"),
        Some(&Json::Array(vec![Json::from("VIEW")]))
    );

    request.compat_tlc = true;
    rows.clear();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    assert_eq!(outcome, Outcome::Done(Status::Unsupported), "{rows:?}");
}

/// A view that computes is evaluated on each state: one that always has a
/// value changes nothing, and one that fails, as TLC reports it, is not
/// answered.
#[test]
fn a_computed_view_is_evaluated_on_every_state() {
    let golden = |model: &str| {
        let text = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-alias/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        serde_json::from_str::<serde_json::Value>(&text).unwrap()["result"].take()
    };
    assert_eq!(golden("ViewComputed")["verdict"], "success");
    assert_eq!(golden("ViewFails")["verdict"], "evaluation-error");
    for strategy in [Strategy::Symbolic, Strategy::auto(1), Strategy::compiled(1)] {
        for model in ["ViewComputed", "ViewFails"] {
            let directory = repository(&format!(
                "conformance/corpus/symbolic-alias/specifications/{model}"
            ));
            let request = CheckRequest::new(
                directory.join(format!("{model}.tla")),
                directory.join(format!("{model}.cfg")),
                strategy.clone(),
            );
            let mut rows: Vec<Row> = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            if model == "ViewComputed" {
                // `Small` fails at the fourth state, which TLC never reaches.
                assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
            } else {
                assert!(
                    matches!(
                        outcome,
                        Outcome::UseCore { .. } | Outcome::Done(Status::Unsupported)
                    ),
                    "{outcome:?} {rows:?}"
                );
            }
        }
    }
}

/// TLC ends with an error when the `VIEW` fails on a state, so no strategy
/// reports success for one: a search evaluates it and refuses where it has no
/// value, and `auto` then hands the model to Core.
#[test]
fn a_view_that_could_fail_is_not_answered() {
    let folder = std::env::temp_dir().join(format!("dive-partial-view-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let views = [
        "10 \\div x",
        "10 \\div (3 - x)",
        "x'",
        "[]x",
        "[i \\in {1} |-> i][x]",
        "CHOOSE i \\in {} : TRUE",
        "{x, \"a\"}",
        "x + TRUE",
        "<<x, Ratio>>",
    ];
    let module = |view: &str| {
        format!(
            "---- MODULE Partial ----\nEXTENDS Naturals\nVARIABLE x\n\
             TypeOK == x \\in 0..3\nInit == x = 0\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE 0\n\
             Ratio == 10 \\div x\nShown == {view}\n====\n"
        )
    };
    std::fs::write(
        folder.join("Partial.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nVIEW Shown\n",
    )
    .unwrap();
    for view in views {
        std::fs::write(folder.join("Partial.tla"), module(view)).unwrap();
        for strategy in [Strategy::Symbolic, Strategy::auto(1), Strategy::compiled(1)] {
            let request = CheckRequest::new(
                folder.join("Partial.tla"),
                folder.join("Partial.cfg"),
                strategy,
            );
            let mut rows: Vec<Row> = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            assert!(
                matches!(
                    outcome,
                    Outcome::UseCore { .. } | Outcome::Done(Status::Unsupported)
                ),
                "{view}: {outcome:?} {rows:?}"
            );
        }
    }
    // A view that computes, and has a value in every reachable state, is
    // checked by the searches and does not show in their rows.
    for view in [
        "<<x, [seen |-> x, tag |-> \"t\"]>>",
        "[i \\in {1, 2} |-> (x + i) \\div 2]",
        "IF x = 0 THEN 0 ELSE 10 \\div x",
    ] {
        std::fs::write(folder.join("Partial.tla"), module(view)).unwrap();
        for strategy in [Strategy::Symbolic, Strategy::auto(1), Strategy::compiled(1)] {
            let request = CheckRequest::new(
                folder.join("Partial.tla"),
                folder.join("Partial.cfg"),
                strategy,
            );
            let mut rows: Vec<Row> = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            assert_eq!(outcome, Outcome::Done(Status::Success), "{view}: {rows:?}");
            assert!(
                !format!("{rows:?}").contains("VIEW expression"),
                "{view}: {rows:?}"
            );
        }
    }
    std::fs::remove_dir_all(&folder).unwrap();
}

/// TLC evaluates the `VIEW` on the states it fingerprints, so one that fails
/// only on a state a constraint excludes leaves its check successful.
#[test]
fn a_view_is_not_evaluated_on_an_excluded_state() {
    for model in ["ViewConstrained", "ViewActionConstrained"] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-alias/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-alias/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        assert_eq!(golden["result"]["verdict"], "success", "{model}");
        let request = CheckRequest::new(
            directory.join(format!("{model}.tla")),
            directory.join(format!("{model}.cfg")),
            Strategy::Symbolic,
        );
        let mut rows: Vec<Row> = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        assert_eq!(outcome, Outcome::Done(Status::Success), "{model}: {rows:?}");
        let distinct = golden["result"]["counts"]["distinct_states"]
            .as_u64()
            .unwrap();
        assert_eq!(
            rows.last().unwrap().get("distinct"),
            Some(&Json::from(distinct)),
            "{model}"
        );
    }
}

/// The mutant of the above: the same excluded step, with another step that
/// reaches the state the `VIEW` fails on.
#[test]
fn a_view_is_evaluated_on_a_state_an_accepted_step_also_reaches() {
    let folder = std::env::temp_dir().join(format!("dive-admitted-view-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(
        folder.join("Both.tla"),
        "---- MODULE Both ----\nEXTENDS Naturals\nVARIABLE x\nTypeOK == x \\in 0..3\n\
         Init == x = 0\nNext == x < 2 /\\ x' \\in {x + 1, 2}\n\
         Skip == x = 0 \\/ x' # 2\nShown == 10 \\div (2 - x)\n====\n",
    )
    .unwrap();
    std::fs::write(
        folder.join("Both.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nACTION_CONSTRAINT Skip\nVIEW Shown\n\
         CHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let request = CheckRequest::new(
        folder.join("Both.tla"),
        folder.join("Both.cfg"),
        Strategy::Symbolic,
    );
    let mut rows: Vec<Row> = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
    assert_eq!(outcome, Outcome::Done(Status::Unsupported), "{rows:?}");
}

#[test]
fn a_computed_view_checks_only_configured_components() {
    let folder = std::env::temp_dir().join(format!("dive-view-binding-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let module = folder.join("Bound.tla");
    let config = folder.join("Bound.cfg");
    std::fs::write(
        &module,
        r"---- MODULE Bound ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
TypeOK == x \in 0..2
D == 1 \div 0
E == x + 1
Shown == <<x + 1, [tag |-> D]>>
====",
    )
    .unwrap();
    for (binding, expected) in [
        ("CONSTANT D = 1", Status::Success),
        ("CONSTANT D <- E", Status::Success),
        ("", Status::Unsupported),
    ] {
        std::fs::write(
            &config,
            format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nVIEW Shown\n{binding}\n"),
        )
        .unwrap();
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let request = CheckRequest::new(module.clone(), config.clone(), strategy);
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            assert_eq!(outcome, Outcome::Done(expected), "{binding}: {rows:?}");
            let row = rows.last().unwrap();
            if expected == Status::Success {
                assert_eq!(row.get("distinct"), Some(&Json::from(3_u64)));
            } else {
                assert!(
                    row.get("reason")
                        .and_then(Json::as_str)
                        .is_some_and(|r| r.contains("division by zero")),
                    "{row:?}"
                );
            }
        }
    }
    std::fs::remove_dir_all(folder).unwrap();
}
