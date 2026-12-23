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

/// TLC ends with an error when the `VIEW` fails on a state. The strategies do
/// not evaluate it, so a view that could fail is refused, and `auto` hands
/// the model to Core.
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
        for strategy in [Strategy::Symbolic, Strategy::auto(1)] {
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
    // A tuple and a record of variables cannot fail.
    std::fs::write(
        folder.join("Partial.tla"),
        module("<<x, [seen |-> x, tag |-> \"t\"]>>"),
    )
    .unwrap();
    let request = CheckRequest::new(
        folder.join("Partial.tla"),
        folder.join("Partial.cfg"),
        Strategy::Symbolic,
    );
    let outcome = symbolic::check(&request, &mut |_| {}).unwrap();
    assert_eq!(outcome, Outcome::Done(Status::Success));
    std::fs::remove_dir_all(&folder).unwrap();
}
