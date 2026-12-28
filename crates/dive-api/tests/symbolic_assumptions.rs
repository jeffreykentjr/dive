//! Specifications that assume more of whole behaviors than fairness, against the
//! pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::Path;

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Outcome, PathReceipt, ProofKey, Strategy,
};

/// Checks `case`, a configuration of the corpus, with `symbolic`,
/// `compiled` and `symbolic-path`: TLC's exit code and distinct states, and for a violation
/// a trace that independent replay accepts.
fn agrees(corpus: &str, model: &str, config: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let case = format!("{corpus}/specifications/{model}/{config}.cfg");
    let file = root.join(format!("golden/tlc-2026.10.06.014338/{case}.json"));
    let golden: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    let golden = &golden["result"];
    let config = root.join("corpus").join(&case);
    let module = config.with_file_name(format!("{model}.tla"));
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![12], None, PathReceipt::default()),
    ] {
        let counted = !matches!(strategy, Strategy::SymbolicPath { .. });
        let at = format!("{case} {}", strategy.name());
        let mut request = CheckRequest::new(module.clone(), config.clone(), strategy);
        request.proof_key = ProofKey::None;
        let mut exit = ExitStatus::default();
        let mut last = None;
        let outcome = symbolic::check(&request, &mut |row| {
            exit.observe(row);
            last = Some(row.clone());
        })
        .unwrap();
        let row: serde_json::Value =
            serde_json::from_str(&last.expect("a row").dumps().unwrap()).unwrap();
        let Outcome::Done(status) = outcome else {
            panic!("{at}: {outcome:?} {row}");
        };
        let code = u64::from(exit.code(status, ExitConvention::Tlc));
        assert_eq!(Some(code), golden["exit_code"].as_u64(), "{at}: {row}");
        if code != 0 {
            assert_eq!(row["trace_validated"], true, "{at}: {row}");
        } else if counted {
            let distinct = &golden["counts"]["distinct_states"];
            assert_eq!(&row["distinct"], distinct, "{at}: {row}");
        }
    }
}

/// `<>[][A]_v`, `c => WF_v(A)` and `\A i, j : i # j => SF_v(A)`. Each property
/// that holds is violated by a behavior the assumption excludes, which the
/// configuration without it, or with a weaker one, reports.
#[test]
fn a_property_is_checked_under_every_assumption() {
    for config in [
        "Settled",
        "Unsettled",
        "Stopped",
        "Conditional",
        "Unconditional",
        "Weak",
        "Strong",
        "Unsafe",
    ] {
        agrees("symbolic-assumptions", "Settle", config);
    }
}

/// `P'` in an action is one test of the next state.
#[test]
fn a_primed_predicate_guards_a_step() {
    for config in ["Holds", "Broken"] {
        agrees("symbolic-primed-guard", "Bound", config);
    }
}
