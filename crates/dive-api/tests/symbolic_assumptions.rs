//! Specifications that assume more of whole behaviors than fairness, or whose
//! steps compose actions, against the pinned TLC's goldens.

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

/// Checks a configuration of the corpus with `symbolic`, `compiled` and
/// `symbolic-path`: TLC's exit code and distinct states, and for a violation a
/// trace that independent replay accepts.
fn agrees(corpus: &str, model: &str, config: &str) {
    let path = format!("conformance/corpus/{corpus}/specifications/{model}/{model}.tla");
    let module = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path);
    agrees_as(&module, corpus, model, config);
}

/// [`agrees`] for `module`, another way to write the corpus model.
fn agrees_as(module: &Path, corpus: &str, model: &str, config: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let case = format!("{corpus}/specifications/{model}/{config}.cfg");
    let file = root.join(format!("golden/tlc-2026.10.06.014338/{case}.json"));
    let golden: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    let golden = &golden["result"];
    let config = root.join("corpus").join(&case);
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![12], None, PathReceipt::default()),
    ] {
        let counted = !matches!(strategy, Strategy::SymbolicPath { .. });
        let at = format!("{case} {}", strategy.name());
        let mut request = CheckRequest::new(module.to_path_buf(), config.clone(), strategy);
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

/// `Init` written out in the specification is not the next-state relation, and
/// `[][Next]_vars` after it is not an assumption.
#[test]
fn an_initial_predicate_written_out_is_not_an_assumption() {
    let source = include_str!(
        "../../../conformance/corpus/symbolic-assumptions/specifications/Settle/Settle.tla"
    );
    let named = "Base == Init /\\ [][Next]_vars";
    let written = "Base == x = 0 /\\ y = 0 /\\ [][Next]_vars";
    assert_eq!(source.matches(named).count(), 1);
    let directory = std::env::temp_dir().join(format!("dive-assumptions-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let module = directory.join("Settle.tla");
    std::fs::write(&module, source.replace(named, written)).unwrap();
    for config in ["Settled", "Unsettled"] {
        agrees_as(&module, "symbolic-assumptions", "Settle", config);
    }
    std::fs::remove_dir_all(&directory).unwrap();
}

/// `A \cdot B`, where `B` reads operator arguments and `LET` values in the
/// state `A` leads to.
#[test]
fn a_composition_reads_the_state_between_its_actions() {
    for config in ["Holds", "Broken", "Loops", "Nested", "Scaled"] {
        agrees("symbolic-composition", "Carry", config);
    }
}

/// A conjunct after `A \cdot B` reads the state the step starts from. TLC also
/// reads it in the state between, and loses the step (D-022), so its golden for
/// the same guard inside `A` is the judge.
#[test]
fn a_conjunct_after_a_composition_reads_the_first_state() {
    let source = include_str!(
        "../../../conformance/corpus/symbolic-composition/specifications/Carry/Carry.tla"
    );
    let inside = r"(x = 2 /\ Step(1)) \cdot Step(1)";
    let after = r"(Step(1) \cdot Step(1)) /\ x = 2";
    assert_eq!(source.matches(inside).count(), 1);
    let directory = std::env::temp_dir().join(format!("dive-composition-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let module = directory.join("Carry.tla");
    std::fs::write(&module, source.replace(inside, after)).unwrap();
    agrees_as(&module, "symbolic-composition", "Carry", "Nested");
    std::fs::remove_dir_all(&directory).unwrap();
}

/// Fairness on an action of a named and an unnamed instance, and a predicate of
/// one read by `Next`.
#[test]
fn fairness_reads_the_actions_of_an_instance() {
    for config in [
        "NamedHolds",
        "NamedFails",
        "UnnamedHolds",
        "UnnamedFails",
        "StrongHolds",
        "StrongFails",
        "ReadHolds",
        "ReadFails",
    ] {
        agrees("symbolic-instance-fairness", "Shared", config);
    }
}

/// `P'` in an action is one test of the next state, and so is the comparison an
/// implication ends in.
#[test]
fn a_primed_predicate_guards_a_step() {
    for config in ["Holds", "Broken", "Implied", "ImpliedFails"] {
        agrees("symbolic-primed-guard", "Bound", config);
    }
}
