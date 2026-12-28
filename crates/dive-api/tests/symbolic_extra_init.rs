//! State predicates beside `Init` in a `SPECIFICATION`, against the TLC
//! goldens of `symbolic-extra-init` (#2660).

use std::path::{Path, PathBuf};

use crate::symbolic_golden;

use dive_api::symbolic::{self, CheckRequest, Json, Mode, Outcome, Row, Status, Strategy};
use symbolic_golden::{Checked, inline, number, paths, run};

const MODEL: &str = "symbolic-extra-init/specifications/ExtraInit";

fn conformance(folder: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance")
        .join(folder)
        .join(MODEL)
}

fn model(name: &str) -> (PathBuf, PathBuf) {
    let folder = conformance("corpus");
    (
        folder.join("ExtraInit.tla"),
        folder.join(format!("{name}.cfg")),
    )
}

fn golden(name: &str) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let path = conformance("golden/tlc-2026.10.06.014338").join(format!("{name}.cfg.json"));
    let document: serde_json::Value = serde_json::from_slice(&std::fs::read(path)?)?;
    Ok(document["result"].clone())
}

fn counts_match(name: &str, row: &Row, expected: &serde_json::Value) {
    for (ours, theirs) in [
        ("distinct", "distinct_states"),
        ("generated", "states_generated"),
        ("depth", "depth"),
    ] {
        assert_eq!(
            number(row, ours),
            expected["counts"][theirs].as_u64(),
            "{name} {ours}: {row:?}"
        );
    }
}

/// Before, between and after `Init` and `[][Next]_v`, through definitions,
/// nested conjunctions, fairness and an `INSTANCE`, and one no state
/// satisfies.
#[test]
fn every_state_predicate_limits_the_initial_states() -> Checked {
    for name in [
        "Print", "After", "Last", "Between", "Nested", "Outer", "Instance", "None", "False",
        "Guarded",
    ] {
        let expected = golden(name)?;
        assert_eq!(expected["verdict"], "success", "{name}");
        let (module, config) = model(name);
        for compat_tlc in [false, true] {
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let (status, row) = run(module.clone(), config.clone(), strategy, compat_tlc)?;
                assert_eq!(status, Status::Success, "{name}: {row:?}");
                counts_match(name, &row, &expected);
            }
            let (status, row) = run(module.clone(), config.clone(), paths(), compat_tlc)?;
            assert_eq!(status, Status::Success, "{name}: {row:?}");
        }
    }
    Ok(())
}

#[test]
fn a_violation_from_the_limited_initial_states_is_found() -> Checked {
    for (name, verdict) in [
        ("AfterBad", "safety-violation"),
        ("Unfair", "liveness-violation"),
    ] {
        let expected = golden(name)?;
        assert_eq!(expected["verdict"], verdict, "{name}");
        let (module, config) = model(name);
        for strategy in [Strategy::Symbolic, Strategy::compiled(1), paths()] {
            let (status, row) = run(module.clone(), config.clone(), strategy, false)?;
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        }
    }
    Ok(())
}

/// TLC reads the predicates in the order written. One without a value stops
/// it before one that no state satisfies, and so does one that reads a
/// variable no earlier predicate has assigned.
#[test]
fn a_predicate_without_a_value_is_not_passed_over() -> Checked {
    for (name, predicates) in [
        (
            "undefined",
            r"/\ x \in 0..3
        /\ 6 \div x > 7
        /\ x > 9",
        ),
        (
            "unassigned",
            r"/\ x < 2
        /\ x \in 0..3",
        ),
    ] {
        let source = format!(
            "---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeOK == x \\in 0..3
Spec == {predicates}
        /\\ [][x' = x]_x
====
"
        );
        let (core, status, row) = inline(
            &format!("extra-init-{name}"),
            &source,
            "SPECIFICATION Spec\nINVARIANT TypeOK\n",
        )?;
        assert_eq!(core["verdict"], "evaluation-error", "{name}: {core}");
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
    }
    Ok(())
}

/// `StartedLow` is inductive, and holds at first only where `Low` limits
/// `Init`.
#[test]
fn a_property_proof_starts_from_the_limited_states() -> Checked {
    for (name, proved) in [("After", true), ("Last", true), ("Print", false)] {
        let (module, config) = model(name);
        let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
        request.type_invariant = Some("TypeOK".to_owned());
        request.mode = Mode::PropertyProof {
            property: "StartedLow".to_owned(),
        };
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let row = rows.pop().ok_or("no row")?;
        assert_eq!(
            outcome == Outcome::Done(Status::Success),
            proved,
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("proof").and_then(Json::as_str) == Some("inductive-safety"),
            proved,
            "{name}: {row:?}"
        );
    }
    Ok(())
}

/// The property needs both the extra predicate, since 3 has no step, and an
/// assumption that is not a fairness condition itself.
#[test]
fn a_state_predicate_stands_beside_a_conditional_fairness_assumption() -> Checked {
    for (name, predicate, fair, verdict, expected) in [
        ("both", "x < 3", "x < 5", "success", Status::Success),
        (
            "wide",
            "x < 4",
            "x < 5",
            "liveness-violation",
            Status::Violation,
        ),
        (
            "unfair",
            "x < 3",
            "x > 5",
            "liveness-violation",
            Status::Violation,
        ),
    ] {
        let source = format!(
            "---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeOK == x \\in 0..3
Next == x \\in 1..2 /\\ x' = x - 1
Spec == /\\ x \\in 0..3
        /\\ {predicate}
        /\\ [][Next]_x
        /\\ ({fair} => WF_x(Next))
Ends == <>(x = 0)
====
"
        );
        let (core, status, row) = inline(
            &format!("extra-init-conditional-{name}"),
            &source,
            "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Ends\nCHECK_DEADLOCK FALSE\n",
        )?;
        assert_eq!(core["verdict"], verdict, "{name}: {core}");
        assert_eq!(status, expected, "{name}: {row:?}");
    }
    Ok(())
}
