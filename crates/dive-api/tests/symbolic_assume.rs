//! An `ASSUME` under a safety `SPECIFICATION` can fail before the search.
//! Verify that the first failed premise ends the check.

use std::path::PathBuf;

use dive_api::symbolic::{CheckRequest, Outcome, PathReceipt, Revision, Status, Strategy, check};
use serde_json::Value;

type Checked = Result<(), Box<dyn std::error::Error>>;

const MACHINES: &str = r#"---- MODULE Machines ----
EXTENDS Naturals, FiniteSets
CONSTANTS Ids, Limit
ASSUME ASSUMPTION
VARIABLE mode
Table == mode \in [Ids -> {"off", "on"}]
Init == mode = [i \in Ids |-> "off"]
Next == \E i \in Ids : mode[i] = "off" /\ mode' = [mode EXCEPT ![i] = "on"]
Spec == Init /\ [][Next]_mode
====
"#;

const CONFIG: &str = "CONSTANTS\n Ids = {a, b}\n Limit = 2\nSPECIFICATION Spec\n\
    INVARIANT Table\nCHECK_DEADLOCK FALSE\n";

/// The status and the one row of `strategy` with `ASSUME assumption`.
fn run(
    name: &str,
    assumption: &str,
    strategy: Strategy,
) -> Result<(Status, Value), Box<dyn std::error::Error>> {
    let folder: PathBuf =
        std::env::temp_dir().join(format!("dive-assume-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let module = folder.join("Machines.tla");
    let config = folder.join("Machines.cfg");
    std::fs::write(&module, MACHINES.replace("ASSUMPTION", assumption))?;
    std::fs::write(&config, CONFIG)?;
    let mut rows = Vec::new();
    let outcome = check(&CheckRequest::new(module, config, strategy), &mut |row| {
        rows.push(row.dumps().unwrap_or_default());
    });
    let _ = std::fs::remove_dir_all(&folder);
    let Outcome::Done(status) = outcome? else {
        return Err("no status".into());
    };
    assert_eq!(rows.len(), 1, "{rows:?}");
    Ok((status, serde_json::from_str(&rows[0])?))
}

fn strategies() -> [(&'static str, Strategy); 2] {
    [
        ("finite", Strategy::FiniteInduction),
        ("occupancy", Strategy::occupancy(None)),
    ]
}

#[test]
fn a_true_assumption_and_a_specification_are_checked() -> Checked {
    for (name, strategy) in strategies() {
        let (status, row) = run(&format!("true-{name}"), "Limit \\in Nat", strategy)?;
        assert_eq!(status, Status::Success, "{name}: {row}");
    }
    Ok(())
}

#[test]
fn a_false_or_unevaluable_assumption_is_an_assumption_failure() -> Checked {
    // `Limit = {}` compares a number with a set, which TLC cannot evaluate.
    for (case, assumption) in [("false", "Limit > 2"), ("error", "Limit = {}")] {
        for (name, strategy) in strategies() {
            let (status, row) = run(&format!("{case}-{name}"), assumption, strategy)?;
            assert_eq!(status, Status::Violation, "{name} {case}: {row}");
            assert_eq!(row["verdict"], "assumption-failure", "{name} {case}: {row}");
        }
    }
    Ok(())
}

/// A limit of dive decides nothing about the assumption, so it is no
/// violation: a set too large for the memory limit stops the check, and
/// one with more elements than dive ever lists is a refusal.
#[test]
fn an_assumption_over_a_limit_of_dive_is_no_violation() -> Checked {
    for (case, range, ended, verdict, reason) in [
        ("memory", "1..9", Status::Stopped, "stopped", "memory limit"),
        (
            "elements",
            "1..99",
            Status::Unsupported,
            "unsupported",
            "enumeration limit",
        ),
    ] {
        let assumption = format!("Cardinality([1..9 -> {range}] \\cup {{<<1>>}}) > 0");
        for (name, strategy) in strategies() {
            let (status, row) = run(&format!("{case}-{name}"), &assumption, strategy)?;
            assert_eq!(status, ended, "{name} {case}: {row}");
            assert_eq!(row["verdict"], verdict, "{name} {case}: {row}");
            let text = row["reason"].as_str().unwrap_or_default();
            assert!(text.contains(reason), "{name} {case}: {row}");
        }
    }
    Ok(())
}

/// The assumption is read with the revision's module search directories, as
/// the rest of the model is.
#[test]
fn an_assumption_over_a_module_on_the_search_path_is_checked() -> Checked {
    for (name, strategy) in strategies() {
        let folder: PathBuf =
            std::env::temp_dir().join(format!("dive-assume-path-{name}-{}", std::process::id()));
        let library = folder.join("library");
        std::fs::create_dir_all(&library)?;
        std::fs::write(
            library.join("Bounds.tla"),
            "---- MODULE Bounds ----\nBound == 3\n====\n",
        )?;
        let module = folder.join("Machines.tla");
        let config = folder.join("Machines.cfg");
        let text = MACHINES
            .replace("EXTENDS Naturals", "EXTENDS Naturals, Bounds")
            .replace("ASSUMPTION", "Limit < Bound");
        std::fs::write(&module, text)?;
        std::fs::write(&config, CONFIG)?;
        let mut request = CheckRequest::new(module, config, strategy);
        request.revisions[0].module_paths = vec![library];
        let mut rows = Vec::new();
        let outcome = check(&request, &mut |row| {
            rows.push(row.dumps().unwrap_or_default());
        });
        let _ = std::fs::remove_dir_all(&folder);
        assert_eq!(outcome?, Outcome::Done(Status::Success), "{name}: {rows:?}");
    }
    Ok(())
}

/// A named assumption is checked before the assumption following it. An
/// evaluation error under a short-circuited arm is never observed.
#[test]
fn behavior_models_report_the_first_assumption_that_fails() -> Checked {
    for (name, strategy) in [
        ("search", Strategy::Symbolic),
        ("compiled", Strategy::compiled(1)),
        (
            "path",
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ),
    ] {
        for (case, condition, class) in [
            (
                "false",
                "First == Limit > 2\nASSUME 1 \\div 0 = 0",
                "TLC_ASSUMPTION_FALSE",
            ),
            (
                "error",
                r"Limit \div 0 = 1",
                "TLC_ASSUMPTION_EVALUATION_ERROR",
            ),
        ] {
            let (status, row) = run(&format!("{case}-{name}"), condition, strategy.clone())?;
            assert_eq!(status, Status::Violation, "{name} {case}: {row}");
            assert_eq!(row["verdict"], "assumption-failure", "{row}");
            assert_eq!(row["error_class"], class, "{row}");
            assert!(row["trace"].is_null(), "{row}");
        }
        let (status, row) = run(
            &format!("skipped-{name}"),
            r"Limit = 2 \/ Limit \div 0 = 1",
            strategy,
        )?;
        assert_eq!(status, Status::Success, "{name}: {row}");
    }
    Ok(())
}

/// Each revision checks its own premises in both profiles, including after
/// a successful first check that reads the same constant.
#[test]
fn a_recheck_reports_its_own_failed_assumption() -> Checked {
    let folder = std::env::temp_dir().join(format!("dive-assume-edit-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let module = folder.join("Machines.tla");
    let config = folder.join("Machines.cfg");
    let edit = folder.join("Edit.cfg");
    std::fs::write(&module, MACHINES.replace("ASSUMPTION", "Limit = 2"))?;
    std::fs::write(&config, CONFIG)?;
    std::fs::write(&edit, CONFIG.replace("Limit = 2", "Limit = 1"))?;
    for compat_tlc in [false, true] {
        let mut request = CheckRequest::new(module.clone(), config.clone(), Strategy::Symbolic);
        request.compat_tlc = compat_tlc;
        request.revisions.push(Revision::new(&module, &edit));
        let mut rows = Vec::new();
        let outcome = check(&request, &mut |row| rows.push(row.clone()))?;
        assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
        assert_eq!(rows.len(), 2);
        assert_eq!(
            rows[0]
                .get("verdict")
                .and_then(dive_api::symbolic::Json::as_str),
            Some("success")
        );
        assert_eq!(
            rows[1]
                .get("error_class")
                .and_then(dive_api::symbolic::Json::as_str),
            Some("TLC_ASSUMPTION_FALSE")
        );
    }
    std::fs::remove_dir_all(folder)?;
    Ok(())
}

/// A refusal on a mixed comparison does not prove a premise false.
#[test]
fn an_unconfirmed_comparison_keeps_the_refusal() -> Checked {
    let (status, row) = run("mixed", r#"{1, "one"} = {}"#, Strategy::Symbolic)?;
    assert_eq!(status, Status::Unsupported, "{row}");
    assert!(row["error_class"].is_null(), "{row}");
    Ok(())
}

#[test]
fn assumptions_compare_the_value_of_a_base_prefixed_literal() -> Checked {
    for (name, assumption) in [
        ("hex", r"\h1F = 31"),
        ("binary", r"\b11111 = \O37"),
        ("large", r"\h80000000 = 2147483648"),
    ] {
        let (status, row) = run(name, assumption, Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{name}: {row}");
    }
    let (status, row) = run("false-hex", r"\h1F = 32", Strategy::Symbolic)?;
    assert_eq!(status, Status::Violation, "{row}");
    assert_eq!(row["error_class"], "TLC_ASSUMPTION_FALSE");
    Ok(())
}
