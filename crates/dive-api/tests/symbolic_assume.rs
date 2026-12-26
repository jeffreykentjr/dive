//! `ASSUME` and a safety `SPECIFICATION` under `finite-induction` and
//! `occupancy` and symbolic searches: a true assumption is checked and passed over, a false or
//! unevaluable one ends the check as it ends `dive check`.

use std::path::PathBuf;

use dive_api::symbolic::{CheckRequest, Outcome, PathReceipt, Status, Strategy, check};
use serde_json::Value;

type Checked = Result<(), Box<dyn std::error::Error>>;

const MACHINES: &str = r#"---- MODULE Machines ----
EXTENDS Naturals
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
