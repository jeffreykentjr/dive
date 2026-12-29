//! Simulation expands the one action it drew, so a step of its trace is a
//! step of `Next` although another action has no value on the source (#2702).
//! A breadth-first search expands every action and ends at the error, so the
//! same word without the record of simulation is refuted.

use std::sync::Arc;

use dive_trace::{Session, TraceDoc, Validation};
use serde_json::json;

type Checked<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn verdict(definitions: &str, xs: &[i64], simulation: bool, compat: bool) -> Checked<Validation> {
    let source = format!(
        "---- MODULE S ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n{definitions}\n====\n"
    );
    let analysis = dive_sema::analyze_source("S.tla", &source, &dive_sema::Options::default());
    assert!(
        analysis.accepted(),
        "{source}: {:?}",
        analysis.diagnostics()
    );
    let config = dive_config::parse("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")
        .into_config()
        .ok_or("config")?;
    let options = if compat {
        dive_eval::Options::tlc()
    } else {
        dive_eval::Options::dive()
    };
    let recipe =
        dive_model::Recipe::new(Arc::new(dive_ir::lower(&analysis)?), config, options, false);
    let mut doc = TraceDoc::behavior(xs.iter().map(|x| json!({ "x": x })).collect())?;
    if simulation {
        doc = doc.with_simulation();
    }
    Ok(Session::new(recipe, None).read(&doc).0.validation)
}

/// Each has an action without a value at `x = 1`, before or beside the one
/// that gives `x' = 2`.
const FAILING: [&str; 5] = [
    "A == x = 1 /\\ x' = 1 \\div 0\nB == x < 3 /\\ x' = x + 1\nNext == A \\/ B",
    "Next == (x = 1 /\\ x' = 1 \\div 0) \\/ x' = x + 1",
    "Next == (1 \\div (1 - x) > 5 /\\ x' = 7) \\/ x' = x + 1",
    "Next == \\E i \\in 1..3 : x' = i + 0 * (1 \\div (i - x)) \\/ x' = x + 1",
    "D(i) == x' = x + 0 * (1 \\div ((x - i) * (x - i))) + 1\nNext == \\E i \\in 1..2 : D(i)",
];

#[test]
fn a_simulated_step_of_one_action_stands_beside_the_error_of_another() -> Checked {
    for next in FAILING {
        for compat in [false, true] {
            assert_eq!(
                verdict(next, &[0, 1, 2], true, compat)?,
                Validation::Valid,
                "{next}"
            );
            let searched = verdict(next, &[0, 1, 2], false, compat)?;
            assert!(
                matches!(searched, Validation::Invalid(_)),
                "{next}: {searched:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn a_step_that_no_action_gives_is_never_confirmed() -> Checked {
    for next in FAILING {
        for compat in [false, true] {
            let beside = verdict(next, &[0, 1, 5], true, compat)?;
            let Validation::Unsupported(reason) = &beside else {
                return Err(format!("{next}: {beside:?}").into());
            };
            assert!(
                reason.contains("no action of Next gives the step into state 2"),
                "{reason}"
            );
        }
    }
    // Every action has a value at `x = 0`.
    for next in FAILING {
        let forged = verdict(next, &[0, 5], true, false)?;
        assert!(
            matches!(forged, Validation::Invalid(_)),
            "{next}: {forged:?}"
        );
    }
    Ok(())
}

/// The error is in the only action that could give the step, after the
/// successor or before it.
#[test]
fn an_action_gives_the_successors_before_its_own_error() -> Checked {
    let next = "Next == \\E i \\in 0..x + 2 : x' = i + 0 * (1 \\div (1 - i))";
    assert_eq!(verdict(next, &[0, 0], true, false)?, Validation::Valid);
    let after = verdict(next, &[0, 2], true, false)?;
    assert!(matches!(after, Validation::Unsupported(_)), "{after:?}");
    Ok(())
}
