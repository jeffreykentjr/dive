//! A test of the next state in an action, after every variable has a value.
//!
//! TLC then evaluates the rest of the action as one test, which gives one
//! successor or none. The counts below are TLC's. Each formula stands beside
//! one that holds in no step, or in other ones. Before the last assignment
//! such a test can give several successors, and is refused by name.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, PathReceipt, Row, Status, Strategy};
use symbolic_golden::{Checked, number, strategy};

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// `x` counts from 0 to 3 and around.
const STEP: &str = "x' = (x + 1) % 4";
/// False where `x'` is 1 or 2 and `y'` is another number.
const ALL: &str = "(\\A i \\in {1, 2} : x' # i \\/ y' = i)";
/// False in the first step, so there is only the initial state.
const NONE: &str = "(\\A i \\in {1, 2} : x' # i \\/ y' = 3)";
/// Several members satisfy it, in one step.
const SOME: &str = "(\\E i \\in 0..3 : y' >= i)";
const NO_MEMBER: &str = "(\\E i \\in 0..3 : y' > i + 3)";
/// Both arms hold, in one step.
const EITHER: &str = "(x' >= 0 \\/ y' >= 0)";
const NEITHER: &str = "(x' > 8 \\/ y' > 8)";

fn module(next: &str, more: &str) -> String {
    format!(
        "---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
TypeOK == x \\in 0..3 /\\ y \\in 0..3
Init == x = 0 /\\ y = 0
Next == {next}
{more}
====
"
    )
}

fn path() -> Strategy {
    Strategy::symbolic_path(vec![6], None, PathReceipt::default())
}

fn searches() -> [Strategy; 2] {
    [Strategy::Symbolic, Strategy::compiled(1)]
}

fn reason(row: &Row) -> &str {
    row.get("reason").and_then(Json::as_str).unwrap_or_default()
}

/// The generated and distinct states and the depth of `next`.
fn counts(name: &str, next: &str, expected: [u64; 3]) -> Checked {
    for search in searches() {
        let (status, row) = strategy(name, &module(next, ""), CONFIG, search)?;
        assert_eq!(status, Status::Success, "{next}: {row:?}");
        let found = ["generated", "distinct", "depth"].map(|key| number(&row, key));
        assert_eq!(found, expected.map(Some), "{next}: {row:?}");
    }
    Ok(())
}

fn refused(name: &str, next: &str, expected: &str) -> Checked {
    for search in searches().into_iter().chain([path()]) {
        let (status, row) = strategy(name, &module(next, ""), CONFIG, search)?;
        assert_eq!(status, Status::Unsupported, "{next}: {row:?}");
        assert!(reason(&row).contains(expected), "{next}: {row:?}");
    }
    Ok(())
}

#[test]
fn a_test_after_the_last_assignment_gives_one_step_or_none() -> Checked {
    for (test, expected) in [
        (ALL, [17, 8, 5]),
        (NONE, [1, 1, 1]),
        (SOME, [37, 12, 5]),
        (NO_MEMBER, [1, 1, 1]),
        (EITHER, [37, 12, 5]),
        (NEITHER, [1, 1, 1]),
    ] {
        let next = format!("{STEP} /\\ y' \\in 0..2 /\\ {test}");
        counts("primed-test-after", &next, expected)?;
        let next = format!("{STEP} /\\ y' \\in 0..2 /\\ LET t == {test} IN t \\/ x' = 0");
        counts("primed-test-let", &next, expected)?;
    }
    Ok(())
}

/// The other branch takes its own steps.
#[test]
fn a_test_in_one_branch_leaves_the_other() -> Checked {
    for (test, expected) in [
        (ALL, [31, 10, 5]),
        (NONE, [2, 1, 1]),
        (SOME, [49, 12, 5]),
        (NEITHER, [2, 1, 1]),
    ] {
        let next = format!("({STEP} /\\ y' \\in 0..2 /\\ {test}) \\/ (x' = x /\\ y' = 0)");
        counts("primed-test-branch", &next, expected)?;
    }
    for (test, expected) in [(ALL, [14, 8, 5]), (NONE, [11, 7, 5]), (EITHER, [19, 9, 5])] {
        let next = format!("{STEP} /\\ (y' = 1 \\/ (y' = 2 /\\ {test})) /\\ (y' > 0 \\/ x' > 0)");
        counts("primed-test-later-branch", &next, expected)?;
    }
    Ok(())
}

#[test]
fn a_test_under_an_existential() -> Checked {
    for (test, around, inside) in [
        (ALL, [11, 7, 5], [2, 2, 2]),
        (NONE, [1, 1, 1], [1, 1, 1]),
        (EITHER, [19, 9, 5], [4, 4, 4]),
    ] {
        let next = format!("\\E k \\in 1..2 : {STEP} /\\ y' = k /\\ {test}");
        counts("primed-test-exists", &next, around)?;
        let next = format!("{STEP} /\\ y' = 1 /\\ \\E k \\in 1..2 : x' >= k /\\ {test}");
        counts("primed-test-only-exists", &next, inside)?;
    }
    Ok(())
}

/// `UNCHANGED y` gives `y` its value, or tests the one it has.
#[test]
fn a_test_beside_unchanged() -> Checked {
    for (test, expected) in [(SOME, [5, 4, 4]), (NO_MEMBER, [1, 1, 1])] {
        let next = format!("{STEP} /\\ UNCHANGED y /\\ {test}");
        counts("primed-test-unchanged", &next, expected)?;
        let next = format!("{STEP} /\\ y' \\in 0..2 /\\ UNCHANGED y /\\ {test}");
        counts("primed-test-unchanged-after", &next, expected)?;
    }
    Ok(())
}

/// `[A]_v` holds in a step that satisfies `A`, keeps `v`, or both.
#[test]
fn a_step_box_after_the_last_assignment_is_one_test() -> Checked {
    for (test, expected) in [
        ("[x' = x]_x", [10, 3, 2]),
        ("[x' = x \\/ y' = y \\/ x' = 1]_x", [31, 6, 2]),
        ("[x' = 1]_x", [28, 6, 2]),
        ("[x' > 1 \\/ y' > 2]_x", [10, 3, 2]),
    ] {
        let next = format!("x' \\in 0..1 /\\ y' \\in 0..2 /\\ {test}");
        counts("primed-test-box", &next, expected)?;
    }
    Ok(())
}

#[test]
fn a_test_before_the_last_assignment_is_refused() -> Checked {
    let quantified = "(\\A i \\in {1, 2} : x' # i \\/ y = i)";
    let next = format!("{STEP} /\\ {quantified} /\\ y' \\in 0..2");
    refused(
        "primed-test-early",
        &next,
        "unsupported action guard: Quant",
    )?;
    let next = format!("{STEP} /\\ (x' >= 0 \\/ x = 0) /\\ y' \\in 0..2");
    let choice = "choice without assignment in action guard";
    refused("primed-test-early-choice", &next, choice)?;
    // `y` has a value in one branch only.
    let next = format!("{STEP} /\\ (y' = 1 \\/ {quantified})");
    refused("primed-test-open", &next, "unsupported action guard: Quant")
}

#[test]
fn a_test_inside_enabled() -> Checked {
    for (test, violated) in [(ALL, false), (NONE, true), (EITHER, false), (NEITHER, true)] {
        let inv = format!("Inv == ENABLED ({STEP} /\\ y' \\in 0..2 /\\ {test})");
        let module = module(&format!("{STEP} /\\ y' = y"), &inv);
        let config = format!("{CONFIG}INVARIANT Inv\n");
        for search in searches().into_iter().chain([path()]) {
            let (status, row) = strategy("primed-test-enabled", &module, &config, search)?;
            let expected = if violated {
                Status::Violation
            } else {
                Status::Success
            };
            assert_eq!(status, expected, "{test}: {row:?}");
        }
    }
    Ok(())
}

/// Fairness of the tested action brings `x` to 3 only if the test can hold.
#[test]
fn a_test_inside_a_fairness_condition() -> Checked {
    for (test, violated) in [(ALL, false), (NONE, true), (EITHER, false), (NEITHER, true)] {
        let action = format!("{STEP} /\\ y' \\in 0..2 /\\ {test}");
        let more = format!(
            "Act == {action}\nSpec == Init /\\ [][Act \\/ UNCHANGED vars]_vars /\\ WF_vars(Act)\nGoal == <>(x = 3)"
        );
        let module = module("UNCHANGED vars", &more);
        let config = "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n";
        let (core, _, _) = symbolic_golden::inline("primed-test-fair-core", &module, config)?;
        let expected = if violated {
            ("liveness-violation", Status::Violation)
        } else {
            ("success", Status::Success)
        };
        assert_eq!(core["verdict"], expected.0, "{test}: {core}");
        for search in searches() {
            let (status, row) = strategy("primed-test-fair", &module, config, search)?;
            assert_eq!(status, expected.1, "{test}: {row:?}");
        }
    }
    Ok(())
}

/// TLC reads the arms in order, so the first one can keep the second from
/// an error. In the other order the last step to 0 divides by it.
#[test]
fn an_error_in_a_test() -> Checked {
    let next = |test: &str| format!("{STEP} /\\ y' \\in 0..2 /\\ {test}");
    counts(
        "primed-test-guarded",
        &next("(x' = 0 \\/ 1 \\div x' <= 1)"),
        [37, 12, 5],
    )?;
    let module = module(&next("(1 \\div x' <= 1 \\/ x' = 0)"), "");
    for search in searches().into_iter().chain([path()]) {
        let (status, row) = strategy("primed-test-error", &module, CONFIG, search)?;
        symbolic_golden::evaluation(status, &row, 255, true);
    }
    let number = "(\\A i \\in {1} : x' + i)";
    refused(
        "primed-test-number",
        &next(number),
        "expected a Boolean expression",
    )
}

#[test]
fn a_state_without_a_passing_step_is_a_deadlock() -> Checked {
    let config = CONFIG.replace("CHECK_DEADLOCK FALSE\n", "");
    for (test, expected) in [(ALL, Status::Success), (NONE, Status::Violation)] {
        let module = module(&format!("{STEP} /\\ y' \\in 0..2 /\\ {test}"), "");
        for search in searches() {
            let (status, row) = strategy("primed-test-deadlock", &module, &config, search)?;
            assert_eq!(status, expected, "{test}: {row:?}");
        }
    }
    Ok(())
}
