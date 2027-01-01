//! An action that leaves a variable without a value in some states.
//!
//! TLC reports it at the first step that a reached state takes there. The
//! symbolic strategies refuse the model by name exactly then, and otherwise
//! give Core's verdict, counts and depth.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, PathReceipt, Status, Strategy};
use symbolic_golden::{Checked, number, strategy};

const OPEN: &str = "incomplete state assignment";

fn searches() -> [Strategy; 3] {
    [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::compiled(4),
    ]
}

/// Counts and verdict of each exhaustive search are Core's, and a path
/// search past the depth finds nothing.
fn agrees(name: &str, module: &str, config: &str) -> Checked {
    let (core, _, _) = symbolic_golden::inline(&format!("{name}-core"), module, config)?;
    assert_eq!(core["verdict"], "success", "{name}: {core}");
    for search in searches() {
        let (status, row) = strategy(name, module, config, search)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(
                number(&row, key),
                core["statistics"][key].as_u64(),
                "{name} {key}: {row:?}"
            );
        }
    }
    let (status, row) = strategy(name, module, config, path(12))?;
    assert_eq!(status, Status::Success, "{name}: {row:?}");
    Ok(())
}

/// Core reports the step, and every strategy names it as its refusal.
fn refuses(name: &str, module: &str, config: &str) -> Checked {
    let (core, _, _) = symbolic_golden::inline(&format!("{name}-core"), module, config)?;
    assert_eq!(core["verdict"], "incomplete-state", "{name}: {core}");
    for search in searches().into_iter().chain([path(12)]) {
        let (status, row) = strategy(name, module, config, search)?;
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
        assert!(reason.contains(OPEN), "{name}: {row:?}");
    }
    Ok(())
}

fn path(bound: u32) -> Strategy {
    Strategy::symbolic_path(vec![bound], None, PathReceipt::default())
}

/// A counter to 5 whose step at `open` leaves `y` without a value.
fn counter(open: u32) -> String {
    format!(
        "---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \\in 0..7 /\\ y \\in 0..1
Init == x = 0 /\\ y \\in 0..1
Next == \\/ x < 5 /\\ x' = x + 1 /\\ IF x = {open} THEN y = y ELSE y' = 1 - y
        \\/ x = 5 /\\ UNCHANGED <<x, y>>
Low == x < {open}
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

#[test]
fn a_step_no_state_takes_does_not_count() -> Checked {
    agrees("open-unreached", &counter(6), CONFIG)
}

/// The first step from the last state that has one.
#[test]
fn a_step_taken_late_is_refused() -> Checked {
    for open in [0, 1, 4] {
        refuses(&format!("open-late-{open}"), &counter(open), CONFIG)?;
    }
    Ok(())
}

/// A bounded search answers for the states within its bound.
#[test]
fn a_path_stops_short_of_the_step() -> Checked {
    let module = counter(4);
    for (bound, expected) in [(3, Status::Success), (5, Status::Unsupported)] {
        let (status, row) = strategy("open-path", &module, CONFIG, path(bound))?;
        assert_eq!(status, expected, "{bound}: {row:?}");
    }
    Ok(())
}

/// A state that the constraint excludes takes no step.
#[test]
fn a_step_from_an_excluded_state_does_not_count() -> Checked {
    let config = format!("{CONFIG}CONSTRAINT Low\nCHECK_DEADLOCK FALSE\n");
    agrees("open-excluded", &counter(3), &config)
}

/// Two conditionals give `y` a value twice and `z` none where `x = 1`, which
/// needs `y' = 1` and `y' = z + 1` at once.
#[test]
fn a_second_value_for_a_variable_is_a_test() -> Checked {
    let module = |start: u32| {
        format!(
            "---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y, z
TypeOK == x \\in 0..2 /\\ y \\in 0..3 /\\ z \\in 0..3
Init == x = 0 /\\ y = {start} /\\ z = 0
Next == /\\ x < 2
        /\\ x' = x + 1
        /\\ IF x = 0 THEN y' = y ELSE y' = y
        /\\ IF x = 1 THEN y' = z + 1 ELSE z' = z
====
"
        )
    };
    let config = format!("{CONFIG}CHECK_DEADLOCK FALSE\n");
    agrees("open-test-false", &module(0), &config)?;
    refuses("open-test-true", &module(1), &config)
}

/// Each process moves a, b, c in turn. The step from `c` leaves `n` open
/// where `open` holds.
fn processes(open: &str) -> String {
    format!(
        "---- MODULE Model ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT P
VARIABLES pc, n
TypeOK == pc \\in [P -> {{\"a\", \"b\", \"c\"}}] /\\ n \\in 0..3
Init == pc = [p \\in P |-> \"a\"] /\\ n = 0
Step(p) == \\/ /\\ pc[p] = \"a\"
              /\\ pc' = [pc EXCEPT ![p] = \"b\"]
              /\\ n' = n
           \\/ /\\ pc[p] = \"b\"
              /\\ \\A q \\in P \\ {{p}} : pc[q] # \"b\"
              /\\ pc' = [pc EXCEPT ![p] = \"c\"]
              /\\ n' = n + 1
           \\/ /\\ pc[p] = \"c\"
              /\\ pc' = pc
              /\\ IF {open} THEN Cardinality(P) > 0 ELSE n' = n
Next == \\E p \\in P : Step(p)
Perms == Permutations(P)
====
"
    )
}

/// The representative of a state can be any of its images, so the process
/// at the open step can be another one than in the state TLC meets.
#[test]
fn symmetry_keeps_the_step() -> Checked {
    let config =
        format!("CONSTANT P = {{p1, p2, p3}}\n{CONFIG}SYMMETRY Perms\nCHECK_DEADLOCK FALSE\n");
    let unreached = processes("n = 2 /\\ \\A q \\in P : pc[q] = \"c\"");
    let reached = processes("n = 1 /\\ \\E q \\in P : pc[q] = \"b\"");
    for (name, module, expected) in [
        ("open-symmetry-unreached", unreached, "success"),
        ("open-symmetry-reached", reached, "incomplete-state"),
    ] {
        let (core, _, _) = symbolic_golden::inline(&format!("{name}-core"), &module, &config)?;
        assert_eq!(core["verdict"], expected, "{name}: {core}");
        for search in searches() {
            let (status, row) = strategy(name, &module, &config, search)?;
            if expected == "success" {
                assert_eq!(status, Status::Success, "{name}: {row:?}");
                assert_eq!(
                    number(&row, "distinct"),
                    core["statistics"]["distinct"].as_u64(),
                    "{name}: {row:?}"
                );
            } else {
                assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
                let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
                assert!(reason.contains(OPEN), "{name}: {row:?}");
            }
        }
    }
    Ok(())
}
