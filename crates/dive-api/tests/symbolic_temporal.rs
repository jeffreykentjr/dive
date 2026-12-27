//! Temporal properties and fairness in the `symbolic` strategy (#1973),
//! against the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Outcome, PathReceipt, Row, Status, Strategy,
};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

fn request(model: &str, strategy: Strategy) -> CheckRequest {
    let directory = repository(&format!(
        "conformance/corpus/symbolic-temporal/specifications/{model}"
    ));
    CheckRequest::new(
        directory.join(format!("{model}.tla")),
        directory.join(format!("{model}.cfg")),
        strategy,
    )
}

/// The verdict, exit code and, on success, counts of the golden. Each
/// fairness that a holding model has is what keeps the violated one of the
/// same specification from holding.
#[test]
fn the_search_agrees_with_tlc() {
    for model in [
        "FairCounter",
        "UnfairCounter",
        "WeakGate",
        "StrongGate",
        "FairProcs",
        "UnfairProcs",
        "LassoPrefix",
        "ConstrainedLasso",
        "PartialAction",
        "PartialActionBad",
        "RecordBound",
        "RecordBoundBad",
        "DisabledAngle",
        "DisabledAngleBad",
        "InferredStutter",
        "InferredHolds",
        "InferredEnabled",
        "InferredLasso",
        "InferredLoop",
        "InferredBeyondClaim",
        "InferredBeyondAssumed",
        "InferredBeyondField",
        "InferredBeyondStrong",
        "InferredBeyondWeak",
        "InferredBeyondRefinement",
        "DeclaredBeyondClaim",
        "DeclaredWideClaim",
    ] {
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-temporal/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        let mut rows: Vec<Row> = Vec::new();
        let mut exit = ExitStatus::default();
        let outcome = symbolic::check(&request(model, Strategy::Symbolic), &mut |row| {
            exit.observe(row);
            rows.push(row.clone());
        })
        .unwrap();
        let row = rows.pop().expect("a row");
        let Outcome::Done(status) = outcome else {
            panic!("{model}: {outcome:?} {row:?}");
        };
        assert_eq!(
            Some(u64::from(exit.code(status, ExitConvention::Tlc))),
            expected["exit_code"].as_u64(),
            "{model}: {row:?}"
        );
        assert_eq!(
            row.get("verdict").and_then(Json::as_str),
            expected["verdict"].as_str(),
            "{model}: {row:?}"
        );
        if expected["verdict"] == "success" {
            for (field, name) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                let count = Json::from(expected["counts"][name].as_u64().unwrap());
                assert_eq!(row.get(field), Some(&count), "{model}: {row:?}");
            }
        } else {
            // TLC writes several names as `Second, Every, and Follows`.
            let mut names: Vec<&str> = expected["violated_property"]
                .as_str()
                .unwrap()
                .split([',', ' '])
                .filter(|name| !name.is_empty() && *name != "and")
                .collect();
            names.sort_unstable();
            let Some(Json::Object(trace)) = row.get("trace") else {
                panic!("{model}: no trace in {row:?}");
            };
            let Some(Json::Array(claimed)) = trace.get(&"properties".to_owned()) else {
                panic!("{model}: no names in {row:?}");
            };
            let mut claimed: Vec<&str> = claimed.iter().filter_map(Json::as_str).collect();
            claimed.sort_unstable();
            assert_eq!(claimed, names, "{model}: {row:?}");
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::from(true)),
                "{model}: {row:?}"
            );
        }
    }
}

/// The other strategies do not search for cycles: none reports success.
#[test]
fn other_strategies_leave_temporal_properties_to_core() {
    for strategy in [
        Strategy::auto(1),
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
    ] {
        let mut rows: Vec<Row> = Vec::new();
        let outcome = symbolic::check(&request("FairCounter", strategy), &mut |row| {
            rows.push(row.clone());
        })
        .unwrap();
        assert!(
            matches!(
                outcome,
                Outcome::UseCore { .. } | Outcome::Done(Status::Unsupported)
            ),
            "{outcome:?} {rows:?}"
        );
    }
}

/// TLC stops when it evaluates an atom that is undefined in a state; the
/// search refuses by name instead of building a behavior from it.
#[test]
fn an_atom_undefined_in_a_reached_state_is_refused() {
    let mut rows: Vec<Row> = Vec::new();
    let mut exit = ExitStatus::default();
    let outcome = symbolic::check(&request("PartialAtom", Strategy::Symbolic), &mut |row| {
        exit.observe(row);
        rows.push(row.clone());
    })
    .unwrap();
    let row = rows.pop().expect("a row");
    let Outcome::Done(status) = outcome else {
        panic!("{outcome:?} {row:?}");
    };
    assert_eq!(exit.code(status, ExitConvention::Tlc), 3, "{row:?}");
    assert_eq!(
        row.get("verdict"),
        Some(&Json::from("unsupported")),
        "{row:?}"
    );
}

/// Both the safety prefix and each temporal conjunct are obligations.
#[test]
fn a_refinement_claim_checks_its_initial_predicate_steps_and_temporal_conjuncts() {
    let directory =
        std::env::temp_dir().join(format!("dive-fair-refinement-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let request = CheckRequest::new(
        directory.join("Mixed.tla"),
        directory.join("Mixed.cfg"),
        Strategy::Symbolic,
    );
    std::fs::write(
        directory.join("Mixed.cfg"),
        "SPECIFICATION Spec\nPROPERTY Claim\n",
    )
    .unwrap();
    std::fs::write(
        directory.join("Abstract.tla"),
        r"---- MODULE Abstract ----
EXTENDS Naturals
VARIABLE y
Start == y = 0
Move == y' = 1 - y
Good == Start /\ [][Move]_y /\ <> (y = 0) /\ <> (y = 1)
Bad == Start /\ [][Move]_y /\ <> (y = 2)
====
",
    )
    .unwrap();
    for (first, step, last, property, verdict) in [
        (0, "Step", 1, "Direct", "success"),
        (1, "Step", 1, "Direct", "property-violation"),
        (0, "UNCHANGED x", 1, "Direct", "action-property-violation"),
        (0, "Step", 2, "Direct", "liveness-violation"),
        (0, "Step", 1, "A!Good", "success"),
        (0, "Step", 1, "A!Bad", "liveness-violation"),
    ] {
        let body = format!(
            r"---- MODULE Mixed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == x' = 1 - x
Spec == Init /\ [][Step]_x /\ WF_x(Step)
Direct == (x = {first}) /\ [][{step}]_x /\ (\A i \in 0..{last} : <> (x = i))
A == INSTANCE Abstract WITH y <- IF x = 0 THEN 0 ELSE 1
Claim == {property}
====
"
        );
        std::fs::write(directory.join("Mixed.tla"), body).unwrap();
        let mut rows = Vec::new();
        let result = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let row = rows.pop().unwrap();
        assert_eq!(
            row.get("verdict").and_then(Json::as_str),
            Some(verdict),
            "{row:?}"
        );
        if verdict == "success" {
            assert!(matches!(result, Outcome::Done(Status::Success)));
            assert_eq!(
                row.get("temporal_properties"),
                Some(&Json::Array(vec![Json::from("Claim")]))
            );
        } else {
            assert!(matches!(result, Outcome::Done(Status::Violation)));
            assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// An abstract Boolean update needs an enabledness witness even when
/// the concrete search cannot take that step.
#[test]
fn a_fair_abstract_update_separates_existence_from_actual_occurrence() {
    let directory = std::env::temp_dir().join(format!("dive-projected-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let request = CheckRequest::new(
        directory.join("Concrete.tla"),
        directory.join("Concrete.cfg"),
        Strategy::Symbolic,
    );
    let fair = r" /\ WF_vars(Step)";
    let restrict = "CONSTRAINT Limit\n";
    let fixed = "UNCHANGED y";
    // On alternating y the guard holds every other step but the
    // concrete action never preserves y. Only strong fairness fails.
    let flip = "y' = 1 - y";
    let bad = "liveness-violation";
    for (guard, seen, change, mode, fairness, constraint, verdict) in [
        ("v = 0", "x = 1", fixed, "WF", fair, "", "success"),
        ("v = 0", "x = 1", fixed, "WF", "", "", bad),
        ("v = 0", "x = 1", fixed, "WF", "", restrict, bad),
        ("v = 1", "x = 1", fixed, "WF", "", restrict, "success"),
        ("v = 0", "x = 1", flip, "WF", fair, "", "success"),
        ("v = 0", "x = 1", flip, "SF", fair, "", bad),
        (
            "v = 0",
            r"x = 1 /\ y = 1",
            fixed,
            "WF",
            "",
            "",
            "unsupported",
        ),
        ("<<0>>[v] = 0", "x = 1", fixed, "WF", "", "", "unsupported"),
    ] {
        std::fs::write(
            directory.join("Abstract.tla"),
            format!(
                r"---- MODULE Abstract ----
EXTENDS Naturals
VARIABLES v, marked
vars == <<v, marked>>
Mark == /\ {guard}
        /\ marked' = TRUE
        /\ UNCHANGED <<v>>
Claim == (v = 0) /\ {mode}_vars(Mark)
====
"
            ),
        )
        .unwrap();
        std::fs::write(
            directory.join("Concrete.tla"),
            format!(
                r"---- MODULE Concrete ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == x' = 1 - x /\ {change}
Spec == Init /\ [][Step]_vars{fairness}
Seen == {seen}
A == INSTANCE Abstract WITH v <- y, marked <- Seen
Claim == A!Claim
TypeInvariant == x \in 0..1 /\ y \in 0..1
Limit == x = 0
====
"
            ),
        )
        .unwrap();
        std::fs::write(
            directory.join("Concrete.cfg"),
            format!("SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Claim\nCHECK_DEADLOCK FALSE\n{constraint}"),
        )
        .unwrap();
        let mut rows = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let row = rows.pop().unwrap();
        assert_eq!(
            row.get("verdict").and_then(Json::as_str),
            Some(verdict),
            "{guard} {seen} {change} {mode} {fairness} {constraint} {row:?}"
        );
        if verdict == bad {
            assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn scalar_fairness_reads_hidden_source_fields_and_ignores_free_targets() {
    let directory = std::env::temp_dir().join(format!("dive-scalar-fair-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let request = CheckRequest::new(
        directory.join("Concrete.tla"),
        directory.join("Concrete.cfg"),
        Strategy::Symbolic,
    );
    std::fs::write(
        directory.join("Abstract.tla"),
        r"---- MODULE Abstract ----
EXTENDS Naturals
VARIABLE v
Mark == v = 0 /\ v' = 1
Watch == (v = 0) /\ WF_v(Mark)
====
",
    )
    .unwrap();
    std::fs::write(
        directory.join("Concrete.cfg"),
        "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Claim\n",
    )
    .unwrap();
    let hold = "UNCHANGED vars";
    let both = r"x' = 1 - x /\ y' = 1 - y";
    let fair = r" /\ WF_vars(Step)";
    let bad = "liveness-violation";
    for (init, width, step, fairness, claim, verdict) in [
        // A hidden source field guards an assignment beyond the layout.
        (1, 0, hold, "", "WF_x(SetX)", bad),
        (0, 0, hold, "", "WF_x(SetX)", "success"),
        // A change to a free field can accompany a real occurrence.
        (1, 1, both, fair, "SF_x(SetX)", "success"),
        (1, 1, r"UNCHANGED x /\ y' = 1 - y", fair, "SF_x(SetX)", bad),
        (1, 0, hold, "", "A!Watch", bad),
        (1, 1, hold, "", "B!Watch", bad),
        (1, 0, hold, "", "B!Watch", "unsupported"),
        (1, 1, hold, "", "WF_x(Mixed)", "unsupported"),
    ] {
        let body = format!(
            r"---- MODULE Concrete ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = {init}
Step == {step}
Spec == Init /\ [][Step]_vars{fairness}
SetX == y = 1 /\ x' = 1
Mixed == y = 1 /\ x' = TRUE
A == INSTANCE Abstract WITH v <- x
B == INSTANCE Abstract WITH v <- IF x = 0 THEN 0 ELSE 1
Claim == {claim}
TypeInvariant == x \in 0..{width} /\ y \in 0..1
====
"
        );
        std::fs::write(directory.join("Concrete.tla"), &body).unwrap();
        let mut rows = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let row = rows.pop().unwrap();
        assert_eq!(
            row.get("verdict").and_then(Json::as_str),
            Some(verdict),
            "{body} {row:?}"
        );
        if verdict == bad {
            assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_direct_temporal_claim_uses_the_configured_guard_target_and_action() {
    let directory = std::env::temp_dir().join(format!("dive-fair-cfg-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let request = CheckRequest::new(
        directory.join("Live.tla"),
        directory.join("Live.cfg"),
        Strategy::Symbolic,
    );
    std::fs::write(
        directory.join("Live.tla"),
        r"---- MODULE Live ----
EXTENDS Naturals
VARIABLES x,y
vars == <<x,y>>
Init == x = 0 /\ y = 1
Step == UNCHANGED vars
Spec == Init /\ [][Step]_vars
TypeInvariant == x \in 0..1 /\ y \in 0..1
Zero == 0
One == 1
Target == 0
Gate == y = 1
Shut == FALSE
Mark == Gate /\ x' = Target
Raise == Gate /\ x' = 1
Claim == WF_x(Mark)
Again == []<>(x = Target)
====
",
    )
    .unwrap();
    for (property, config, fails) in [
        ("Claim", "Target <- Zero", false),
        ("Claim", "Target <- One", true),
        ("Claim", "Target = 1", true),
        ("Claim", "Mark <- Raise", true),
        ("Claim", "Target <- One Gate <- Shut", false),
        ("Claim", "Target <- One Gate = FALSE", false),
        ("Claim", "Zero <- One", false),
        ("Again", "Target <- One", true),
        ("Again", "Target <- Zero", false),
    ] {
        std::fs::write(
            directory.join("Live.cfg"),
            format!("SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY {property}\nCONSTANT {config}\n"),
        ).unwrap();
        let mut rows = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
        let row = rows.pop().unwrap();
        let verdict = if fails {
            "liveness-violation"
        } else {
            "success"
        };
        assert_eq!(
            row.get("verdict").and_then(Json::as_str),
            Some(verdict),
            "{property} {config} {row:?}"
        );
        if fails {
            assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
