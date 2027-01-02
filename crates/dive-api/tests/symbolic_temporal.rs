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

/// `auto` does not search for cycles: it reports no success.
#[test]
fn auto_leaves_temporal_properties_to_core() {
    let mut rows: Vec<Row> = Vec::new();
    let outcome = symbolic::check(&request("FairCounter", Strategy::auto(1)), &mut |row| {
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
        // No state of the layout with this `y` has the flag set. The step
        // exists in the instance's own state all the same.
        ("v = 0", r"x = 1 /\ y = 1", fixed, "WF", "", "", bad),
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
        // The instance's own state can reach 1 where `x` cannot.
        (1, 0, hold, "", "B!Watch", bad),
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

/// Fairness over a state predicate whose next value alone the action gives:
/// the search decides `ENABLED` by projection, and the validator cannot
/// evaluate it (#2521). TLC cannot either, and stops with an error.
#[test]
fn a_violation_replay_cannot_decide_is_refused_by_name() {
    let directory =
        std::env::temp_dir().join(format!("dive-undecided-fairness-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let boolean = |bound: u8, kept: &str| {
        format!(
            "VARIABLES x, y\nTypeInvariant == x \\in 0..3 /\\ y \\in 0..1\nvars == <<x, y>>\n\
             Init == x = 0 /\\ y = 0\nNext == x < {bound} /\\ x' = x + 1 /\\ y' = y\n\
             Done == x = 3\n\
             Act ==\n  /\\ y = 0\n  /\\ Done' = TRUE\n  /\\ UNCHANGED {kept}\n\
             Prop == WF_<<y, Done>>(Act)\n"
        )
    };
    let scalar = |bound: u8| {
        format!(
            "VARIABLE x\nTypeInvariant == x \\in 0..3\nvars == x\nInit == x = 0\n\
             Next == x < {bound} /\\ x' = x + 1\nVal == x + 1\nAct ==\n  /\\ x < 3\n  /\\ Val' = 4\n\
             Prop == WF_Val(Act)\n"
        )
    };
    for (form, body, holds) in [
        ("Boolean", boolean(3, "<<y>>"), true),
        ("Boolean", boolean(2, "<<y>>"), false),
        ("one variable", boolean(3, "y"), true),
        ("one variable", boolean(2, "y"), false),
        ("scalar", scalar(3), true),
        ("scalar", scalar(2), false),
    ] {
        std::fs::write(
            directory.join("Fair.tla"),
            format!(
                "---- MODULE Fair ----\nEXTENDS Integers\n{body}\
                 Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(
            directory.join("Fair.cfg"),
            "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        for (compat_tlc, strategy) in [
            (false, Strategy::Symbolic),
            (true, Strategy::Symbolic),
            (false, Strategy::compiled(1)),
            (true, Strategy::compiled(1)),
        ] {
            let mut request = CheckRequest::new(
                directory.join("Fair.tla"),
                directory.join("Fair.cfg"),
                strategy,
            );
            request.compat_tlc = compat_tlc;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            let row = rows.pop().unwrap();
            let expected = if holds {
                Status::Success
            } else {
                Status::Unsupported
            };
            assert_eq!(
                outcome,
                Outcome::Done(expected),
                "{form} {compat_tlc} {row:?}"
            );
            if !holds {
                let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
                assert!(
                    reason.starts_with("the search found a counterexample to Prop"),
                    "{form} {compat_tlc} {row:?}"
                );
                assert!(row.get("trace").is_none(), "{row:?}");
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// Definitions the cfg replaces, in the action or the initial predicate. TLC
/// reports each violation. The validator replays one beside a configured
/// definition that recurs through itself (#2556), and beside a replaced
/// standard operator passed to an instance (#2557).
#[test]
fn a_violation_beside_a_replaced_definition_is_replayed() {
    let directory =
        std::env::temp_dir().join(format!("dive-replaced-temporal-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(
        directory.join("Given.tla"),
        "---- MODULE Given ----\nEXTENDS Naturals, Sequences\nCONSTANT F(_)\n\
         Value == F(<<1, 2>>)\n====\n",
    )
    .unwrap();
    let recurring = "Op(n) == n\nReplacement(n) == IF n = 0 THEN 1 ELSE Op(n - 1)\n\
                     VARIABLE x\nInit == x = 0\nNext == x < Op(1) /\\ x' = x + 1\n";
    let passed = "Given == INSTANCE Given WITH F <- Len\nReplacement(q) == 7\n\
                  VARIABLE x\nInit == x = Given!Value\nNext == x' = x\n";
    for (replaced, body, goal, expected) in [
        ("Op", recurring, "x < 5", Status::Success),
        ("Op", recurring, "x = 5", Status::Violation),
        ("Len", passed, "x = 7", Status::Success),
        ("Len", passed, "x = 5", Status::Violation),
    ] {
        std::fs::write(
            directory.join("Replaced.tla"),
            format!(
                "---- MODULE Replaced ----\nEXTENDS Naturals, Sequences\n{body}\
                 Prop == <>({goal})\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(
            directory.join("Replaced.cfg"),
            format!(
                "INIT Init\nNEXT Next\nCONSTANT {replaced} <- Replacement\nPROPERTY Prop\n\
                 CHECK_DEADLOCK FALSE\n"
            ),
        )
        .unwrap();
        for compat_tlc in [false, true] {
            let mut request = CheckRequest::new(
                directory.join("Replaced.tla"),
                directory.join("Replaced.cfg"),
                Strategy::Symbolic,
            );
            request.compat_tlc = compat_tlc;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            let row = rows.pop().unwrap();
            assert_eq!(
                outcome,
                Outcome::Done(expected),
                "{replaced} {goal} {compat_tlc} {row:?}"
            );
            if expected == Status::Violation {
                assert_eq!(
                    row.get("trace_validated"),
                    Some(&Json::Bool(true)),
                    "{row:?}"
                );
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// A row of the search over an inferred layout, with its TLC exit status.
/// `compiled` must give the same verdict, ending and counts.
fn finite(module: &Path, config: &Path) -> (Row, u8) {
    let (row, exit) = ended(module, config, Strategy::Symbolic);
    let (compiled, other) = ended(module, config, Strategy::compiled(1));
    assert_eq!(exit, other, "{row:?} {compiled:?}");
    assert_eq!(
        row.get("verdict"),
        compiled.get("verdict"),
        "{row:?} {compiled:?}"
    );
    if kind(&row) == Some("bad-prefix") {
        for key in ["ending", "distinct", "generated", "depth"] {
            assert_eq!(row.get(key), compiled.get(key), "{row:?} {compiled:?}");
        }
    }
    (row, exit)
}

/// The row of `strategy`, with its TLC exit status.
fn ended(module: &Path, config: &Path, strategy: Strategy) -> (Row, u8) {
    let mut rows: Vec<Row> = Vec::new();
    let mut exit = ExitStatus::default();
    let request = CheckRequest::new(module.into(), config.into(), strategy);
    let outcome = symbolic::check(&request, &mut |row| {
        exit.observe(row);
        rows.push(row.clone());
    })
    .unwrap();
    let row = rows.pop().expect("a row");
    let Outcome::Done(status) = outcome else {
        panic!("{outcome:?} {row:?}");
    };
    (row, exit.code(status, ExitConvention::Tlc))
}

fn number(row: &Row, key: &str) -> Option<u64> {
    u64::try_from(row.get(key)?.as_int()?).ok()
}

fn kind(row: &Row) -> Option<&str> {
    row.get("ending")?.get("kind")?.as_str()
}

/// The goldens of `temporal-finite-prefix`: a violation that a finite prefix
/// completes ends there with exit 12, and any other keeps its lasso and 13.
/// The prefix is dive's shortest one, so its length can be below TLC's
/// (D-055).
#[test]
fn a_finite_refutation_ends_the_check_as_in_tlc() {
    for (model, length) in [
        ("TfpConstFalse", Some(1)),
        ("TfpConstFalseInits", Some(1)),
        ("TfpConstFalseStutter", Some(1)),
        ("TfpBoxExistsBox", Some(1)),
        ("TfpBoxExistsEv", Some(1)),
        ("TfpNotEvTrue", Some(1)),
        ("TfpSafetyBounded", Some(3)),
        ("TfpSafetyTableau", Some(3)),
        ("TfpSecondHolds", Some(4)),
        ("TfpSecondStart", Some(4)),
        ("TfpEvFalse", None),
        ("TfpEvAlwaysFalse", None),
        ("TfpInfOftenFalse", None),
        ("TfpPrunedFalse", None),
    ] {
        let directory = repository(&format!(
            "conformance/corpus/temporal-finite-prefix/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/temporal-finite-prefix/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        let (row, exit) = finite(
            &directory.join(format!("{model}.tla")),
            &directory.join(format!("{model}.cfg")),
        );
        assert_eq!(
            row.get("verdict").and_then(Json::as_str),
            expected["verdict"].as_str(),
            "{model}: {row:?}"
        );
        assert_eq!(
            Some(u64::from(exit)),
            expected["exit_code"].as_u64(),
            "{model}: {row:?}"
        );
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::from(true)),
            "{model}: {row:?}"
        );
        for (field, name) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
            ("depth", "depth"),
        ] {
            assert_eq!(
                number(&row, field),
                expected["counts"][name].as_u64(),
                "{model} {field}: {row:?}"
            );
        }
        let Some(length) = length else {
            assert_ne!(kind(&row), Some("bad-prefix"), "{model}: {row:?}");
            continue;
        };
        assert_eq!(kind(&row), Some("bad-prefix"), "{model}: {row:?}");
        assert_eq!(
            row.get("ending").and_then(|e| e.get("name")),
            Some(&Json::from("P")),
            "{model}: {row:?}"
        );
        let Some(Json::Array(states)) = row.get("trace").and_then(|t| t.get("states")) else {
            panic!("{model}: no states in {row:?}");
        };
        assert_eq!(states.len(), length, "{model}: {row:?}");
    }
}

/// One refuted property ends the check whatever the others are, and a part of
/// a conjunction ends it too. Fairness and an earlier safety error keep the
/// ordinary result, as on Core and in TLC.
#[test]
fn any_unfair_refuted_property_ends_at_a_finite_refutation() {
    let directory =
        std::env::temp_dir().join(format!("dive-symbolic-finite-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    let cycle = "x' = (x + 1) % 3";
    let safety = "SPECIFICATION Spec\nPROPERTY P\n";
    for (next, fair, cfg, expected) in [
        (cycle, "", safety, ("liveness-violation", 12)),
        (cycle, " /\\ WF_x(Next)", safety, ("liveness-violation", 13)),
        (
            cycle,
            "",
            "SPECIFICATION Spec\nPROPERTY P Often\n",
            ("liveness-violation", 12),
        ),
        (
            cycle,
            "",
            "SPECIFICATION Spec\nPROPERTY Bound P\n",
            ("liveness-violation", 12),
        ),
        (
            cycle,
            "",
            "SPECIFICATION Spec\nPROPERTY Never P\n",
            ("liveness-violation", 12),
        ),
        (
            cycle,
            "",
            "SPECIFICATION Spec\nPROPERTY Never Every\n",
            ("liveness-violation", 12),
        ),
        (
            cycle,
            "",
            "SPECIFICATION Spec\nPROPERTY Split\n",
            ("liveness-violation", 12),
        ),
        (
            cycle,
            " /\\ WF_x(Next)",
            "SPECIFICATION Spec\nPROPERTY Never P\n",
            ("liveness-violation", 13),
        ),
        (
            cycle,
            " /\\ WF_x(Next)",
            "SPECIFICATION Spec\nPROPERTY Split\n",
            ("liveness-violation", 13),
        ),
        ("x < 2 /\\ x' = x + 1", "", safety, ("deadlock", 11)),
        (
            "x' = (x + 1) % 30",
            "",
            "SPECIFICATION Spec\nINVARIANT Low\nPROPERTY P\n",
            ("invariant-violation", 12),
        ),
    ] {
        std::fs::write(
            &module,
            format!(
                "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == {next}\nSpec == Init /\\ [][Next]_x{fair}\nP == [](x = 1 => [](x = 1))\nOften == []<>(x = 1)\nBound == [](x < 40)\nNever == <>(x = 5)\nEvery == ~<>TRUE\nSplit == x = 0 /\\ [](x = 1 => [](x = 1)) /\\ <>(x = 5)\nLow == x < 3\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(&config, cfg).unwrap();
        let (row, exit) = finite(&module, &config);
        assert_eq!(
            (row.get("verdict").and_then(Json::as_str), exit),
            (Some(expected.0), expected.1),
            "{next}{fair} {cfg}: {row:?}"
        );
        assert_eq!(
            kind(&row) == Some("bad-prefix"),
            expected == ("liveness-violation", 12),
            "{row:?}"
        );
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// A violation of `V` beside a property whose predicate is a number: replay
/// asks which properties the word violates, and `P` has no answer. TLC stops
/// with an error (exit 255).
#[test]
fn a_violation_beside_a_non_boolean_predicate_is_refused_by_name() {
    let directory =
        std::env::temp_dir().join(format!("dive-non-boolean-atom-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    for property in ["[]<>x", "<>[]x", "[]<><<x'>>_x"] {
        std::fs::write(
            &module,
            format!(
                "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n\
                 Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nV == <>(x = 5)\nP == {property}\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(&config, "SPECIFICATION Spec\nPROPERTY V P\n").unwrap();
        let (row, exit) = finite(&module, &config);
        assert_eq!(exit, 3, "{property}: {row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
        assert!(
            reason.starts_with("the search found a counterexample to V")
                && reason.contains("is integer, not boolean"),
            "{property}: {row:?}"
        );
        assert!(row.get("trace").is_none(), "{property}: {row:?}");
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// A property that no behavior satisfies is reported once one initial state
/// is expanded, as in TLC: an error of that state or of its steps comes
/// before it, and a deeper one does not.
#[test]
fn a_property_false_of_every_behavior_comes_before_a_deeper_error() {
    let directory =
        std::env::temp_dir().join(format!("dive-symbolic-every-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    let property = ("liveness-violation", 12);
    for (init, last, cfg, expected) in [
        ("x = 0", 3, "", property),
        ("x \\in {0, 3}", 3, "", property),
        ("x = 0", 9, "INVARIANT Low\n", property),
        ("x = 0", 9, "PROPERTY Steps\n", property),
        ("x = 3", 3, "", ("deadlock", 11)),
        ("x = 1", 9, "INVARIANT Low\n", ("invariant-violation", 12)),
        ("x = 2", 9, "INVARIANT Low\n", ("invariant-violation", 12)),
        (
            "x = 1",
            9,
            "PROPERTY Steps\n",
            ("action-property-violation", 13),
        ),
    ] {
        for formula in ["~<>TRUE", "\\E i \\in {} : <>(x = i)"] {
            std::fs::write(
                &module,
                format!(
                    "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == {init}\nNext == x < {last} /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nP == {formula}\nLow == x < 2\nSteps == [][x # 1]_x\n====\n"
                ),
            )
            .unwrap();
            std::fs::write(&config, format!("SPECIFICATION Spec\nPROPERTY P\n{cfg}")).unwrap();
            let (row, exit) = finite(&module, &config);
            assert_eq!(
                (row.get("verdict").and_then(Json::as_str), exit),
                (Some(expected.0), expected.1),
                "{init} {last} {cfg} {formula}: {row:?}"
            );
            assert_eq!(
                kind(&row) == Some("bad-prefix"),
                expected == property,
                "{row:?}"
            );
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::from(true)),
                "{row:?}"
            );
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// The instantiated module of
/// [`fairness_inside_an_instance_keeps_its_unknowns_apart`].
const UNKNOWNS: &str = r"---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
A == v' \in 0..2 /\ w' \in 0..2 /\ v' # w'
E == v' \in 0..2 /\ w' \in 0..2 /\ v' = w'
Turn == v' = 1 - v
Read == w = w /\ v' = 1 - v
Flip(p) == p' = 1 - p /\ w' = w
Fact == v < 9
Boxed == Fact /\ SF_v(w' = 1 - w /\ v' = 0 /\ [FALSE]_v)
NotBoxed == Fact /\ ~SF_v(w' = 1 - w /\ v' = 0 /\ [FALSE]_v)
FairA == v < 9 /\ WF_v(A)
FairE == v < 9 /\ WF_v(E)
CanA == v < 9 /\ []<>(ENABLED A)
Step == v = 0 /\ v' = 1 /\ w' = w
Stays == v < 9 /\ <>[](ENABLED Step)
Turns == v < 9 /\ WF_v(Turn)
Reads == v < 9 /\ SF_v(Read)
Passed == v < 9 /\ WF_v(Flip(v))
Weak(p) == Fact /\ WF_v(v' = 1 - v /\ p)
Later(p) == Fact /\ WF_v(v' = 1 - v /\ p' = p)
Can(p) == Fact /\ []<>ENABLED (v' = 1 - v /\ p)
Cannot(p) == Fact /\ []<>~ENABLED (v' = 1 - v /\ p)
CanLater(p) == Fact /\ []<>ENABLED (v' = 1 - v /\ p' = p)
NotWeak(p) == Fact /\ ~WF_v(v' = 1 - v /\ p)
====
";

/// Writing the instance out merges two unknowns of the question.
const JOINED: &str = "ENABLED, WF or SF inside an instance that binds a variable of the action to an expression, or two to one variable";
/// The question reads the next state through a name, under `--compat=tlc`.
const CAPTURED: &str = "ENABLED, WF or SF that reads the next state through an argument or LET name, inside an instance that renames a variable, under --compat=tlc; the default profile can answer it";

/// Checks that each strategy ends with `verdict`, for the reason [`JOINED`] if
/// it is a refusal, and under `--compat=tlc` with a refusal for the reason
/// `compat`, if there is one.
fn answers(module: &Path, config: &Path, verdict: &str, compat: Option<&str>, what: &str) {
    let refused = "unsupported";
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
    ] {
        let profiles = std::iter::once((false, verdict, JOINED))
            .chain(compat.map(|expected| (true, refused, expected)));
        for (compat, verdict, expected) in profiles {
            let what = format!("{what} {strategy:?} compat={compat}");
            let mut request = CheckRequest::new(module.into(), config.into(), strategy.clone());
            request.compat_tlc = compat;
            let mut rows = Vec::new();
            let ended = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            let row = rows.pop().unwrap();
            if verdict == "success" {
                // A search of bounded paths ends so without proving it.
                assert!(
                    matches!(ended, Outcome::Done(Status::Success)),
                    "{what} {row:?}"
                );
                continue;
            }
            assert_eq!(
                row.get("verdict").and_then(Json::as_str),
                Some(verdict),
                "{what} {row:?}"
            );
            if verdict == refused {
                let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
                let reason = reason.strip_prefix("Dive frontend: ").unwrap_or(reason);
                assert_eq!(reason, expected, "{what} {row:?}");
            }
        }
    }
}

/// Inside an instance `v'` and `w'` are two unknowns. Where writing the
/// instance out makes them one (#2671), the question is asked of the
/// instance's own state, and refused under `--compat=tlc`. The verdicts are
/// those TLC gives with `ENABLED` written as `\E` over the next values.
#[test]
fn fairness_inside_an_instance_keeps_its_unknowns_apart() {
    let directory = std::env::temp_dir().join(format!("dive-unknowns-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("G.tla"), UNKNOWNS).unwrap();
    let two = "v <- x, w <- y";
    let one = "v <- x, w <- x";
    let written = r"v <- x, w <- (x + 1) % 2";
    let (holds, fails) = ("success", "liveness-violation");
    for (bound, claim, verdict, compat) in [
        (two, "FairA", holds, None),
        (two, "CanA", holds, None),
        (two, "Stays", fails, None),
        (two, "Boxed", holds, None),
        (two, "NotBoxed", fails, None),
        (one, "FairA", fails, Some(JOINED)),
        (one, "CanA", holds, Some(JOINED)),
        (one, "Stays", fails, Some(JOINED)),
        (one, "Passed", fails, Some(JOINED)),
        (one, "Turns", holds, None),
        (one, "Reads", holds, None),
        (two, "Weak(x' = x)", "unsupported", Some(CAPTURED)),
        (two, "NotWeak(x' = x)", "unsupported", Some(CAPTURED)),
        (two, "Can(x' = x)", "unsupported", Some(CAPTURED)),
        (two, "Cannot(x' = x)", "unsupported", Some(CAPTURED)),
        (two, "CanLater(x)", "unsupported", Some(CAPTURED)),
        (one, "Can(x' = x)", "unsupported", Some(CAPTURED)),
        (written, "Can(x' = x)", "unsupported", Some(CAPTURED)),
        (written, "Cannot(x' = x)", "unsupported", Some(CAPTURED)),
        (two, "Later(x)", "unsupported", Some(CAPTURED)),
        (two, "Weak(x = 0)", holds, None),
        (written, "FairE", fails, Some(JOINED)),
        (written, "Turns", holds, None),
        (written, "Reads", holds, None),
    ] {
        std::fs::write(
            directory.join("M.tla"),
            format!(
                r"---- MODULE M ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE G WITH {bound}
TypeInvariant == x \in 0..2 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Prop == I!{claim}
====
"
            ),
        )
        .unwrap();
        std::fs::write(
            directory.join("M.cfg"),
            "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Prop\n",
        )
        .unwrap();
        let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
        answers(
            &module,
            &config,
            verdict,
            compat,
            &format!("{bound} {claim}"),
        );
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// Whether `x'` written outside an instance with `v <- x` is the `v'` inside is
/// not settled, whichever way it gets into the question: each claim and its
/// opposite are refused. A part from outside that reads only the current state
/// is no such part.
#[test]
fn a_question_with_a_next_state_from_outside_its_instance_is_refused() {
    let directory = std::env::temp_dir().join(format!("dive-outside-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(
        directory.join("G.tla"),
        r"---- MODULE G ----
EXTENDS Integers
VARIABLE v
Keep == v' = v
Can(p) == ENABLED (v' = 1 - v /\ p)
Named(p) == LET D == v' = 1 - v /\ p IN ENABLED D
Weak(p) == WF_v(v' = 1 - v /\ p)
Inner == Can(v' \in 0..1)
====
",
    )
    .unwrap();
    std::fs::write(
        directory.join("Outer.tla"),
        "---- MODULE Outer ----\nVARIABLE m\nN == INSTANCE G WITH v <- m\n====\n",
    )
    .unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    let refused = "unsupported";
    let (often, never) = ("[]<>", "[]<>~");
    let mut rows = Vec::new();
    for bound in ["x", "D", "Dv", "[k |-> x].k"] {
        for question in [
            "I!Can(x' = x)",
            "I!Can(Arg)",
            "I!Can(Same)",
            "I!Can(UNCHANGED x)",
            "I!Can(J!Keep)",
            "I!Can(I!Keep)",
            "I!Can(H!N!Keep)",
            "I!Named(J!Keep)",
            "(LET q == x' = x IN I!Can(q))",
        ] {
            rows.push((bound, "TRUE", format!("{often}{question}"), refused));
            rows.push((bound, "TRUE", format!("{never}{question}"), refused));
        }
        rows.push((bound, "I!Weak(x' = x)", "[]<>(x = 1)".into(), refused));
        rows.push((bound, "I!Weak(x' = x)", "[]<>(x = 5)".into(), refused));
    }
    // Nothing from outside the instance reads the next state here. Trace
    // replay refuses an `ENABLED` beside a configured definition that reads
    // variables, so the violated claims come without one.
    let violated = "liveness-violation";
    for bound in ["x", "D", "Dv"] {
        for (assumed, property, verdict) in [
            ("TRUE", "[]<>I!Can(x = 0)", "success"),
            ("TRUE", "<>[]~I!Can(x = 0)", violated),
            ("TRUE", "[]<>I!Inner", "success"),
            ("TRUE", "[]<>~I!Inner", violated),
            ("I!Weak(x < 9)", "[]<>(x = 1)", "success"),
            ("I!Weak(x < 9)", "[]<>(x = 5)", violated),
        ] {
            if verdict != violated || bound != "Dv" {
                rows.push((bound, assumed, property.into(), verdict));
            }
        }
    }
    for (bound, assumed, property, verdict) in rows {
        let configured = if verdict == violated {
            ""
        } else {
            "CONSTANT Dv <- D\nCONSTANT Same <- Arg\n"
        };
        std::fs::write(
            &config,
            format!("SPECIFICATION Spec\nPROPERTY Prop\n{configured}"),
        )
        .unwrap();
        std::fs::write(
            &module,
            format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nD == x\nDv == 1\nArg == x' = x\nSame == TRUE\n\
                 I == INSTANCE G WITH v <- {bound}\nJ == INSTANCE G WITH v <- x\nH == INSTANCE Outer WITH m <- x\n\
                 Init == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next) /\\ {assumed}\n\
                 Prop == {property}\n====\n"
            ),
        )
        .unwrap();
        let what = format!("v <- {bound}, {assumed}, {property}");
        answers(&module, &config, verdict, None, &what);
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// Models of a random search in which a mapping writes two unknowns out as
/// one, or binds one to an expression. TLC gives these verdicts, and gives
/// them too with `ENABLED` written as `\E`.
#[test]
fn mapped_fairness_beside_an_initial_conjunct_agrees_with_tlc() {
    let directory = std::env::temp_dir().join(format!("dive-beside-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Q\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    for (claim, bound, init, next, fair, verdict) in [
        (
            r"w # 0 /\ SF_<<v, w>>(v' = (v + 1) % 3 /\ w' = w)",
            "v <- x, w <- (x + 1) % 2",
            r"x = 0 /\ y = 0",
            r"x' \in 0..1 /\ y' = 2",
            "",
            "liveness-violation",
        ),
        (
            r"v = w /\ (SF_<<v, w>>(v' = (v + 1) % 3 /\ w' = w) => []<>(v = 1))",
            "v <- 0, w <- x",
            r"x = 0 /\ y = 1",
            r"x = 2 /\ x' = 0 /\ y' = 1",
            r"/\ SF_<<x, y>>(Next)",
            "success",
        ),
        (
            r"v = w /\ []<>(ENABLED (v' = (v + 1) % 3 /\ w' = w))",
            "v <- x, w <- x",
            r"x = 2 /\ y = 2",
            r"(y' = (y + 1) % 3 /\ x' = x) \/ (x' = (x + 1) % 3 /\ y' = y)",
            r"/\ SF_<<x, y>>(Next)",
            "success",
        ),
    ] {
        std::fs::write(
            directory.join("G.tla"),
            format!("---- MODULE G ----\nEXTENDS Integers\nVARIABLES v, w\nP == {claim}\n====\n"),
        )
        .unwrap();
        std::fs::write(
            &module,
            format!(
                r"---- MODULE M ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE G WITH {bound}
TypeInvariant == x \in 0..2 /\ y \in 0..2
Init == {init}
Next == {next}
Spec == Init /\ [][Next]_<<x, y>> {fair}
Q == I!P
====
"
            ),
        )
        .unwrap();
        answers(&module, &config, verdict, Some(JOINED), claim);
    }
    std::fs::remove_dir_all(directory).unwrap();
}

const TURNS: &str = r"---- MODULE G ----
EXTENDS Integers
VARIABLE v
Up == v = 0 /\ v' = 2
Fair == WF_v(Up)
Weak == v < 9 /\ WF_v(Up)
Rises == v < 9 /\ (v = 0 ~> v = 2)
Falls == v < 9 /\ (v = 2 ~> v = 0)
====
";

/// The behavior is fair to an action of one instance and the property is read
/// through another. Each fairness formula keeps its own mapping: `I` turns
/// the values of `x` around, so its `Up` is the step from 2 to 0.
#[test]
fn fairness_of_an_instance_action_meets_a_mapped_property() {
    let directory = std::env::temp_dir().join(format!("dive-both-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("G.tla"), TURNS).unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Prop\n",
    )
    .unwrap();
    let (holds, fails) = ("success", "liveness-violation");
    for (fair, claim, verdict) in [
        ("I!Fair", "D!Falls", holds),
        ("I!Fair", "D!Rises", fails),
        ("I!Fair", "I!Rises", holds),
        ("I!Fair", "I!Weak", holds),
        ("I!Fair", "D!Weak", fails),
        ("WF_x(D!Up)", "I!Falls", holds),
        ("WF_x(D!Up)", "I!Rises", fails),
        ("WF_x(D!Up)", "I!Weak", fails),
        ("WF_x(D!Up)", "D!Weak", holds),
        (r"I!Fair /\ WF_x(D!Up)", "I!Weak", holds),
        (r"I!Fair /\ WF_x(D!Up)", "I!Falls", holds),
    ] {
        std::fs::write(
            &module,
            format!(
                r"---- MODULE M ----
EXTENDS Integers
VARIABLE x
I == INSTANCE G WITH v <- 2 - x
D == INSTANCE G WITH v <- x
TypeInvariant == x \in 0..2
Init == x = 0
Next == (x = 0 /\ x' = 2) \/ (x = 2 /\ x' = 0)
Spec == Init /\ [][Next]_x /\ {fair}
Prop == {claim}
====
"
            ),
        )
        .unwrap();
        answers(&module, &config, verdict, None, &format!("{fair} {claim}"));
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// The instance's own state does not separate an unknown of the root module
/// from the variable of the same name that the instance shares. These
/// questions stay refused.
#[test]
fn unknowns_the_own_state_does_not_separate_are_refused() {
    let directory = std::env::temp_dir().join(format!("dive-inseparable-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(
        directory.join("G.tla"),
        r"---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
Weak(p) == v < 9 /\ WF_v(v' = 1 - v /\ p)
Never(p) == v < 9 /\ []<>~ENABLED (v' = 1 - v /\ p)
====
",
    )
    .unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Prop\n",
    )
    .unwrap();
    for claim in ["I!Weak(v' = v)", "I!Never(v' = v)"] {
        std::fs::write(
            &module,
            format!(
                r"---- MODULE M ----
EXTENDS Integers
VARIABLES v, y
I == INSTANCE G WITH w <- 1 - y
TypeInvariant == v \in 0..1 /\ y \in 0..1
Init == v = 0 /\ y = 0
Next == v' = 1 - v /\ y' = y
Spec == Init /\ [][Next]_<<v, y>> /\ WF_<<v, y>>(Next)
Prop == {claim}
====
"
            ),
        )
        .unwrap();
        answers(&module, &config, "unsupported", Some(CAPTURED), claim);
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// `<<v' = 0>>_w` looks like an update of one field where an instance binds
/// `v` and `w` to the same thing, but leaves `w'` free: it is enabled in every
/// state. The projected update found it disabled where `v` is 0 and reported
/// that this property holds.
#[test]
fn an_update_of_one_field_does_not_stand_for_two_unknowns() {
    let directory = std::env::temp_dir().join(format!("dive-one-field-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(
        directory.join("G.tla"),
        r"---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
Sets == WF_w(v # 1 /\ v' = 0)
====
",
    )
    .unwrap();
    std::fs::write(
        directory.join("M.tla"),
        r"---- MODULE M ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE G WITH v <- x, w <- x
TypeInvariant == x \in 0..1 /\ y \in 0..2
Init == x = 0 /\ y = 1
Next == \/ x' = 1 - x /\ y' = y
        \/ y' = (y + 1) % 3 /\ x' = x
Spec == Init /\ [][Next]_<<x, y>>
Prop == I!Sets
====
",
    )
    .unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Prop\n",
    )
    .unwrap();
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        for compat in [false, true] {
            let mut request = CheckRequest::new(module.clone(), config.clone(), strategy.clone());
            request.compat_tlc = compat;
            let mut rows = Vec::new();
            symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            let row = rows.pop().unwrap();
            assert_eq!(
                row.get("verdict").and_then(Json::as_str),
                Some("unsupported"),
                "{strategy:?} compat={compat} {row:?}"
            );
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// TLC takes the variable of a primed name for another one where an instance
/// renames it, so the engines refuse such a name under `--compat=tlc`. They
/// reported the wrong verdict.
#[test]
fn a_captured_primed_name_is_refused_under_compat_tlc() {
    let directory =
        repository("conformance/corpus/instance-enabled-argument/specifications/EnabledArgument");
    for model in [
        "CapturedArgument",
        "CapturedNotArgument",
        "CapturedLet",
        "CapturedNotLet",
        "RenamedNamed",
        "RenamedNotNamed",
    ] {
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let mut request = CheckRequest::new(
                directory.join(if model.starts_with("Captured") {
                    "Captured.tla"
                } else {
                    "Renamed.tla"
                }),
                directory.join(format!("{model}.cfg")),
                strategy.clone(),
            );
            request.compat_tlc = true;
            let mut rows = Vec::new();
            symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
            let row = rows.pop().unwrap();
            assert_eq!(
                row.get("verdict").and_then(Json::as_str),
                Some("unsupported"),
                "{model} {strategy:?} {row:?}"
            );
        }
    }
}

/// Definitions of a module, the question, whether it holds, and whether TLC
/// can take a primed name in it for another variable.
type PrimedName = (&'static str, &'static str, bool, bool);

const PRIMED_NAMES: [PrimedName; 18] = [
    (
        "Both(p) == ENABLED (p' = 0 /\\ v' = 1)",
        "Both(v)",
        false,
        true,
    ),
    (
        "Low(p) == ENABLED (p' = 0 /\\ v' = 1)\nHigh(q) == Low(q)",
        "High(v)",
        false,
        true,
    ),
    (
        "Set(q) == q' = 0\nBoth(p) == ENABLED (Set(p) /\\ v' = 1)",
        "Both(v)",
        false,
        true,
    ),
    ("", "LET s == v IN ENABLED (s' = 0 /\\ v' = 1)", false, true),
    (
        "Both(p) == LET s == p IN ENABLED (s' = 0 /\\ v' = 1)",
        "Both(v)",
        false,
        true,
    ),
    (
        "Both(p) == ENABLED (LET s == p IN s' = 0 /\\ v' = 1)",
        "Both(v)",
        false,
        true,
    ),
    (
        "Both(p) == ENABLED (UNCHANGED p /\\ v' = 1 - v)",
        "Both(v)",
        false,
        true,
    ),
    (
        "Both(p) == ENABLED (v' = 1 - v /\\ [FALSE]_p)",
        "Both(v)",
        false,
        true,
    ),
    ("Both(p) == ENABLED <<v' = v>>_p", "Both(v)", false, true),
    ("W(p) == WF_v(p' = p /\\ v' = 1 - v)", "W(v)", true, true),
    ("W(p) == WF_p(v' = v)", "W(v)", true, true),
    (
        "Now(p) == ENABLED (p \\in 0..1 /\\ v' = 1)",
        "Now(v)",
        true,
        false,
    ),
    (
        "Now(p) == WF_v(p \\in 0..1 /\\ v' = v)",
        "Now(v)",
        true,
        false,
    ),
    (
        "Set(p) == p' = 0",
        "ENABLED (Set(v) /\\ v' = 1)",
        false,
        false,
    ),
    ("Set(p) == p' = p", "WF_v(Set(v))", true, false),
    (
        "Ap(F(_)) == F(v)",
        "ENABLED (Ap(LAMBDA h : h' = 0) /\\ v' = 1)",
        false,
        false,
    ),
    (
        "Both(p) == LET A == p' = 0 /\\ v' = 1 IN ENABLED A",
        "Both(v)",
        false,
        true,
    ),
    (
        "",
        "LET s == v IN LET A == s' = 0 IN ENABLED (A /\\ v' = 1)",
        false,
        true,
    ),
];

/// The same when the name stands for a variable and is primed itself, as in
/// `Both(v)` with `Both(p) == ENABLED (p' = 0 /\ v' = 1)`. TLC reads that `p'`
/// as the next value of what the instance binds `v` to and the `v'` beside it
/// as another unknown, so `Both(v)` is true there. With `--compat=tlc` the
/// engines gave the answers of the default profile. A name that is only read
/// now, or given inside the question, is answered in both profiles.
#[test]
fn a_name_that_is_primed_is_refused_under_compat_tlc() {
    let directory = std::env::temp_dir().join(format!("dive-primed-name-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    std::fs::write(&config, "SPECIFICATION Spec\nPROPERTY Prop\n").unwrap();
    for (definitions, question, holds, taken) in PRIMED_NAMES {
        let inner = format!(
            "---- MODULE G ----\nEXTENDS Integers\nVARIABLE v\n{definitions}\nQ == {question}\n====\n"
        );
        std::fs::write(directory.join("G.tla"), inner).unwrap();
        let fair = definitions.contains("WF_") || question.contains("WF_");
        let often = if fair { "" } else { "[]<>" };
        for (not, holds) in [("", holds), ("~", !holds)] {
            let text = format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nI == INSTANCE G WITH v <- x\n\
                 Init == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x\n\
                 Prop == {often}{not}I!Q\n====\n"
            );
            std::fs::write(&module, text).unwrap();
            let verdict = if holds {
                "success"
            } else {
                "liveness-violation"
            };
            let what = format!("{definitions} {not}{question}");
            answers(&module, &config, verdict, taken.then_some(CAPTURED), &what);
            if !taken {
                for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                    let mut request =
                        CheckRequest::new(module.clone(), config.clone(), strategy.clone());
                    request.compat_tlc = true;
                    let mut rows = Vec::new();
                    symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
                    let row = rows.pop().unwrap();
                    let found = row.get("verdict").and_then(Json::as_str);
                    assert_eq!(found, Some(verdict), "{what} {strategy:?} {row:?}");
                }
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// A name that a `LET` around the question gives to a variable, primed beside
/// another name. In the first an engine found a counterexample that did not hold
/// up in TLC's reading.
#[test]
fn a_let_name_that_is_primed_is_refused_under_compat_tlc() {
    let directory = std::env::temp_dir().join(format!("dive-primed-let-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (directory.join("M.tla"), directory.join("M.cfg"));
    std::fs::write(&config, "SPECIFICATION Spec\nPROPERTY Prop\n").unwrap();
    for (definitions, question, holds) in [
        (
            "B(p) == LET s == v IN ENABLED (p' = 0 /\\ s' = 1)",
            "B(v)",
            false,
        ),
        (
            "",
            "LET s == v IN LET t == w IN ENABLED (s' = 0 /\\ t' = 1)",
            true,
        ),
    ] {
        let inner = format!(
            "---- MODULE G ----\nEXTENDS Integers\nVARIABLES v, w\n{definitions}\nQ == {question}\n====\n"
        );
        std::fs::write(directory.join("G.tla"), inner).unwrap();
        for (not, holds) in [("", holds), ("~", !holds)] {
            let text = format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\n\
                 I == INSTANCE G WITH v <- x, w <- y\nInit == x = 0 /\\ y = 0\n\
                 Next == x' = 1 - x /\\ y' = y\nSpec == Init /\\ [][Next]_<<x, y>>\n\
                 Prop == []<>{not}I!Q\n====\n"
            );
            std::fs::write(&module, text).unwrap();
            let verdict = if holds {
                "success"
            } else {
                "liveness-violation"
            };
            let what = format!("{definitions} {not}{question}");
            answers(&module, &config, verdict, Some(CAPTURED), &what);
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// `UNCHANGED u` leaves `w'` free where an instance binds `u` and `w` to one
/// variable, so the subscript can change and the action is enabled for ever at
/// `x = 3`. The engines answered as if it were not. They may refuse; an answer
/// has to be the true one. The last claim holds: there `w'` is not free.
#[test]
fn a_subscript_keeps_a_free_unknown_that_an_instance_merges() {
    let directory = std::env::temp_dir().join(format!("dive-subscript-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(
        directory.join("N.tla"),
        r"---- MODULE N ----
VARIABLES m, d
J == INSTANCE A WITH u <- m, w <- m, v <- m, done <- d
Claim == J!Claim
====
",
    )
    .unwrap();
    let violated = ["liveness-violation", "invariant-violation"];
    let one = "INSTANCE A WITH u <- x, w <- x, v <- x, done <- x >= 2";
    let nested = "INSTANCE N WITH m <- x, d <- x >= 2";
    let expression = "INSTANCE A WITH u <- x, w <- 3 - x, v <- x, done <- x >= 2";
    for (instance, kind, claim, holds) in [
        (one, "PROPERTY", r"WF_<<w, done>>(Act)", false),
        (one, "PROPERTY", r"SF_<<w, done>>(Act)", false),
        (one, "PROPERTY", r"WF_<<w, v>>(Act)", false),
        (one, "PROPERTY", r"[]<>~ENABLED <<Act>>_<<w, done>>", false),
        (one, "INVARIANT", r"~ENABLED <<Act>>_<<w, done>>", false),
        (nested, "PROPERTY", r"WF_<<w, done>>(Act)", false),
        (expression, "PROPERTY", r"WF_<<w, done>>(Act)", false),
        (one, "PROPERTY", r"WF_<<w, done>>(Keep)", true),
    ] {
        // Only the claim: an unused ENABLED in the module is refused as well.
        std::fs::write(
            directory.join("A.tla"),
            format!(
                r"---- MODULE A ----
VARIABLES u, w, v, done
Act == /\ done
       /\ done' = TRUE
       /\ UNCHANGED u
Keep == /\ done
        /\ done' = TRUE
        /\ UNCHANGED <<u, w>>
Claim == {claim}
====
"
            ),
        )
        .unwrap();
        let module = directory.join("M.tla");
        std::fs::write(
            &module,
            format!(
                r"---- MODULE M ----
EXTENDS Integers
VARIABLES x, y
I == {instance}
TypeInvariant == x \in 0..3 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == \/ x = 1 /\ x' = 3 /\ y' = y
        \/ y < 2 /\ x' = 3 /\ y' = y
Spec == Init /\ [][Next]_<<x, y>>
Prop == I!Claim
====
"
            ),
        )
        .unwrap();
        let config = directory.join("M.cfg");
        std::fs::write(
            &config,
            format!(
                "SPECIFICATION Spec\nINVARIANT TypeInvariant\n{kind} Prop\nCHECK_DEADLOCK FALSE\n"
            ),
        )
        .unwrap();
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![6], None, PathReceipt::default()),
        ] {
            for compat in [false, true] {
                let mut request =
                    CheckRequest::new(module.clone(), config.clone(), strategy.clone());
                request.compat_tlc = compat;
                let mut rows = Vec::new();
                symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
                let row = rows.pop().unwrap();
                let verdict = row.get("verdict").and_then(Json::as_str).unwrap();
                assert!(
                    verdict == "unsupported" || violated.contains(&verdict) != holds,
                    "{instance} {claim} {strategy:?} compat={compat} {row:?}"
                );
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
