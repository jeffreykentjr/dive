//! State predicates named under `PROPERTY`. Only the initial states have to
//! satisfy them.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Row, Status, Strategy};
use symbolic_golden::{Checked, number};

const CORPUS: &str = "symbolic-state-property";
const MODELS: &[&str] = &["Seat", "Seat/SeatServed"];

#[test]
fn a_predicate_of_the_initial_state_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)?;
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

fn module(init: &str, predicate: &str) -> String {
    format!(
        "---- MODULE Model ----\nEXTENDS Integers\nVARIABLES x, y\n\
         Init == {init}\nNext == x' = (x + 1) % 4 /\\ UNCHANGED y\n\
         Spec == Init /\\ [][Next]_<<x, y>>\nProp == {predicate}\n\
         Early == x # 0\nLate == x < 3\n====\n"
    )
}

fn verdict_of(row: &Row) -> &str {
    match row.get("verdict") {
        Some(Json::Str(verdict)) => verdict,
        _ => "",
    }
}

/// Each predicate that the initial states satisfy, and its opposite, in the
/// three strategies.
#[test]
fn a_predicate_and_its_opposite_match_core() -> Checked {
    for (init, predicate) in [
        ("x = 0 /\\ y = 0", "x = 0"),
        ("x \\in 1..2 /\\ y = 0", "x # 0"),
        ("x \\in 0..2 /\\ y \\in 0..1", "x \\in 0..2 /\\ y \\in 0..1"),
        ("x \\in 0..2 /\\ y = 0", "\\A k \\in 0..1 : x # k + 3"),
        ("x = 0 /\\ y = 0", "\\A k \\in 1..2 : x # k /\\ y # k"),
        (
            "x = 0 /\\ y = 0",
            "LET z == x + 1 IN \\A k \\in 2..3 : z # k",
        ),
        ("x = 0 /\\ y = 0", "ENABLED Next"),
    ] {
        for (predicate, holds) in [
            (predicate.to_owned(), true),
            (format!("~({predicate})"), false),
        ] {
            let source = module(init, &predicate);
            let config = "SPECIFICATION Spec\nPROPERTY Prop\n";
            let (core, _, _) = symbolic_golden::inline("state-property", &source, config)?;
            let verdict = if holds {
                "success"
            } else {
                "property-violation"
            };
            assert_eq!(core["verdict"], verdict, "{source}: {core}");
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                symbolic_golden::paths(),
            ] {
                let (status, row) =
                    symbolic_golden::strategy("state-property", &source, config, strategy)?;
                if holds {
                    assert_eq!(status, Status::Success, "{source}: {row:?}");
                    if number(&row, "distinct").is_some() {
                        let counted = core["statistics"]["distinct"].as_u64();
                        assert_eq!(number(&row, "distinct"), counted, "{source}");
                    }
                } else {
                    assert_eq!(status, Status::Violation, "{source}: {row:?}");
                    assert_eq!(verdict_of(&row), verdict, "{source}: {row:?}");
                    assert!(format!("{row:?}").contains("Str(\"Prop\")"), "{row:?}");
                }
            }
        }
    }
    Ok(())
}

/// The initial state's invariants come before its properties, and a later
/// state's after them.
#[test]
fn an_invariant_of_the_same_state_comes_first() -> Checked {
    for (invariant, predicate, verdict) in [
        ("Early", "x = 1", "invariant-violation"),
        ("Early", "x = 0", "invariant-violation"),
        ("Late", "x = 1", "property-violation"),
        ("Late", "x = 0", "invariant-violation"),
    ] {
        let source = module("x = 0 /\\ y = 0", predicate);
        let config = format!("SPECIFICATION Spec\nINVARIANT {invariant}\nPROPERTY Prop\n");
        let (core, status, row) = symbolic_golden::inline("state-property", &source, &config)?;
        assert_eq!(core["verdict"], verdict, "{source}: {core}");
        assert_eq!(status, Status::Violation, "{source}: {row:?}");
        assert_eq!(verdict_of(&row), verdict, "{source}: {row:?}");
    }
    Ok(())
}

/// A predicate without a value on an initial state is no success.
#[test]
fn a_predicate_without_a_value_is_not_success() -> Checked {
    for predicate in ["1 \\div x = 1", "x + 1", "(CHOOSE k \\in {1} : k = x) = 1"] {
        let source = module("x = 0 /\\ y = 0", predicate);
        let config = "SPECIFICATION Spec\nPROPERTY Prop\n";
        let (core, status, row) = symbolic_golden::inline("state-property", &source, config)?;
        assert_ne!(core["verdict"], "success", "{source}: {core}");
        assert_ne!(status, Status::Success, "{source}: {row:?}");
        assert_ne!(verdict_of(&row), "property-violation", "{source}: {row:?}");
    }
    Ok(())
}

/// TLC checks the parts of `\A k \in S : P /\ Q` for one `k` after the other.
/// The first part that is false for the first `k` is the one reported, also
/// where another one is false for a later `k`.
#[test]
fn the_first_broken_part_is_the_one_tlc_names() -> Checked {
    for (x, predicate, column) in [
        // False: the second part at 0, the first at 1.
        (1, "\\A k \\in 0..1 : x # k /\\ x # k + 1", 34),
        (1, "\\A k \\in 0..1 : x # k + 1 /\\ x # k", 25),
        (0, "\\A k \\in 0..1 : x # k /\\ x # k + 1", 25),
        (2, "\\A k \\in 0..1 : x # k /\\ x # k + 1", 34),
        (1, "\\A k, j \\in 0..1 : x # k /\\ x # k + 1", 37),
        (1, "\\A k \\in 0..1 : LET z == k + 1 IN x # k /\\ x # z", 52),
        (
            1,
            "\\A k \\in 0..1 : (\\A j \\in 0..1 : x # k + j) /\\ x # k",
            42,
        ),
    ] {
        for wrapped in [false, true] {
            let around = if wrapped { "Both" } else { "Prop" };
            let source = module(&format!("x = {x} /\\ y = 0"), predicate)
                .replace("====\n", "Both == Prop /\\ [][Next]_<<x, y>>\n====\n");
            let config = format!("SPECIFICATION Spec\nPROPERTY {around}\n");
            let (core, _, _) = symbolic_golden::inline("part-order", &source, &config)?;
            assert_eq!(core["verdict"], "property-violation", "{source}: {core}");
            let name = core["counterexample"]["trace"]["ending"]["name"]
                .as_str()
                .unwrap_or_default();
            assert!(
                name.contains(&format!("col {column} to")),
                "{predicate}: {name}"
            );
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                symbolic_golden::paths(),
            ] {
                let (status, row) =
                    symbolic_golden::strategy("part-order", &source, &config, strategy)?;
                assert_eq!(status, Status::Violation, "{source}: {row:?}");
                let named = |place: Option<&Json>| {
                    place
                        .and_then(|ending| ending.get("name"))
                        .and_then(Json::as_str)
                        .map(ToOwned::to_owned)
                };
                assert_eq!(named(row.get("ending")).as_deref(), Some(name), "{row:?}");
                let trace = row.get("trace").and_then(|trace| trace.get("ending"));
                assert_eq!(named(trace).as_deref(), Some(name), "{row:?}");
            }
        }
    }
    Ok(())
}
