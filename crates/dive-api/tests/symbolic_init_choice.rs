//! `x \in S` in `Init` where the members of `S` are functions of records,
//! of functions or of sets, or are too many to enumerate.
//!
//! The choice stays symbolic, one independent choice per key and field, and
//! the counts are TLC's: one generated state per member of `S` that the
//! rest of `Init` admits.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, PathReceipt, Row, Status, Strategy};
use symbolic_golden::{Checked, check, golden, number};

const CORPUS: &str = "symbolic-init-choice";
const COUNTS: [(&str, &str); 3] = [
    ("distinct", "distinct_states"),
    ("generated", "states_generated"),
    ("depth", "depth"),
];

/// The models one enumeration could hold, which every route answers.
const MODELS: &[&str] = &[
    "InitChoice",
    "InitChoiceInferred",
    "InitChoiceEmptyDomain",
    "InitChoiceEmptyRange",
];

fn matches_tlc(name: &str, strategy: Strategy, compat_tlc: bool) -> Checked {
    let expected = golden(CORPUS, name)?;
    assert_eq!(expected["verdict"], "success", "{name}");
    let (status, row) = check(CORPUS, name, strategy, compat_tlc)?;
    assert_eq!(status, Status::Success, "{name}: {row:?}");
    for (ours, theirs) in COUNTS {
        assert_eq!(
            number(&row, ours),
            expected["counts"][theirs].as_u64(),
            "{name} {ours}: {row:?}"
        );
    }
    Ok(())
}

fn reason(row: &Row) -> Option<&str> {
    row.get("reason").and_then(Json::as_str)
}

#[test]
fn searches_match_tlc() -> Checked {
    for name in MODELS {
        for compat_tlc in [false, true] {
            matches_tlc(name, Strategy::Symbolic, compat_tlc)?;
            matches_tlc(name, Strategy::compiled(1), compat_tlc)?;
        }
    }
    Ok(())
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    for name in ["InitChoice", "InitChoiceInferred", "InitChoiceEmptyDomain"] {
        symbolic_golden::paths_match_tlc(CORPUS, &[name])?;
    }
    Ok(())
}

/// The invariant fails two steps from one member of the set alone.
#[test]
fn the_violation_is_found_and_replayed() -> Checked {
    let name = "InitChoiceViolation";
    symbolic_golden::search_matches_tlc(CORPUS, &[name])?;
    symbolic_golden::paths_match_tlc(CORPUS, &[name])?;
    let (status, row) = check(CORPUS, name, Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    assert_eq!(number(&row, "depth"), Some(3), "{row:?}");
    Ok(())
}

/// 262,144 initial states. The compiled search starts from a list of them,
/// which its limit does not admit.
#[test]
fn a_set_past_the_enumeration_limit_is_counted() -> Checked {
    let name = "InitChoiceLarge";
    matches_tlc(name, Strategy::Symbolic, false)?;
    symbolic_golden::paths_match_tlc(CORPUS, &[name])?;
    let (status, row) = check(CORPUS, name, Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        reason(&row),
        Some("Init exceeds 100000 expanded witnesses"),
        "{row:?}"
    );
    Ok(())
}

/// A model with `init` and, when `bound` is given, that type invariant.
fn module(init: &str, bound: Option<&str>) -> (String, String) {
    let source = format!(
        "---- MODULE Model ----
EXTENDS Integers, FiniteSets
VARIABLES x, y, n
S == 1..2
Rec == [a : 0..1, f : [S -> 0..1]]
Copy(v) == v[1].a
TypeOK == {}
Init == {init}
Next == /\\ n < 2
        /\\ n' = n + 1
        /\\ \\E i \\in S : x' = [x EXCEPT ![i].f[1] = 1 - @, ![i].a = 1]
        /\\ y' = y
Inv == n \\in 0..2
====
",
        bound.unwrap_or("TRUE")
    );
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    (source, config.to_owned())
}

/// Checks `init` against Core, over the layout `bound` declares and over
/// one inferred from `init`.
fn agrees(name: &str, init: &str, bound: &str) -> Checked {
    for (kind, bound) in [("given", Some(bound)), ("inferred", None)] {
        let (source, config) = module(init, bound);
        let (core, status, row) =
            symbolic_golden::inline(&format!("init-choice-{name}-{kind}"), &source, &config)?;
        assert_eq!(core["verdict"], "success", "{name}: {core}");
        assert_eq!(status, Status::Success, "{name} {kind}: {row:?}");
        for (key, _) in COUNTS {
            assert_eq!(
                number(&row, key),
                core["statistics"][key].as_u64(),
                "{name} {kind} {key}: {row:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn shapes_around_a_choice_agree_with_core() -> Checked {
    let record = r"x \in [S -> Rec] /\ y \in 0..1 /\ n \in 0..2";
    for (name, init) in [
        ("plain", r"x \in [S -> Rec] /\ y = 0 /\ n = 0"),
        (
            "after-others",
            r"n \in 0..1 /\ y \in 0..1 /\ x \in [S -> Rec]",
        ),
        ("dependent", r"x \in [S -> Rec] /\ y = x[2].f[1] /\ n = 0"),
        ("called", r"x \in [S -> Rec] /\ y = Copy(x) /\ n = x[2].a"),
        (
            "constrained",
            r"x \in [S -> Rec] /\ x[1].a = 0 /\ x[2].f = x[1].f /\ y = 0 /\ n = 0",
        ),
        (
            "constrained-everywhere",
            r"x \in [S -> Rec] /\ (\A i \in S : x[i].a = 0) /\ y = 0 /\ n = 0",
        ),
        (
            "excluded",
            r"x \in [S -> Rec] /\ y = 0 /\ n = 0 /\ x[1].a = 2",
        ),
        (
            "one-test",
            r"x \in [S -> Rec] /\ y = 0 /\ n = 0 /\ (x[1].a = 0 \/ x[2].a = 0)",
        ),
        (
            "two-arms",
            r"n = 0 /\ x \in [S -> Rec] /\ ((x[1].a = 0 /\ y = 0) \/ (x[2].a = 0 /\ y = 0))",
        ),
        (
            "overlapping-sets",
            r"n = 0 /\ y = 0 /\ (x \in [S -> Rec] \/ x \in [S -> [a : {0}, f : [S -> 0..1]]])",
        ),
        (
            "conditional",
            r"x \in [S -> Rec] /\ y = 0 /\ (IF x[1].a = 0 THEN n = 0 ELSE n \in 0..1)",
        ),
        (
            "case",
            r"x \in [S -> Rec] /\ y = 0 /\ (CASE x[1].a = 0 -> n = 0 [] x[1].a = 1 -> n = 1)",
        ),
        (
            "quantified",
            r"\E k \in 0..1 : x \in [S -> [a : {k}, f : [S -> 0..1]]] /\ y = k /\ n = 0",
        ),
        (
            "varying-range",
            r"y \in 0..1 /\ x \in [S -> [a : 0..y, f : [S -> 0..1]]] /\ n = 0",
        ),
        (
            "repeated-members",
            r"x \in [S -> [a : {1, 1, 0}, f : [S -> {k % 2 : k \in 1..4}]]] /\ y = 0 /\ n = 0",
        ),
        (
            "chosen-from-a-choice",
            r"x \in [S -> Rec] /\ y \in 0..x[1].a /\ n = 0",
        ),
        (
            "partial-under-a-guard",
            r"x \in [S -> Rec] /\ y = (IF x[1].a = 0 THEN 0 ELSE 1 \div x[1].a) /\ n = 0",
        ),
    ] {
        agrees(name, init, record)?;
    }
    Ok(())
}

/// Another variable takes a field of the choice that `Init` keeps below
/// the field's own range, whose three values leave a spare code.
#[test]
fn a_field_read_under_a_later_guard_agrees_with_core() -> Checked {
    let wide = r"x \in [S -> [a : 0..2, f : [S -> 0..1]]]";
    agrees(
        "read-under-a-guard",
        &format!(r"{wide} /\ x[1].a < 2 /\ y = x[1].a /\ n = x[2].a"),
        &format!(r"{wide} /\ y \in 0..1 /\ n \in 0..2"),
    )
}

/// A second chosen variable, copied and read, and other ranges.
#[test]
fn other_ranges_agree_with_core() -> Checked {
    let record = r"x \in [S -> Rec] /\ n \in 0..2 /\ ";
    for (name, y, bound) in [
        (
            "two-choices",
            r"y \in [S -> [S -> 0..2]] /\ y[1][1] = x[1].a",
            r"y \in [S -> [S -> 0..2]]",
        ),
        ("copy", "y = x", r"y \in [S -> Rec]"),
        ("copied-field", "y = x[2].f", r"y \in [S -> 0..1]"),
        (
            "sets",
            r"y \in [S -> SUBSET {1, 2, 3}] /\ Cardinality(y[1]) = x[1].a",
            r"y \in [S -> SUBSET {1, 2, 3}]",
        ),
        (
            "record-of-functions",
            r"y \in [g : [S -> [S -> 0..1]], s : SUBSET {5}] /\ y.g[2][1] = 1",
            r"y \in [g : [S -> [S -> 0..1]], s : SUBSET {5}]",
        ),
        (
            "tuples",
            r"y \in [S -> [q : {<<>>, <<1>>, <<2, 1>>}, f : [{3} -> {TRUE}]]]",
            r"y \in [S -> [q : {<<>>, <<1>>, <<2, 1>>}, f : [{3} -> {TRUE}]]]",
        ),
    ] {
        let init = format!(r"x \in [S -> Rec] /\ n = 0 /\ {y}");
        agrees(name, &init, &format!("{record}{bound}"))?;
    }
    Ok(())
}

/// A type invariant narrower than the set never drops the states it does
/// not cover: they are its violation.
#[test]
fn a_narrow_type_invariant_is_violated() -> Checked {
    let (source, config) = module(
        r"x \in [S -> Rec] /\ y = 0 /\ n = 0",
        Some(r"x \in [S -> [a : {0}, f : [S -> 0..1]]] /\ y \in 0..1 /\ n \in 0..2"),
    );
    let (core, status, row) = symbolic_golden::inline("init-choice-narrow", &source, &config)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(number(&row, "depth"), Some(1), "{row:?}");
    Ok(())
}

/// Two times 10^18 initial states, which no enumeration reaches.
#[test]
fn a_huge_set_is_counted_exactly() -> Checked {
    let source = "---- MODULE Model ----
EXTENDS Integers
VARIABLES x, n
Rec == [a : 0..9, f : [1..2 -> 0..9]]
TypeOK == x \\in [1..6 -> Rec] /\\ n \\in 0..1
Init == x \\in [1..6 -> Rec] /\\ n \\in 0..1
Next == n = 1 /\\ n' = 0 /\\ x' = [x EXCEPT ![1].a = 9 - @]
====
";
    let folder = std::env::temp_dir().join(format!("dive-init-choice-huge-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let (file, cfg) = (folder.join("Model.tla"), folder.join("Model.cfg"));
    std::fs::write(&file, source)?;
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )?;
    let strategies = [
        Strategy::Symbolic,
        Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
    ];
    for (index, strategy) in strategies.into_iter().enumerate() {
        let (status, row) = symbolic_golden::run(file.clone(), cfg.clone(), strategy, false)?;
        assert_eq!(status, Status::Success, "{row:?}");
        if index == 0 {
            let expected = 1_000_000_000_000_000_000_u64;
            assert_eq!(number(&row, "distinct"), Some(2 * expected), "{row:?}");
            assert_eq!(number(&row, "generated"), Some(3 * expected), "{row:?}");
        }
    }
    std::fs::remove_dir_all(&folder)?;
    Ok(())
}
