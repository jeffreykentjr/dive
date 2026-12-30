//! Membership in `Seq(S)` (#1978).

use crate::symbolic_golden;

use dive_api::symbolic::Status;
use dive_symbolic::Json;
use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-seq-membership";
const MODELS: &[&str] = &[
    "SeqMember",
    "SeqMemberViolation",
    "LetMember",
    "LetMember/LetMemberPuts",
];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

/// TLC evaluates the whole set before it looks at the elements, so a failing
/// operand is an error although the empty sequence has none.
#[test]
fn a_failing_operand_of_an_empty_sequence_is_not_success() -> Checked {
    for (name, set) in [
        ("seq-of-powersets", r"Seq(SUBSET [ext : Seq({1 \div 0})])"),
        ("seq-of-seq", r"Seq(Seq({1 \div 0}))"),
        ("seq-of-functions", r"Seq([{1 \div 0} -> Nat])"),
        ("seq-of-range", r"Seq(Seq((1 \div 0)..2))"),
    ] {
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Integers, Sequences\nVARIABLE x\n\
             TypeOK == x \\in 0..1\nInit == x = 0\nNext == x' = 1 - x\n\
             Inv == <<>> \\in {set}\n====\n"
        );
        let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
        let (core, status, row) = symbolic_golden::inline(name, &module, config)?;
        assert_ne!(core["verdict"], "success", "{set}: {core}");
        symbolic_golden::evaluation(status, &row, 75, false);
    }
    Ok(())
}

#[test]
fn membership_in_powersets_of_sequence_records_checks_each_member() -> Checked {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\nCHECK_DEADLOCK FALSE\n";
    let template = r"---- MODULE Model ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..2
Init == x = 0
Next == x < 2 /\ x' = x+1
Entry == [ext : Seq(0..1)]
Entries == SUBSET Entry
Inv == PROP
====
";
    for predicate in [
        r"{[ext |-> <<0,x%2>>]} \in Entries",
        r"{[ext |-> <<x>>]} \in SUBSET [ext : Seq(Nat)]",
        r"{<<j>> : j \in 0..x} \in SUBSET Seq(Nat)",
        r"x<3 \/ {} \in SUBSET Seq({1 \div 0})",
    ] {
        let module = template.replace("PROP", predicate);
        let (_, status, row) = symbolic_golden::inline("seq-power-safe", &module, cfg)?;
        assert_eq!(status, Status::Success, "{predicate} {row:?}");
        for key in ["generated", "distinct", "depth"] {
            assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
        }
    }
    for predicate in [
        r"{[ext |-> <<0,x>>]} \in Entries",
        r"{<<j>> : j \in 0..x} \in SUBSET Seq(0..1)",
    ] {
        let module = template.replace("PROP", predicate);
        let (_, status, row) = symbolic_golden::inline("seq-power-bad", &module, cfg)?;
        assert_eq!(status, Status::Violation, "{predicate} {row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        assert_eq!(row.get("depth"), Some(&Json::from(3_u64)));
        assert_eq!(
            row.get("ending").and_then(|end| end.get("name")),
            Some(&Json::from("Inv"))
        );
    }
    let invalid = template.replace("PROP", r"0 \in SUBSET Nat");
    let (_, status, row) = symbolic_golden::inline("seq-power-invalid", &invalid, cfg)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(row.get("reason"), Some(&Json::from("subset of non-set")));
    Ok(())
}

/// TLC evaluates a part that `LET` names where it is used, and stops there.
#[test]
fn a_failing_part_named_with_let_is_not_success() -> Checked {
    let module = |set: &str| {
        format!(
            "---- MODULE Model ----\nEXTENDS Integers, Sequences\nVARIABLE x\n\
             TypeOK == x \\in 0..1\nInit == x = 0\nNext == x' = 1 - x\n\
             Set == {set}\nInv == <<>> \\in Set\n====\n"
        )
    };
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    let used = module(r"LET Bad == {1 \div 0} IN Seq(Seq(Bad))");
    let (core, status, row) = symbolic_golden::inline("let-used", &used, config)?;
    assert_ne!(core["verdict"], "success", "{core}");
    assert_ne!(status, Status::Success, "{row:?}");
    let unused = module(r"LET Bad == Seq({1 \div 0}) Good == Seq(Nat) IN Good");
    let (core, status, row) = symbolic_golden::inline("let-unused", &unused, config)?;
    assert_eq!(core["verdict"], "success", "{core}");
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}
