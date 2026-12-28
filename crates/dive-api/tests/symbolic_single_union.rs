//! `UNION {S}` is `S`, also where `S` lists no members, and an untyped model
//! value is in neither `Nat` nor `Int`.

use dive_api::symbolic::{Json, Status, Strategy};

use crate::symbolic_golden::{self, Checked};

const CORPUS: &str = "symbolic-single-union";

const ANSWERED: [&str; 6] = [
    "SingleUnion",
    "SingleUnionViolated",
    "SingleUnionFinite",
    "SingleUnionBinder",
    "ModelInteger",
    "ModelIntegerViolated",
];

#[test]
fn a_union_of_one_set_is_that_set() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, &ANSWERED)?;
    symbolic_golden::paths_match_tlc(CORPUS, &ANSWERED)
}

/// Members of two function sets are not listed, so the invariant is refused
/// where TLC finds it true.
#[test]
fn a_union_of_two_function_sets_is_refused() -> Checked {
    assert_eq!(
        symbolic_golden::golden(CORPUS, "UnionOfTwo")?["verdict"],
        "success"
    );
    for strategy in [Strategy::Symbolic, symbolic_golden::paths()] {
        let (status, row) = symbolic_golden::check(CORPUS, "UnionOfTwo", strategy, false)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
    }
    Ok(())
}

/// The same with a set whose members no search could list. `x` is in the
/// second set only, so reading the first one alone would report a violation.
#[test]
fn a_union_of_two_unlisted_function_sets_is_refused() -> Checked {
    let module = "---- MODULE Model ----\nEXTENDS Integers\nCONSTANT NULL\nVARIABLE x\n\
                  Init == x = [i \\in 0..1 |-> NULL]\nNext == x' = x\n\
                  Inv == x \\in UNION {[0..1 -> Int], [0..1 -> {NULL}]}\n\
                  Spec == Init /\\ [][Next]_x\n====\n";
    let config = "SPECIFICATION Spec\nCONSTANT NULL = NULL\nINVARIANT Inv\n";
    let (core, status, row) = symbolic_golden::inline("two-unlisted-sets", module, config)?;
    assert_ne!(core["verdict"], "invariant-violation", "{core}");
    assert_eq!(status, Status::Unsupported, "{row:?}");
    // Not the refusal of a violation that the replay could not confirm.
    let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
    assert!(
        reason.starts_with("IR standard operator NaturalsInt"),
        "{row:?}"
    );
    Ok(())
}

/// Whether a typed model value or a string is in `Int` is unspecified. TLC
/// stops there also where the other disjunct is true, and Core does so in the
/// TLC profile (D-062).
#[test]
fn another_value_in_an_integer_set_is_no_success() -> Checked {
    for (name, constant, start) in [
        ("typed-model-integer", "T_NULL", "NULL"),
        ("string-integer", "NULL", "\"a\""),
    ] {
        for (invariant, compat_tlc) in [
            ("x \\in Int", false),
            ("x \\in Int", true),
            ("x \\in Int \\/ TRUE", true),
        ] {
            let module = format!(
                "---- MODULE Model ----\nEXTENDS Integers\nCONSTANT NULL\nVARIABLE x\n\
                 Init == x = {start}\nNext == x' = x\n\
                 Inv == {invariant}\nSpec == Init /\\ [][Next]_x\n====\n"
            );
            let config = format!("SPECIFICATION Spec\nCONSTANT NULL = {constant}\nINVARIANT Inv\n");
            let (core, status, row) =
                symbolic_golden::inline_in(name, &module, &config, compat_tlc)?;
            assert_eq!(
                core["verdict"], "evaluation-error",
                "{name} {invariant}: {core}"
            );
            assert_eq!(status, Status::Unsupported, "{name} {invariant}: {row:?}");
            let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
            assert!(
                reason.starts_with("integer membership requires"),
                "{name} {invariant}: {row:?}"
            );
        }
    }
    Ok(())
}
