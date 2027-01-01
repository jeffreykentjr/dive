//! `IsPrefix` between values that list their sequences.
//!
//! `Init` keeps the pairs that satisfy the formula, so the number of states
//! is the number of such pairs. It is TLC's.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Status, Strategy};
use symbolic_golden::{Checked, number, strategy};

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

fn module(left: &str, right: &str, test: &str) -> String {
    format!(
        "---- MODULE Model ----
EXTENDS Naturals, Sequences, SequencesExt
VARIABLES p, q
A == {left}
B == {right}
TypeOK == p \\in A /\\ q \\in B
Init == p \\in A /\\ q \\in B /\\ {test}
Next == UNCHANGED <<p, q>>
====
"
    )
}

fn pairs(left: &str, right: &str, test: &str) -> Result<Option<u64>, Box<dyn std::error::Error>> {
    let mut found = Vec::new();
    for search in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = strategy("prefix-pairs", &module(left, right, test), CONFIG, search)?;
        assert_eq!(status, Status::Success, "{left} {right} {test}: {row:?}");
        found.push(number(&row, "distinct"));
    }
    assert_eq!(found[0], found[1], "{left} {right} {test}");
    Ok(found[0])
}

#[test]
fn pairs_match_tlc() -> Checked {
    for (left, right, all, holds) in [
        // Every sequence of up to three numbers starts with each of its
        // prefixes, itself and the empty one among them.
        ("BoundedSeq({1, 2}, 3)", "BoundedSeq({1, 2}, 3)", 225, 49),
        ("{<<>>}", "BoundedSeq({1, 2}, 3)", 15, 15),
        ("BoundedSeq({1, 2}, 3)", "{<<>>}", 15, 1),
        // Equal lengths, a longer and a shorter one.
        (
            "{<<1, 2>>, <<2, 1>>, <<1, 2, 1>>}",
            "{<<1, 2>>, <<1, 2, 2>>, <<2>>}",
            9,
            2,
        ),
        (
            "{<<<<1>>>>, <<<<1, 2>>>>}",
            "{<<<<1>>, <<5>>>>, <<<<1, 2>>>>}",
            4,
            2,
        ),
        ("[1..2 -> {1, 2}]", "{<<1, 2, 1>>, <<2, 2>>}", 8, 2),
    ] {
        let prefix = "IsPrefix(p, q)";
        assert_eq!(pairs(left, right, prefix)?, Some(holds), "{left} {right}");
        let other = pairs(left, right, "~IsPrefix(p, q)")?;
        assert_eq!(other, Some(all - holds), "{left} {right}");
        let meaning = "Len(p) <= Len(q) /\\ p = SubSeq(q, 1, Len(p))";
        assert_eq!(pairs(left, right, meaning)?, Some(holds), "{left} {right}");
    }
    Ok(())
}

/// Elements of two kinds at one position, a string and a value that is no
/// sequence keep their refusals.
#[test]
fn values_that_do_not_compare_are_refused() -> Checked {
    for (left, right, expected) in [
        (
            "{<<1>>, <<2>>}",
            "{<<\"a\", 1>>, <<1, 2>>}",
            "incomparable finite values",
        ),
        ("{\"ab\"}", "{<<1, 2>>, <<1>>}", "sequence operand"),
        ("{<<1>>}", "{{1}, {2}}", "sequence operand"),
    ] {
        let module = module(left, right, "IsPrefix(p, q)");
        let (status, row) = strategy("prefix-refused", &module, CONFIG, Strategy::Symbolic)?;
        assert_eq!(status, Status::Unsupported, "{left} {right}: {row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
        assert!(reason.contains(expected), "{left} {right}: {row:?}");
    }
    Ok(())
}
