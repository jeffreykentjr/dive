//! Membership in `Seq(S)` (#1978).

use crate::symbolic_golden;

use dive_api::symbolic::Status;
use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-seq-membership";
const MODELS: &[&str] = &["SeqMember", "SeqMemberViolation"];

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
        assert_eq!(status, Status::Unsupported, "{set}: {row:?}");
    }
    Ok(())
}
