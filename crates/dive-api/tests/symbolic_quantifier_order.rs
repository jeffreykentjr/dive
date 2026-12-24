//! Quantifiers stop at the deciding binding, in TLC's order (#1959).

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-quantifiers";
const BOUNDED: &[&str] = &["QuantifierStops"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, BOUNDED)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, BOUNDED)
}

/// Evaluation errors of TLC's that the harness cannot classify, so they have
/// no golden: Core is the comparison.
const UNCLASSIFIED: &[(&str, &str)] = &[
    (
        "descending-literal",
        r"G == [k \in {10} |-> 1]
Inv == \E i \in {10, 9} : G[i] + 0 * x = 1
",
    ),
    (
        "two-variables",
        r"G == [k \in {1} |-> 1]
Inv == \E i \in 1..2, j \in 1..2 :
    (i = 1 /\ j = 2 /\ x >= 0) \/ (i = 2 /\ j = 1 /\ G[5] = 1)
",
    ),
];

#[test]
fn unclassified_evaluation_errors_are_never_success() -> Checked {
    for (name, definitions) in UNCLASSIFIED {
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Naturals, Sequences\nVARIABLE x\n\
             TypeOK == x \\in 0..1\nInit == x = 0\nNext == x' = 1 - x\n{definitions}====\n"
        );
        let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
        let (core, status, row) = symbolic_golden::inline(name, &module, config)?;
        assert_ne!(core["verdict"], "success", "{name}: {core}");
        assert_eq!(
            status,
            dive_api::symbolic::Status::Unsupported,
            "{name}: {row:?}"
        );
    }
    Ok(())
}
