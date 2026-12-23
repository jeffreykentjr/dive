//! `EXCEPT` outside a domain and on tuples held whole (#1959).

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-except";
const BOUNDED: &[&str] = &["ExceptPastEndWhole", "ExceptTuple", "ExceptViolation"];
/// The models whose layout only the path strategy infers.
const PATHS: &[&str] = &[
    "ExceptPastEndWhole",
    "ExceptTuple",
    "ExceptViolation",
    "ExceptPastEnd",
];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, BOUNDED)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, PATHS)
}

#[test]
fn evaluation_errors_are_never_success() -> Checked {
    symbolic_golden::errors_are_refused(CORPUS, &["ExceptRecordIntKey", "ExceptTupleStringKey"])
}

/// Evaluation errors of TLC's that the harness cannot classify, so they have
/// no golden: Core is the comparison.
const UNCLASSIFIED: &[(&str, &str)] = &[(
    "sequence-string-key",
    r#"Inv == [Append(<<>>, x) EXCEPT !["a"] = 2] = <<x>>
"#,
)];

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
