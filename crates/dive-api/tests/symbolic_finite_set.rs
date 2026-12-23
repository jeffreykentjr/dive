//! `IsFiniteSet` (#1978).

use crate::symbolic_golden;

use dive_api::symbolic;
use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-finite-set";
const MODELS: &[&str] = &["IsFinite", "IsFiniteViolation"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

/// TLC stops on a number, with an exit code the harness records no golden
/// for, so the refusal is checked against Core.
#[test]
fn a_number_is_refused_where_tlc_stops() -> Checked {
    let module = "---- MODULE Model ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
                  TypeOK == x \\in 0..1\nInit == x = 0\nNext == x' = 1 - x\n\
                  Inv == IsFiniteSet(x)\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    let (core, status, row) = symbolic_golden::inline("finite-number", module, config)?;
    assert_ne!(core["verdict"], "success", "{core}");
    assert_eq!(status, symbolic::Status::Unsupported, "{row:?}");
    Ok(())
}
