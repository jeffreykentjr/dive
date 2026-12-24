//! Several bound variables in a set map or a function (#1960).

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-multiple-binders";
const MODELS: &[&str] = &["MultipleBinders", "MultipleBindersViolation"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}
