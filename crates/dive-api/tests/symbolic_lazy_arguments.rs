//! Operator arguments read where the body uses them (#1959).

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-lazy-arguments";
const BOUNDED: &[&str] = &["LazyArgument"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, BOUNDED)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, BOUNDED)
}
