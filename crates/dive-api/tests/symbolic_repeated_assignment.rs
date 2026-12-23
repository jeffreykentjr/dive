//! A second primed assignment, or `UNCHANGED` of an assigned variable (#1959).

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-repeated-assignment";
const BOUNDED: &[&str] = &["RepeatedAssignment", "WholeRepeated"];
/// The models whose layout only the path strategy infers.
const PATHS: &[&str] = &["RepeatedAssignment", "WholeRepeated", "NestedUnchanged"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, BOUNDED)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, PATHS)
}
