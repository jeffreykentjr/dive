//! A function on integers other than `1..n` equals no sequence.

use crate::symbolic_golden::{self, Checked};

const CORPUS: &str = "symbolic-zero-based";
const MODELS: [&str; 3] = ["ZeroBased", "ZeroBasedViolated", "Growing"];

#[test]
fn a_function_from_zero_equals_no_tuple() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, &MODELS)?;
    symbolic_golden::paths_match_tlc(CORPUS, &MODELS)
}
