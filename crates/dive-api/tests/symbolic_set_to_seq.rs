//! `SetToSeq` (#1978).

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-set-to-seq";
const MODELS: &[&str] = &["SetToSeqOrder", "SetToSeqViolation"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}
