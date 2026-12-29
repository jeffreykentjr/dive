//! Binders over `[1..n -> S]`, where `n` and `S` depend on the state.

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-function-choices";
const MODELS: &[&str] = &["Choices", "Injective", "Repeated"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}
