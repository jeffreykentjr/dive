//! Assignments, reads and `UNCHANGED` of an operator parameter or `LET` value.

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-parameter-primes";
const MODELS: &[&str] = &["Channels", "ChannelsFull", "Primes", "PrimesStale"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}
