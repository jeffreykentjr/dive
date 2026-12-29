//! Variables that `Init` assigns through operator parameters.

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-parameter-init";
const MODELS: &[&str] = &[
    "Starts/Starts",
    "Starts/StartsBelow",
    "Starts/StartsLate",
    "Starts/StartsTested",
];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}
