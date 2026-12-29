//! The specification of an instance as the behavior.

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-instance-behavior";
const MODELS: &[&str] = &[
    "Cells/Cells",
    "Cells/CellsFull",
    "Cells/CellsLowered",
    "Cells/CellsOther",
    "Cells/CellsRefined",
];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}
