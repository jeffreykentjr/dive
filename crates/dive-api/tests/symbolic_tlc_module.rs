//! The `TLC` module's operators (#1977).

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-tlc-module";
const MODELS: &[&str] = &["TlcOps", "TlcOpsViolation"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

#[test]
fn a_failing_assert_is_refused_where_tlc_stops() -> Checked {
    symbolic_golden::errors_are_refused(CORPUS, &["TlcAssertFails"])
}
