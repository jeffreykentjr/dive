//! `SetToSeq` (#1978).

use dive_api::symbolic::{Json, Status, Strategy};

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-set-to-seq";
const MODELS: &[&str] = &["SetToSeqOrder", "SetToSeqViolation"];
const RECORDS: &str = "symbolic-sorted-records";

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

/// Records are ordered by their fields' names and values. TLC orders names
/// by when it first met them, so its profile refuses the set.
#[test]
fn a_set_of_records_is_sorted() -> Checked {
    let golden = symbolic_golden::golden(RECORDS, "Sorted")?;
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = symbolic_golden::check(RECORDS, "Sorted", strategy.clone(), false)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(
            symbolic_golden::number(&row, "distinct"),
            golden["counts"]["distinct_states"].as_u64()
        );
        let (status, row) =
            symbolic_golden::check(RECORDS, "SortedViolated", strategy.clone(), false)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        let (status, row) = symbolic_golden::check(RECORDS, "Sorted", strategy, true)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
    }
    Ok(())
}
