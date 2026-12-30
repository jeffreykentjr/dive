//! Slices of a sequence with many values, read again in each step. The
//! verdicts, counts and depths are TLC's goldens.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Status, Strategy};
use symbolic_golden::{Checked, check, golden, number};

const CORPUS: &str = "symbolic-sequence-slices";

#[test]
fn each_reading_gives_the_slice_of_its_own_bounds() -> Checked {
    let names = ["Slices/Slices", "Slices/SlicesLast"];
    symbolic_golden::search_matches_tlc(CORPUS, &names)?;
    let counts = golden(CORPUS, names[0])?["counts"].clone();
    let (status, row) = check(CORPUS, names[0], Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for (ours, theirs) in [
        ("distinct", "distinct_states"),
        ("generated", "states_generated"),
    ] {
        assert_eq!(number(&row, ours), counts[theirs].as_u64(), "{ours}");
    }
    let (status, row) = check(CORPUS, names[1], Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    Ok(())
}

/// One step reads the slice where the queue is long enough and another reads
/// it everywhere. TLC stops with an error in that one.
#[test]
fn a_slice_read_before_still_fails_outside_the_sequence() -> Checked {
    let name = "Slices/SlicesOutside";
    assert_eq!(golden(CORPUS, name)?["verdict"], "evaluation-error");
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = check(CORPUS, name, strategy, false)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
        assert!(
            reason.contains("SubSeq index outside the sequence"),
            "{row:?}"
        );
    }
    Ok(())
}
