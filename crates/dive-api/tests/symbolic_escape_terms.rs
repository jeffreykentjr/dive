//! Models whose steps leave the inferred layout from many small sets of
//! states. Joined into one decision diagram they pass the node limit.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Status, Strategy};
use symbolic_golden::{Checked, check, golden, number};

const CORPUS: &str = "symbolic-escape-terms";

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(
        CORPUS,
        &["Pairs/Pairs", "Pairs/PairsMeet", "Pairs/PairsMeetNever"],
    )
}

#[test]
fn compiled_search_matches_tlc() -> Checked {
    for name in ["Pairs/Pairs", "Pairs/PairsMeet"] {
        let counts = golden(CORPUS, name)?["counts"].clone();
        let (status, row) = check(CORPUS, name, Strategy::compiled(1), false)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        for (ours, theirs) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
        ] {
            assert_eq!(number(&row, ours), counts[theirs].as_u64(), "{name} {ours}");
        }
    }
    let (status, row) = check(CORPUS, "Pairs/PairsMeetNever", Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    Ok(())
}
