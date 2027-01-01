//! `SYMMETRY` where many steps with one effect are enabled in a state. The
//! permutations must keep their number, which no single decision diagram can
//! hold here within the time and memory of a check.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Status, Strategy};
use symbolic_golden::{Checked, check, golden, number};

const CORPUS: &str = "symbolic-symmetry";

/// `QuorumsTwice` has every `Decide` step two times.
#[test]
fn compiled_search_counts_every_step() -> Checked {
    let mut generated = Vec::new();
    for name in ["Quorums/Quorums", "Quorums/QuorumsTwice"] {
        let counts = golden(CORPUS, name)?["counts"].clone();
        let (status, row) = check(CORPUS, name, Strategy::compiled(1), false)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        for (ours, theirs) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
            ("depth", "depth"),
        ] {
            assert_eq!(number(&row, ours), counts[theirs].as_u64(), "{name} {ours}");
        }
        generated.push(number(&row, "generated"));
    }
    assert!(generated[0] < generated[1], "{generated:?}");
    Ok(())
}

#[test]
fn compiled_search_finds_the_first_decision() -> Checked {
    let name = "Quorums/QuorumsUndecided";
    let (status, row) = check(CORPUS, name, Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    let length = golden(CORPUS, name)?["trace"]["length"].as_u64();
    assert_eq!(number(&row, "depth"), length, "{row:?}");
    Ok(())
}
