//! Invariants whose conjuncts are small decision diagrams and whose whole
//! passes the node limit. The verdicts, counts and depths are TLC's goldens.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Status, Strategy};
use symbolic_golden::{Checked, check, golden, number};

const CORPUS: &str = "symbolic-invariant-conjuncts";

#[test]
fn every_pair_of_a_large_invariant_is_checked() -> Checked {
    let name = "Rotation/Rotation";
    let counts = golden(CORPUS, name)?["counts"].clone();
    let (status, row) = check(CORPUS, name, Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for (ours, theirs) in [
        ("distinct", "distinct_states"),
        ("generated", "states_generated"),
        ("depth", "depth"),
    ] {
        assert_eq!(number(&row, ours), counts[theirs].as_u64(), "{ours}");
    }
    Ok(())
}

/// The first pair, the last, and in one layer each of them in another state.
/// The entries of one invariant are one finding, so the word is the packed
/// search's own.
#[test]
fn a_violation_of_any_conjunct_is_found() -> Checked {
    for (name, invariant) in [
        ("Rotation/RotationCopyFirst", "Distinct"),
        ("Rotation/RotationCopyLast", "Distinct"),
        ("Rotation/RotationCopyEither", "Distinct"),
        ("Rotation/RotationReturned", "Returned"),
        ("Rotation/RotationStarted", "Started"),
    ] {
        let length = golden(CORPUS, name)?["trace"]["length"].as_u64();
        assert!(length.is_some(), "{name}: no trace in the golden");
        for workers in [1, 4] {
            let (status, row) = check(CORPUS, name, Strategy::compiled(workers), false)?;
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            assert_eq!(number(&row, "depth"), length, "{name}: {row:?}");
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            assert_eq!(
                row.get("witness_strategy"),
                Some(&Json::from("compiled")),
                "{name}: {row:?}"
            );
            let Some(Json::Object(ending)) = row.get("ending") else {
                return Err(format!("{name}: {row:?}").into());
            };
            assert!(
                ending
                    .iter()
                    .any(|(key, value)| key == "name" && value.as_str() == Some(invariant)),
                "{name}: {row:?}"
            );
        }
    }
    Ok(())
}
