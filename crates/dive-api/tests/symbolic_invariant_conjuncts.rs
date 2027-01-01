//! Invariants whose conjuncts are small decision diagrams and whose whole
//! passes the node limit. The verdicts, counts and depths are TLC's goldens.

use crate::symbolic_golden;

use dive_api::symbolic::{CheckRequest, Json, ProofKey, Row, Status, Strategy};
use symbolic_golden::{Checked, answer, check, files, golden, number};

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

/// A conjunct without a value counts only where TLC reads it: not after one
/// that is false, and before one that would be. `violates` is the invariant
/// TLC names, or `None` where it stops with the error.
#[test]
fn a_conjunct_without_a_value_is_read_in_order() -> Checked {
    for (name, violates) in [
        ("Order/OrderExcluded", Some("Guarded")),
        ("Order/OrderReached", None),
        ("Order/OrderLater", Some("Guarded")),
        ("Order/OrderEarlier", None),
        ("Order/OrderReversed", None),
        ("Order/OrderReversedLater", Some("Reversed")),
        ("Order/OrderEach", Some("Each")),
        ("Order/OrderEachReversed", None),
        ("Order/OrderPairs", Some("Pairs")),
        ("Order/OrderPairsReversed", None),
        ("Order/OrderNamed", Some("Named")),
        ("Order/OrderApart", Some("Allowed")),
        ("Order/OrderApartReversed", None),
    ] {
        let expected = golden(CORPUS, name)?;
        for workers in [1, 4] {
            let (status, row) = check(CORPUS, name, Strategy::compiled(workers), false)?;
            let Some(invariant) = violates else {
                // The search stops at the state, and Core confirms the error.
                assert_eq!(expected["verdict"], "evaluation-error", "{name}");
                let verdict = row.get("verdict").and_then(Json::as_str);
                assert_eq!(verdict, Some("evaluation-error"), "{name}: {row:?}");
                assert_eq!(
                    number(&row, "depth"),
                    expected["trace"]["length"].as_u64(),
                    "{name}: {row:?}"
                );
                let reason = row.get("reason").and_then(Json::as_str);
                assert!(
                    reason.is_some_and(|reason| reason.contains("a partial operator")),
                    "{name}: {row:?}"
                );
                continue;
            };
            assert_eq!(expected["verdict"], "safety-violation", "{name}");
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            assert_eq!(
                number(&row, "depth"),
                expected["trace"]["length"].as_u64(),
                "{name}: {row:?}"
            );
            assert_eq!(violated(&row), Some(invariant), "{name}: {row:?}");
            assert_eq!(
                row.get("witness_strategy"),
                Some(&Json::from("compiled")),
                "{name}: {row:?}"
            );
        }
    }
    Ok(())
}

/// The conjunct has no value on turn 20, which the layout holds and no state
/// reaches.
#[test]
fn a_conjunct_without_a_value_in_no_reached_state_is_checked() -> Checked {
    let counts = golden(CORPUS, "Order/Order")?["counts"].clone();
    for workers in [1, 4] {
        let (status, row) = check(CORPUS, "Order/Order", Strategy::compiled(workers), false)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for (ours, theirs) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
            ("depth", "depth"),
        ] {
            assert_eq!(number(&row, ours), counts[theirs].as_u64(), "{ours}");
        }
    }
    Ok(())
}

/// TLC's order of two strings does not follow from their letters, so a
/// binding without a value may come before the one that is false.
#[test]
fn a_binding_without_a_value_in_an_unknown_order_is_refused() -> Checked {
    let (status, row) = check(CORPUS, "Order/OrderNamedBoth", Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}

/// The invariant the row says is violated.
fn violated(row: &Row) -> Option<&str> {
    let Some(Json::Object(ending)) = row.get("ending") else {
        return None;
    };
    let (_, name) = ending.iter().find(|(key, _)| *key == "name")?;
    name.as_str()
}

/// A permutation takes the conjuncts of one room to those of another.
#[test]
fn symmetry_keeps_the_conjuncts_apart() -> Checked {
    let counts = golden(CORPUS, "Rooms/Rooms")?["counts"].clone();
    let length = golden(CORPUS, "Rooms/RoomsCopy")?["trace"]["length"].as_u64();
    assert!(length.is_some(), "no trace in the golden");
    for workers in [1, 4] {
        let (status, row) = check(CORPUS, "Rooms/Rooms", Strategy::compiled(workers), false)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for (ours, theirs) in [("distinct", "distinct_states"), ("depth", "depth")] {
            assert_eq!(number(&row, ours), counts[theirs].as_u64(), "{ours}");
        }
        let copy = Strategy::compiled(workers);
        let (status, row) = check(CORPUS, "Rooms/RoomsCopy", copy, false)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(number(&row, "depth"), length, "{row:?}");
        assert_eq!(violated(&row), Some("Distinct"), "{row:?}");
        // One conjunct names a room, so no permutation keeps the invariant.
        let uneven = Strategy::compiled(workers);
        let (status, row) = check(CORPUS, "Rooms/RoomsUneven", uneven, false)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
    }
    Ok(())
}

/// The renamed conjunct that names a room is no other conjunct, but others
/// fail wherever it does, so a permutation keeps the invariant. Where none
/// does, the permutation is refused. With no nodes to search, the conjunctions
/// decide instead.
#[test]
fn a_conjunct_others_cover_keeps_the_symmetry() -> Checked {
    for nodes in [None, Some(0)] {
        let seats = |name: &str, workers| {
            let (module, config) = files(CORPUS, name);
            let mut request = CheckRequest::new(module, config, Strategy::compiled(workers));
            request.proof_key = ProofKey::None;
            request.budget.meeting_nodes = nodes;
            answer(&request)
        };
        for (name, invariant) in [("Seats", "Covered"), ("SeatsEither", "Either")] {
            let name = format!("Seats/{name}");
            let counts = golden(CORPUS, &name)?["counts"].clone();
            let copy = format!("{name}Copy");
            let length = golden(CORPUS, &copy)?["trace"]["length"].as_u64();
            assert!(length.is_some(), "no trace in the golden");
            for workers in [1, 4] {
                let (status, row) = seats(&name, workers)?;
                assert_eq!(status, Status::Success, "{name} {nodes:?}: {row:?}");
                for (ours, theirs) in [("distinct", "distinct_states"), ("depth", "depth")] {
                    assert_eq!(number(&row, ours), counts[theirs].as_u64(), "{ours}");
                }
                let (status, row) = seats(&copy, workers)?;
                assert_eq!(status, Status::Violation, "{copy} {nodes:?}: {row:?}");
                assert_eq!(number(&row, "depth"), length, "{row:?}");
                assert_eq!(violated(&row), Some(invariant), "{row:?}");
            }
        }
        let (status, row) = seats("Seats/SeatsNamed", 1)?;
        assert_eq!(status, Status::Unsupported, "{nodes:?}: {row:?}");
        let reason = row.get("reason").and_then(Json::as_str);
        assert!(
            reason
                .is_some_and(|reason| reason.contains("asymmetric Init, constraint or invariant")),
            "{row:?}"
        );
    }
    Ok(())
}
