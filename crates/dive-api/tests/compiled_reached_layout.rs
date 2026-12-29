//! `--strategy compiled` over an inferred layout that only the values of
//! reached states keep within its limits.

#![allow(clippy::unwrap_used, reason = "test setup and assertions")]

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

/// Every reached state has `x = y` and leaves `wide` alone. A state with
/// another `y` can be encoded once `x` has two values, and doubles each slot
/// of `wide`, which then needs more than 63 bits. `x` gets one more value from
/// each layout.
const BODY: &str = r"EXTENDS Integers
VARIABLES x, y, wide
vars == <<x, y, wide>>
Init == x = 0 /\ y = 0 /\ wide = [i \in 1..20 |-> 0]
Step == /\ x' = IF x < 5 THEN x + 1 ELSE 0
        /\ y' = IF y < 5 THEN y + 1 ELSE 0
        /\ wide' = [i \in 1..20 |-> IF x = y THEN wide[i] ELSE 2 * wide[i] + i]
Next == Step
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Same == x = y
Early == x # 4
Low == x < 4
Rises == [][x' > x]_vars
Last == []<>(x = 5)
Settles == <>[](x < 5)
";

fn check(name: &str, config: &str, workers: u8) -> (Status, Row) {
    let folder = std::env::temp_dir().join(format!("dive-reached-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let (module, configuration) = (folder.join("M.tla"), folder.join("M.cfg"));
    std::fs::write(&module, format!("---- MODULE M ----\n{BODY}====\n")).unwrap();
    std::fs::write(&configuration, config).unwrap();
    let mut request = CheckRequest::new(module, configuration, Strategy::compiled(workers));
    request.proof_key = ProofKey::None;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
    let row = rows.pop().unwrap();
    assert!(matches!(outcome, Outcome::Done(_)), "{outcome:?} {row:?}");
    let Outcome::Done(status) = outcome else {
        return (Status::Error, row);
    };
    (status, row)
}

fn text<'a>(row: &'a Row, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

fn number(row: &Row, key: &str) -> Option<i64> {
    row.get(key)
        .and_then(Json::as_int)
        .and_then(|n| i64::try_from(n).ok())
}

/// The layout grows from one value of `x` to six, and the counts are TLC's.
#[test]
fn a_layout_grows_more_than_once_by_what_reached_states_need() {
    for workers in [1, 4] {
        let (status, row) = check("grows", "INIT Init\nNEXT Next\nINVARIANT Same\n", workers);
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "layout"), Some("inferred"), "{row:?}");
        // Three bits each for `x` and `y`, one for each slot of `wide`.
        assert_eq!(number(&row, "state_bits"), Some(26), "{row:?}");
        assert_eq!(
            ["distinct", "generated", "depth"].map(|key| number(&row, key)),
            [Some(6), Some(7), Some(6)],
            "{row:?}"
        );
    }
}

/// The violating state is outside the first four layouts.
#[test]
fn a_violation_outside_the_first_layout_is_found() {
    let (status, row) = check("violation", "INIT Init\nNEXT Next\nINVARIANT Early\n", 1);
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(
        text(&row, "verdict"),
        Some("invariant-violation"),
        "{row:?}"
    );
    assert_eq!(number(&row, "depth"), Some(5), "{row:?}");
    assert_eq!(
        row.get("trace_validated"),
        Some(&Json::Bool(true)),
        "{row:?}"
    );
}

/// A state that the constraint excludes still has its invariants checked, so
/// its values enter the layout too.
#[test]
fn a_value_of_an_excluded_state_enters_the_layout() {
    let config = "INIT Init\nNEXT Next\nCONSTRAINT Low\nCHECK_DEADLOCK FALSE\nINVARIANT ";
    let (status, row) = check("excluded", &format!("{config}Same\n"), 1);
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(number(&row, "distinct"), Some(4), "{row:?}");
    let (status, row) = check("excluded-violation", &format!("{config}Early\n"), 1);
    assert_eq!(status, Status::Violation, "{row:?}");
}

#[test]
fn temporal_properties_are_checked_on_the_grown_layout() {
    let config = |property| format!("SPECIFICATION Spec\nPROPERTY {property}\n");
    let (status, row) = check("holds", &config("Last"), 1);
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(number(&row, "distinct"), Some(6), "{row:?}");
    let (status, row) = check("lasso", &config("Settles"), 1);
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(text(&row, "verdict"), Some("liveness-violation"), "{row:?}");
    assert_eq!(
        row.get("trace_validated"),
        Some(&Json::Bool(true)),
        "{row:?}"
    );
    // Only the step from the last value of `x` breaks it.
    let (status, row) = check("step", &config("Rises"), 1);
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(
        text(&row, "verdict"),
        Some("action-property-violation"),
        "{row:?}"
    );
}
