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
    check_module(BODY, name, config, workers)
}

fn check_module(body: &str, name: &str, config: &str, workers: u8) -> (Status, Row) {
    let folder = std::env::temp_dir().join(format!("dive-reached-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let (module, configuration) = (folder.join("M.tla"), folder.join("M.cfg"));
    std::fs::write(&module, format!("---- MODULE M ----\n{body}====\n")).unwrap();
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

/// The counts do not depend on the word that holds a row, also at the widths
/// where the word changes. Three slots, at both ends of the layout, take
/// every value.
#[test]
fn every_width_up_to_the_limit_has_the_same_counts() {
    for (bits, workers) in [
        (63, 1),
        (64, 1),
        (65, 4),
        (127, 1),
        (128, 4),
        (129, 1),
        (511, 4),
        (512, 1),
    ] {
        let body = format!(
            "EXTENDS Integers\nVARIABLE f\nInit == f = [i \\in 1..{bits} |-> FALSE]\n\
             Next == \\E n \\in {{1, {bits} - 1, {bits}}} : f' = [f EXCEPT ![n] = ~@]\n\
             Last == ~(f[1] /\\ f[{bits}])\n"
        );
        let config = "INIT Init\nNEXT Next\n";
        let (status, row) = check_module(&body, &format!("width-{bits}"), config, workers);
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(number(&row, "state_bits"), Some(bits), "{row:?}");
        assert_eq!(
            ["distinct", "generated", "depth"].map(|key| number(&row, key)),
            [Some(8), Some(25), Some(4)],
            "{row:?}"
        );
        let config = format!("{config}INVARIANT Last\n");
        let (status, row) = check_module(&body, &format!("last-{bits}"), &config, workers);
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(number(&row, "depth"), Some(3), "{row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    }
}

/// Reached states need more than 63 bits, and the layout grows to them.
#[test]
fn a_layout_grows_past_one_word() {
    let body = r"EXTENDS Integers
VARIABLES x, f
Init == x = 0 /\ f = [i \in 1..40 |-> 0]
Next == x' = (x + 1) % 4 /\ f' = [i \in 1..40 |-> (x + 1) % 4]
Same == f[40] = x
Early == f[1] < 3
";
    let (status, row) = check_module(body, "past", "INIT Init\nNEXT Next\nINVARIANT Same\n", 1);
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "layout"), Some("inferred"), "{row:?}");
    assert_eq!(number(&row, "state_bits"), Some(82), "{row:?}");
    assert_eq!(
        ["distinct", "generated", "depth"].map(|key| number(&row, key)),
        [Some(4), Some(5), Some(4)],
        "{row:?}"
    );
    let (status, row) = check_module(body, "early", "INIT Init\nNEXT Next\nINVARIANT Early\n", 1);
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(number(&row, "depth"), Some(4), "{row:?}");
}

/// The program of the inferred layout needs more nodes than the first growth
/// allows. It was refused before it was searched, so the second growth, which
/// allows more, still runs. Four states are reachable.
#[test]
fn a_program_too_large_for_the_first_growth_is_searched_by_the_second() {
    let body = r"EXTENDS Integers
VARIABLES a, b
Same == \A i \in 1..16 : a[i] = b[17 - i]
Init == a = [i \in 1..16 |-> FALSE] /\ b = [i \in 1..16 |-> FALSE]
Next == \/ Same /\ b' = [b EXCEPT ![1] = ~b[1]] /\ a' = a
        \/ ~Same /\ a' = [a EXCEPT ![16] = ~a[16]] /\ b' = b
";
    let (status, row) = check_module(body, "mirrored", "INIT Init\nNEXT Next\n", 1);
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "layout"), Some("inferred"), "{row:?}");
    assert_eq!(
        ["distinct", "generated", "depth"].map(|key| number(&row, key)),
        [Some(4), Some(5), Some(4)],
        "{row:?}"
    );
}
