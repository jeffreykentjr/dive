//! A record and a tuple of different sizes are unequal.

use dive_api::symbolic::{Json, Status, Strategy};

use crate::symbolic_golden::{self, Checked};

const CORPUS: &str = "symbolic-record-tuple";
const REASON: &str = "incomparable finite values";

fn reason(row: &dive_api::symbolic::Row) -> &str {
    row.get("reason").and_then(Json::as_str).unwrap_or_default()
}

#[test]
fn a_record_and_a_tuple_of_different_sizes_are_unequal() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, &["TupleRecordUnreached"])?;
    symbolic_golden::paths_match_tlc(
        CORPUS,
        &["TupleRecord", "TupleRecordViolated", "TupleRecordUnreached"],
    )?;
    let search = |name, compat| symbolic_golden::check(CORPUS, name, Strategy::Symbolic, compat);
    let expected = symbolic_golden::golden(CORPUS, "TupleRecord")?;
    let (status, row) = search("TupleRecord", false)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(
        symbolic_golden::number(&row, "distinct"),
        expected["counts"]["distinct_states"].as_u64()
    );
    let (status, row) = search("TupleRecordViolated", false)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    // TLC's answer there depends on which side the tuple is.
    for name in ["TupleRecord", "TupleRecordViolated"] {
        let (status, row) = search(name, true)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert!(reason(&row).contains(REASON), "{row:?}");
    }
    Ok(())
}

/// TLA+ does not say whether 1 is the name of a field.
#[test]
fn a_record_and_a_tuple_of_one_size_are_refused_where_reached() -> Checked {
    let module = "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLES r, t\n\
                  TypeInvariant == r \\in [a : {1}, b : {1, 2}] /\\ t \\in {1} \\X {1, 2}\n\
                  Init == r = [a |-> 1, b |-> 1] /\\ t = <<1, 1>>\n\
                  Next == UNCHANGED <<r, t>>\nDiffer == r # t\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANTS TypeInvariant Differ\n";
    let (core, status, row) = symbolic_golden::inline("one-size", module, config)?;
    assert_ne!(core["verdict"], "success", "{core}");
    assert_ne!(core["verdict"], "invariant-violation", "{core}");
    assert_ne!(status, Status::Success, "{row:?}");
    assert!(reason(&row).contains(REASON), "{row:?}");
    Ok(())
}
