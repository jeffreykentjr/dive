//! `EXCEPT` on a record at a tuple that is no field name (D-068, #2058): the
//! default profile leaves the record unchanged; TLC stops with an error.

use std::path::Path;

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};

use crate::symbolic_golden::Checked;

fn check(compat_tlc: bool) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../conformance/corpus/except-record-tuple-key/specifications/ExceptRecordTupleKey",
    );
    let mut request = CheckRequest::new(
        folder.join("ExceptRecordTupleKey.tla"),
        folder.join("ExceptRecordTupleKey.cfg"),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.compat_tlc = compat_tlc;
    let mut rows = Vec::new();
    match symbolic::check(&request, &mut |row| rows.push(row.clone()))? {
        Outcome::Done(status) => Ok((status, rows.pop().ok_or("no row")?)),
        other => Err(format!("no verdict: {other:?}").into()),
    }
}

#[test]
fn the_default_profile_leaves_the_record_unchanged() -> Checked {
    let (status, row) = check(false)?;
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}

/// TLC stops with an error here, so its profile never reports success.
#[test]
fn the_tlc_profile_is_never_success() -> Checked {
    let (status, row) = check(true)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(format!("{row:?}").contains("EXCEPT index"), "{row:?}");
    Ok(())
}
