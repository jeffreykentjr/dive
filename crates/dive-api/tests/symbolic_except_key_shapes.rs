//! `EXCEPT` at keys of another shape than the domain's (#2168, #2169).

use std::path::Path;

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};

use crate::symbolic_golden::Checked;

fn check(name: &str, compat_tlc: bool) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/except-key-shapes/specifications")
        .join(name);
    let mut request = CheckRequest::new(
        folder.join(format!("{name}.tla")),
        folder.join(format!("{name}.cfg")),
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
fn keys_that_tlc_accepts_leave_the_function() -> Checked {
    for (name, compat_tlc) in [
        ("SetKeys", false),
        ("SetKeys", true),
        ("OtherShapeKeys", false),
    ] {
        let (status, row) = check(name, compat_tlc)?;
        assert_eq!(status, Status::Success, "{name} {compat_tlc}: {row:?}");
    }
    Ok(())
}

/// TLC stops with an error on each, so its profile never reports success.
#[test]
fn the_tlc_profile_refuses_what_tlc_cannot_compare() -> Checked {
    for name in ["TupleAcrossLengths", "TupleInProduct", "RecordOverTuples"] {
        let (status, row) = check(name, true)?;
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
    }
    Ok(())
}
