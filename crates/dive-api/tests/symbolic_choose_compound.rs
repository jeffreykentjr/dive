//! `CHOOSE` over records, tuples and sets (#2150), against TLC goldens.

use std::path::Path;

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

use crate::symbolic_golden::Checked;

fn check(
    name: &str,
    strategy: Strategy,
    compat_tlc: bool,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-choose-compound/specifications")
        .join(name);
    let mut request = CheckRequest::new(
        folder.join(format!("{name}.tla")),
        folder.join(format!("{name}.cfg")),
        strategy,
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
fn a_choice_among_compound_values_matches_tlc() -> Checked {
    for name in [
        "ChooseCompound",
        "ChooseFields",
        "ChooseSpare",
        "ChooseTuples",
    ] {
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![5], None, PathReceipt::default()),
        ] {
            let (status, row) = check(name, strategy, false)?;
            assert_eq!(status, Status::Success, "{name}: {row:?}");
        }
    }
    let (status, row) = check("ChooseCompound", Strategy::Symbolic, true)?;
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}

/// TLC orders field names as it first meets them, which is not ported.
#[test]
fn the_tlc_profile_refuses_an_order_by_field_names() -> Checked {
    let (status, row) = check("ChooseFields", Strategy::Symbolic, true)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}
