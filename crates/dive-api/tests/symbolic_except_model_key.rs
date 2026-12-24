//! `EXCEPT` at an untyped model value (D-070, #2167): it is outside the
//! domain, so the default profile leaves the value unchanged. TLC stops with
//! an error where the function is a tuple, a record or a function on an interval.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};

use crate::symbolic_golden::Checked;

type Run = Result<(Status, Row), Box<dyn std::error::Error>>;

fn run(module: PathBuf, config: PathBuf, compat_tlc: bool) -> Run {
    let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    request.compat_tlc = compat_tlc;
    let mut rows = Vec::new();
    match symbolic::check(&request, &mut |row| rows.push(row.clone()))? {
        Outcome::Done(status) => Ok((status, rows.pop().ok_or("no row")?)),
        other => Err(format!("no verdict: {other:?}").into()),
    }
}

fn expect(module: &Path, config: &Path, compat_tlc: bool, expected: Status) -> Checked {
    let (status, row) = run(module.into(), config.into(), compat_tlc)?;
    assert_eq!(
        status,
        expected,
        "{} {compat_tlc}: {row:?}",
        module.display()
    );
    Ok(())
}

#[test]
fn a_record_or_a_tuple_is_unchanged_except_in_the_tlc_profile() -> Checked {
    for name in ["ModelKeyOnRecord", "ModelKeyOnSequence"] {
        let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/corpus/except-model-key/specifications")
            .join(name);
        let module = folder.join(format!("{name}.tla"));
        let config = folder.join(format!("{name}.cfg"));
        expect(&module, &config, false, Status::Success)?;
        expect(&module, &config, true, Status::Unsupported)?;
    }
    Ok(())
}

/// The harness cannot classify TLC's error on a function over an interval, so
/// there is no golden. A function over `{1, 3}` is one TLC accepts.
#[test]
fn a_function_on_an_interval_is_refused_in_the_tlc_profile_only() -> Checked {
    let folder = std::env::temp_dir().join(format!("dive-model-key-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let module = folder.join("Model.tla");
    let config = folder.join("Model.cfg");
    std::fs::write(
        &config,
        "CONSTANT m1 = m1\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
    )?;
    for (domain, compat) in [
        ("1..2", Status::Unsupported),
        ("0..1", Status::Unsupported),
        ("2..3", Status::Unsupported),
        ("{1, 3}", Status::Success),
    ] {
        std::fs::write(
            &module,
            format!(
                "---- MODULE Model ----\nEXTENDS Naturals\nCONSTANT m1\nVARIABLE x\n\
                 TypeOK == x \\in 0..1\nInit == x = 0\nNext == x' = 1 - x\n\
                 F == [i \\in {domain} |-> x]\nInv == [F EXCEPT ![m1] = 2] = F\n====\n"
            ),
        )?;
        expect(&module, &config, false, Status::Success)?;
        expect(&module, &config, true, compat)?;
    }
    std::fs::remove_dir_all(&folder)?;
    Ok(())
}
