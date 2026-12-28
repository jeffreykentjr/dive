//! Primed arguments and `LET` values read inside `ENABLED` (#2503).
//!
//! In `Op(p) == ENABLED (x' = 1 /\ p = 5)`, the `x'` of `Op(x')` is the
//! successor `ENABLED` looks for, whatever the enclosing step assigned.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

const MODELS: &[&str] = &[
    "EnabledArgumentStep",
    "EnabledArgumentNoStep",
    "EnabledArgumentForms",
    "EnabledArgumentProduct",
];

type Failure = Box<dyn std::error::Error>;

fn conformance() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance")
}

/// What pinned TLC reports on `name`.
fn golden(name: &str) -> Result<serde_json::Value, Failure> {
    let path = conformance().join(format!(
        "golden/tlc-2026.10.06.014338/symbolic-enabled-arguments/specifications/{name}/{name}.cfg.json"
    ));
    let document: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    Ok(document["result"].clone())
}

fn check(name: &str, strategy: Strategy, compat_tlc: bool) -> Result<(Status, Row), Failure> {
    let folder = conformance().join(format!(
        "corpus/symbolic-enabled-arguments/specifications/{name}"
    ));
    let mut request = CheckRequest::new(
        folder.join(format!("{name}.tla")),
        folder.join(format!("{name}.cfg")),
        strategy,
    );
    request.proof_key = ProofKey::None;
    request.compat_tlc = compat_tlc;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no row: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn number(row: &Row, key: &str) -> Option<u64> {
    match row.get(key) {
        Some(Json::Int(value)) => u64::try_from(value.clone()).ok(),
        _ => None,
    }
}

/// The verdict of `strategy` on every model is TLC's, with TLC's counts
/// where `counts` says it reports them.
fn matches_tlc(strategy: impl Fn() -> Strategy, counts: bool) -> Result<(), Failure> {
    for name in MODELS {
        let expected = golden(name)?;
        for compat_tlc in [false, true] {
            let (status, row) = check(name, strategy(), compat_tlc)?;
            if expected["verdict"] == "safety-violation" {
                assert_eq!(expected["violated_property"], "Inv", "{name}");
                assert_eq!(status, Status::Violation, "{name}: {row:?}");
                assert_eq!(
                    row.get("trace_validated"),
                    Some(&Json::Bool(true)),
                    "{name}: {row:?}"
                );
                continue;
            }
            assert_eq!(expected["verdict"], "success", "{name}");
            assert_eq!(status, Status::Success, "{name}: {row:?}");
            if !counts {
                continue;
            }
            for (ours, theirs) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                assert_eq!(
                    number(&row, ours),
                    expected["counts"][theirs].as_u64(),
                    "{name} {ours}: {row:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn exhaustive_search_matches_tlc() -> Result<(), Failure> {
    matches_tlc(|| Strategy::Symbolic, true)
}

#[test]
fn compiled_search_matches_tlc() -> Result<(), Failure> {
    matches_tlc(|| Strategy::compiled(1), true)
}

#[test]
fn bounded_paths_match_tlc() -> Result<(), Failure> {
    matches_tlc(
        || Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
        false,
    )
}
