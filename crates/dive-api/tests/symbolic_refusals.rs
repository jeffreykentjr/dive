//! Valid specifications the symbolic strategies once refused, against the
//! pinned TLC goldens of `conformance/corpus/symbolic-refusals`: operator
//! arguments TLC never reads, `EXCEPT` outside a domain and on whole tuple
//! values, record application by name, quantifiers that stop at the deciding
//! binding and tuples of different lengths.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// The models whose `TypeOK` bounds every variable, so that `symbolic`
/// searches them; the path strategy checks these and [`INFERRED`].
const BOUNDED: &[&str] = &[
    "ExceptPastEndWhole",
    "ExceptTuple",
    "ExceptViolation",
    "LazyArgument",
    "QuantifierStops",
    "RecordApply",
    "UnequalTuples",
];

/// The models whose layout only the path strategy infers.
const INFERRED: &[&str] = &["ExceptPastEnd"];

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn golden(name: &str) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let path = repository().join(format!(
        "conformance/golden/tlc-2026.10.06.014338/symbolic-refusals/specifications/{name}/{name}.cfg.json"
    ));
    let document: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    Ok(document["result"].clone())
}

fn check(
    name: &str,
    strategy: Strategy,
    compat_tlc: bool,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = repository().join(format!(
        "conformance/corpus/symbolic-refusals/specifications/{name}"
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
        return Err(format!("{name}: no row: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn number(row: &Row, key: &str) -> Option<u64> {
    let value = row.get(key).and_then(Json::as_int)?;
    u64::try_from(value).ok()
}

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    for name in BOUNDED {
        let expected = golden(name)?;
        for compat_tlc in [false, true] {
            let (status, row) = check(name, Strategy::Symbolic, compat_tlc)?;
            if expected["verdict"] == "safety-violation" {
                assert_eq!(status, Status::Violation, "{name}: {row:?}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                assert_eq!(number(&row, "depth"), Some(3), "{name}: {row:?}");
                continue;
            }
            assert_eq!(expected["verdict"], "success", "{name}");
            assert_eq!(status, Status::Success, "{name}: {row:?}");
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
fn bounded_paths_match_tlc() -> Checked {
    for name in BOUNDED.iter().chain(INFERRED) {
        let expected = golden(name)?;
        // No state is deeper than five steps, so the bound covers them all.
        let strategy = Strategy::symbolic_path(vec![5], None, PathReceipt::default());
        let (status, row) = check(name, strategy, false)?;
        if expected["verdict"] == "safety-violation" {
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            assert_eq!(number(&row, "path_depth"), Some(2), "{name}: {row:?}");
        } else {
            assert_eq!(status, Status::Success, "{name}: {row:?}");
        }
    }
    Ok(())
}

/// `"" = <<>>` (ADR 0172). TLC stops with an error on this comparison, so
/// there is no golden: Core, which answers it by the same ruling, is the
/// comparison.
#[test]
fn a_string_equals_the_tuple_of_its_characters() -> Checked {
    let folder = std::env::temp_dir().join(format!("dive-empty-string-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let file = folder.join("Model.tla");
    let config = folder.join("Model.cfg");
    std::fs::write(
        &file,
        r#"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, s
TypeOK == x \in 0..1 /\ s \in {"", "a"}
Init == x = 0 /\ s = ""
Next == x' = 1 - x /\ UNCHANGED s
Inv == /\ x \in 0..1
       /\ s = <<>>
       /\ <<>> = s
       /\ s # <<x, x>>
====
"#,
    )?;
    std::fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
    )?;
    let core = dive_api::check_file(&dive_api::CheckRequest {
        file: file.clone(),
        config: Some(config.clone()),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    })?
    .to_json();
    assert_eq!(core["verdict"], "success", "{core}");
    let mut request = CheckRequest::new(file, config, Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    std::fs::remove_dir_all(&folder)?;
    assert!(
        matches!(outcome, Outcome::Done(Status::Success)),
        "{rows:?}"
    );
    let row = rows.pop().ok_or("no row")?;
    assert_eq!(number(&row, "distinct"), Some(2), "{row:?}");
    Ok(())
}
