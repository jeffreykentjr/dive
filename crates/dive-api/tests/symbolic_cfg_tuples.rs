//! Tuple-valued configured constants on the symbolic routes.
//!
//! The Apalache-style configurations bind constants to tuples and sets of
//! tuples: `Id <- IdVal` with `IdVal == <<3, 1, 2>>` (`APChangRoberts`),
//! and `nbrs <- nbrsVal` with a set of pairs of processes (`APspanning`).
//! The symbolic engines read a tuple of scalars as one scalar, and their
//! verdicts, counts and replayed counterexamples agree with Core's on the
//! same files. The Python engine (`scripts/symbolic/engine.py`) reads them
//! the same way.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Outcome, Profile, ProofKey, Replay, Revision, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A token passed along configured edges, carrying the configured
/// identity of the node that holds it.
const ROOT: &str = "---- MODULE Ring ----
EXTENDS Naturals
CONSTANTS Id, Edges
VARIABLES at, best
Node == {1, 2, 3}
TypeOK == at \\in Node /\\ best \\in {1, 2, 3}
Init == at = 1 /\\ best = Id[1]
Next == \\E n \\in Node :
          /\\ <<at, n>> \\in Edges
          /\\ at' = n
          /\\ best' = IF Id[n] > best THEN Id[n] ELSE best
Low == best # 3
IdVal == <<2, 1, 3>>
EdgesVal == {<<1, 2>>, <<2, 3>>, <<3, 1>>}
====
";

/// The tuples bound through definitions.
const BOUND: &str = "CONSTANTS\n  Id <- IdVal\n  Edges <- EdgesVal\n\
                     INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

fn folder(name: &str, config: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-cfg-tuples-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let folder = Directory(path);
    std::fs::write(folder.0.join("Ring.tla"), ROOT)?;
    std::fs::write(folder.0.join("Ring.cfg"), config)?;
    Ok(folder)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Ring.tla"),
        dir.join("Ring.cfg"),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's report on the same files, at one worker.
fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("Ring.tla"),
        config: Some(dir.join("Ring.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

#[test]
fn tuple_constants_agree_with_core() -> Checked {
    let dir = folder("success", BOUND)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    Ok(())
}

#[test]
fn a_violation_under_tuple_constants_replays_at_cores_depth() -> Checked {
    let dir = folder("violation", &format!("{BOUND}INVARIANT Low\n"))?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    let trace = field(&row, "trace")?.clone();
    let revision = Revision::new(dir.0.join("Ring.tla"), dir.0.join("Ring.cfg"));
    assert_eq!(
        symbolic::validate_trace(&revision, &trace, Replay::of(Profile::Default)),
        Ok(())
    );
    Ok(())
}

/// A tuple whose component is a set is refused by name.
#[test]
fn a_tuple_constant_with_a_set_component_is_refused() -> Checked {
    let source = ROOT.replace("IdVal == <<2, 1, 3>>", "IdVal == <<2, {1}, 3>>");
    let dir = folder("set-component", BOUND)?;
    std::fs::write(dir.0.join("Ring.tla"), source)?;
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        field(&row, "reason")?,
        &Json::from("tuple components must have finite scalar values")
    );
    Ok(())
}
