//! `LET` operators with parameters on the symbolic routes (#1747).
//!
//! CRDT gossips with `LET Max(a, b) == IF a > b THEN a ELSE b IN ...`. The
//! symbolic engines apply such an operator in its own frame, as a top-level
//! one; one that reads a name of the enclosing frame is refused as a
//! `captured local`. Verdicts, counts and replayed counterexamples agree
//! with Core's on the same files. The Python engine
//! (`scripts/symbolic/engine.py`) does the same.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Grow-only counters gossiped between two nodes, as in CRDT.
const CRDT: &str = "---- MODULE Crdt ----
EXTENDS Naturals
VARIABLE counter
Node == {\"a\", \"b\"}
TypeOK == counter \\in [Node -> [Node -> 0..2]]
Init == counter = [n \\in Node |-> [o \\in Node |-> 0]]
Increment(n) == counter[n][n] < 2 /\\ counter' = [counter EXCEPT ![n][n] = @ + 1]
Gossip(n, o) ==
  LET Max(a, b) == IF a > b THEN a ELSE b IN
  counter' = [counter EXCEPT ![o] = [m \\in Node |-> Max(counter[n][m], counter[o][m])]]
Next == \\/ \\E n \\in Node : Increment(n)
        \\/ \\E n, o \\in Node : Gossip(n, o)
Safety == \\A n, o \\in Node : counter[n][n] >= counter[o][n]
Low == counter[\"b\"][\"a\"] < 2
====
";

fn folder(name: &str, invariants: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-let-operators-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let folder = Directory(path);
    std::fs::write(folder.0.join("Crdt.tla"), CRDT)?;
    std::fs::write(
        folder.0.join("Crdt.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\n"),
    )?;
    Ok(folder)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Crdt.tla"),
        dir.join("Crdt.cfg"),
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
        file: dir.join("Crdt.tla"),
        config: Some(dir.join("Crdt.cfg")),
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
fn let_operators_agree_with_core() -> Checked {
    let dir = folder("success", "TypeOK Safety")?;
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
fn a_violation_through_a_let_operator_replays_at_cores_depth() -> Checked {
    let dir = folder("violation", "TypeOK Safety Low")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}
