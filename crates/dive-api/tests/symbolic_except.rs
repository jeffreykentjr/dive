//! `EXCEPT` with several clauses and record fields in the symbolic core
//! evaluator (#1648).
//!
//! Each clause applies to the result of the ones before it, and `!.f`
//! replaces a record field. The symbolic routes' counts agree with Core's,
//! and a violation is replayed at Core's depth. The Python engine
//! (`scripts/symbolic/engine.py`) reads `EXCEPT` the same way.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn module(init: &str) -> String {
    format!(
        "---- MODULE Can ----
EXTENDS Naturals
VARIABLES can, seen
TypeOK == can \\in [black : 0..3, white : 0..3] /\\ seen \\in [{{1, 2}} -> 0..3]
Init == {init} /\\ seen = [i \\in {{1, 2}} |-> 0]
Next == \\/ can.black > 0
           /\\ can' = [can EXCEPT !.black = (@ + 3) % 4, !.white = (@ + 1) % 4]
           /\\ seen' = [seen EXCEPT ![1] = can.black, ![2] = (@ + 1) % 4, ![2] = (@ + 1) % 4]
        \\/ can.black = 0 /\\ can' = [can EXCEPT !.black = 3, !.white = 0] /\\ UNCHANGED seen
Safe == can.white /= 3
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// A record assigned in `Init`, and one chosen from a filtered record set.
const INITS: &[&str] = &[
    "can = [black |-> 3, white |-> 0]",
    "can \\in {c \\in [black : 0..3, white : 0..3] : c.black + c.white = 3}",
];

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-except-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, init: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Can.tla"), module(init))?;
    std::fs::write(dir.join("Can.cfg"), config)
}

fn symbolic(dir: &Path, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("Can.tla"), dir.join("Can.cfg"), strategy);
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
        file: dir.join("Can.tla"),
        config: Some(dir.join("Can.cfg")),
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
fn except_counts_agree_with_core() -> Checked {
    let dir = folder("success")?;
    for init in INITS {
        write(&dir.0, init, CONFIG)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{init}: {core}");
        let (status, row) = symbolic(&dir.0, Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{init}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(field(&row, key)?, &number(&core, key)?, "{init}: {key}");
        }
    }
    Ok(())
}

#[test]
fn except_violations_replay_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    let config = CONFIG.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Safe");
    for init in INITS {
        write(&dir.0, init, &config)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "invariant-violation", "{init}: {core}");
        // The search reports the states on the trace, as TLC's depth
        // does; the path search reports its steps.
        let length = core["counterexample"]["trace"]["states"]
            .as_array()
            .ok_or_else(|| format!("no trace in {core}"))?
            .len();
        let path = Strategy::symbolic_path(vec![12], None, PathReceipt::default());
        for (strategy, key, expected) in [
            (Strategy::Symbolic, "depth", length),
            (path, "path_depth", length.saturating_sub(1)),
        ] {
            let (status, row) = symbolic(&dir.0, strategy)?;
            assert_eq!(status, Status::Violation, "{init}: {row:?}");
            assert_eq!(field(&row, "trace_validated")?, &Json::from(true), "{init}");
            assert_eq!(field(&row, key)?, &Json::from(expected), "{init}: {key}");
        }
    }
    Ok(())
}
