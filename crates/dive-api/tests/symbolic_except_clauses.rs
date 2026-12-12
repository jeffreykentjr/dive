//! `EXCEPT` with several clauses on the symbolic routes (#1745).
//!
//! `DieHarder` pours one jug into another with `[contents EXCEPT ![j] = @ -
//! amount, ![k] = @ + amount]`. The symbolic engines apply the clauses in
//! order, as `[[f EXCEPT !p = a] EXCEPT !q = b]` does, each `@` reading the
//! result of the clauses before it. Verdicts, counts and replayed
//! counterexamples agree with Core's on the same files. The Python engine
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

/// Two jugs filled, emptied and poured into each other, as in `DieHarder`.
const JUGS: &str = "---- MODULE Jugs ----
EXTENDS Naturals
VARIABLE contents
Jug == {\"small\", \"big\"}
Cap == [j \\in Jug |-> IF j = \"small\" THEN 3 ELSE 5]
Min(m, n) == IF m < n THEN m ELSE n
TypeOK == contents \\in [Jug -> 0..5]
Init == contents = [j \\in Jug |-> 0]
Fill(j) == contents' = [contents EXCEPT ![j] = Cap[j]]
Empty(j) == contents' = [contents EXCEPT ![j] = 0]
Pour(j, k) == /\\ contents[j] > 0 /\\ contents[k] < Cap[k]
              /\\ LET amount == Min(contents[j], Cap[k] - contents[k])
                 IN contents' = [contents EXCEPT ![j] = @ - amount, ![k] = @ + amount]
Next == \\E j \\in Jug : \\/ Fill(j)
                       \\/ Empty(j)
                       \\/ \\E k \\in Jug \\ {j} : Pour(j, k)
NoGoal == contents[\"big\"] # 4
====
";

fn folder(name: &str, invariants: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-except-clauses-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let folder = Directory(path);
    std::fs::write(folder.0.join("Jugs.tla"), JUGS)?;
    std::fs::write(
        folder.0.join("Jugs.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\n"),
    )?;
    Ok(folder)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Jugs.tla"),
        dir.join("Jugs.cfg"),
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
        file: dir.join("Jugs.tla"),
        config: Some(dir.join("Jugs.cfg")),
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
fn several_except_clauses_agree_with_core() -> Checked {
    let dir = folder("success", "TypeOK")?;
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
fn the_die_hard_goal_replays_at_cores_depth() -> Checked {
    let dir = folder("violation", "TypeOK NoGoal")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}
