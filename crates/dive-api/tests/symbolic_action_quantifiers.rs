//! `\A` and `\E` as action guards on the symbolic routes.
//!
//! While a variable is unassigned, TLC's `getNextStates` walks a state-level
//! quantifier in an action: `\E` as one arm per element, and `\A` as the
//! conjunction of its bodies, with each body's disjunctions split. The
//! symbolic routes walk them the same way, so the counts agree with Core's,
//! duplicate witnesses included, and a violation is replayed at Core's
//! depth. The Python engine (`scripts/symbolic/engine.py`) walks them the
//! same way.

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

/// A two-process request ladder after `LamportMutex`: `Enter` guards with
/// `\A` over the other process, `Leave` with `\E` over the state-dependent
/// set `c`, whose arms overlap, and `Reset` with `\A` over `c`. `Idle`'s
/// guard is a disjunction behind an operator, whose arms overlap at `Init`.
const MODULE: &str = "---- MODULE Quant ----
EXTENDS Naturals
VARIABLES r, c
P == {1, 2}
Beats(p, q) == \\/ r[q] = 0
               \\/ r[p] < r[q]
               \\/ r[p] = r[q] /\\ p < q
Full(q) == r[q] = 2
Either == r[1] = 0 \\/ r[2] = 0
Idle == Either /\\ UNCHANGED <<r, c>>
TypeOK == r \\in [P -> 0..2] /\\ c \\in SUBSET P
Init == r = [p \\in P |-> 0] /\\ c = {}
Bump(p) == r[p] < 2 /\\ r' = [r EXCEPT ![p] = (@ + 1) % 3] /\\ UNCHANGED c
Enter(p) == /\\ r[p] > 0
            /\\ \\A q \\in P \\ {p} : Beats(p, q)
            /\\ c' = c \\cup {p}
            /\\ UNCHANGED r
Leave == /\\ \\E q \\in c : r[q] > 0
         /\\ c' = {}
         /\\ UNCHANGED r
Reset == /\\ c # {}
         /\\ \\A q \\in c : Full(q)
         /\\ r' = [p \\in P |-> 0]
         /\\ c' = {}
Next == (\\E p \\in P : Bump(p) \\/ Enter(p)) \\/ Leave \\/ Reset \\/ Idle
Safe == c # P
====
";

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-action-quantifiers-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, config: &str) -> std::io::Result<()> {
    write_module(dir, MODULE, config)
}

fn write_module(dir: &Path, module: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Quant.tla"), module)?;
    std::fs::write(dir.join("Quant.cfg"), config)
}

fn symbolic(dir: &Path, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("Quant.tla"), dir.join("Quant.cfg"), strategy);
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
        file: dir.join("Quant.tla"),
        config: Some(dir.join("Quant.cfg")),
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
fn quantified_guards_count_like_core() -> Checked {
    let dir = folder("success")?;
    write(&dir.0, CONFIG)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0, Strategy::Symbolic)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    Ok(())
}

#[test]
fn quantified_guard_violations_replay_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    write(
        &dir.0,
        &CONFIG.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Safe"),
    )?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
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
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
        assert_eq!(field(&row, key)?, &Json::from(expected), "{key}");
    }
    Ok(())
}

/// `\A` over 1500 elements, with an operator body and with a `LET` body:
/// the walk's nesting does not grow with the number of elements.
const WIDE: &str = "---- MODULE Quant ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \\in 0..2 /\\ y \\in {0}
Init == x = 0 /\\ y = 0
Op(q) == x < q + 100
Next == BODY /\\ x' = (x + 1) % 3 /\\ y' = y
====
";

#[test]
fn wide_universal_guards_agree_with_core() {
    // The checks recurse on the native stack, as the engines' own threads
    // allow; the default test thread is too small for them.
    let joined = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| wide().map_err(|e| e.to_string()))
        .map(std::thread::JoinHandle::join);
    assert!(matches!(joined, Ok(Ok(Ok(())))), "{joined:?}");
}

fn wide() -> Checked {
    for (name, body) in [
        ("operator", "(\\A q \\in 1..1500 : Op(q))"),
        ("let", "(\\A q \\in 1..1500 : LET b == q + 100 IN x < b)"),
    ] {
        let dir = folder(&format!("wide-{name}"))?;
        write_module(&dir.0, &WIDE.replace("BODY", body), CONFIG)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{name}: {core}");
        let (status, row) = symbolic(&dir.0, Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        for (key, expected) in [("generated", 4_u64), ("distinct", 3), ("depth", 3)] {
            assert_eq!(
                number(&core, key)?,
                Json::from(expected),
                "{name}: Core {key}"
            );
            assert_eq!(field(&row, key)?, &Json::from(expected), "{name}: {key}");
        }
    }
    Ok(())
}
