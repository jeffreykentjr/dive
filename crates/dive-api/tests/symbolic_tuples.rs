//! Tuples and Cartesian products in the symbolic core evaluator (#1634).
//!
//! A tuple of scalars is a scalar, `S \X T` is the finite set of them and
//! `t[i]` selects a component. The symbolic routes' counts agree with
//! Core's, and a violation is replayed at Core's depth. The Python engine
//! (`scripts/symbolic/engine.py`) reads tuples the same way.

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
        "---- MODULE Pairs ----
EXTENDS Naturals
VARIABLES p, n
TypeOK == p \\in (0..2) \\X (0..2) /\\ n \\in 0..3
Init == {init} /\\ n = 0
Next == \\/ p[1] < 2 /\\ p' = <<(p[1] + 1) % 3, p[2]>> /\\ n' = n
        \\/ p[1] = 2 /\\ p' = <<0, (p[2] + 1) % 3>> /\\ n' = (n + 1) % 4
Safe == p /= <<2, 2>>
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// A tuple assigned in `Init`, and one chosen from a Cartesian product.
const INITS: &[&str] = &["p = <<0, 0>>", "p \\in {0} \\X {0, 1}"];

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-tuples-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, init: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Pairs.tla"), module(init))?;
    std::fs::write(dir.join("Pairs.cfg"), config)
}

fn symbolic(dir: &Path, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("Pairs.tla"), dir.join("Pairs.cfg"), strategy);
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
        file: dir.join("Pairs.tla"),
        config: Some(dir.join("Pairs.cfg")),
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
fn tuple_counts_agree_with_core() -> Checked {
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
fn tuple_violations_replay_at_cores_depth() -> Checked {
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

/// Tuples of model values under `SYMMETRY`: the permutations rename each
/// component, also inside a record, so the counts are Core's orbit counts.
#[test]
fn tuples_under_symmetry_agree_with_core() -> Checked {
    let dir = folder("symmetry")?;
    let config = "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n\
                  SYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    for (layout, next) in [
        ("q \\in P \\X P", "\\E a, b \\in P : q' = <<a, b>>"),
        (
            "q \\in [t : P \\X P]",
            "\\E a, b \\in P : q' = [t |-> <<a, b>>]",
        ),
    ] {
        let module = format!(
            "---- MODULE Pairs ----\nEXTENDS Naturals, TLC\nCONSTANT P\nVARIABLE q\n\
             Perms == Permutations(P)\nTypeOK == {layout}\nInit == {layout}\nNext == {next}\n====\n"
        );
        std::fs::write(dir.0.join("Pairs.tla"), module)?;
        std::fs::write(dir.0.join("Pairs.cfg"), config)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{layout}: {core}");
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::compiled(4),
        ] {
            let (status, row) = symbolic(&dir.0, strategy)?;
            assert_eq!(status, Status::Success, "{layout}: {row:?}");
            for key in ["distinct", "generated", "depth"] {
                assert_eq!(field(&row, key)?, &number(&core, key)?, "{layout}: {key}");
            }
        }
    }
    Ok(())
}

/// A tuple of a model value and a number, stepped by both. The model value
/// takes three of its field's four codes, and the fourth must not decide
/// whether the action is symmetric. The counts are the pinned TLC's, as in
/// the `symbolic-symmetry` corpus.
#[test]
fn a_symmetric_tuple_action_is_counted() -> Checked {
    let dir = folder("second-component")?;
    std::fs::write(
        dir.0.join("Pairs.tla"),
        "---- MODULE Pairs ----\nEXTENDS Naturals, TLC\nCONSTANT P\nVARIABLE q\n\
         Perms == Permutations(P)\nTypeOK == q \\in P \\X {1, 2}\nInit == q \\in P \\X {1, 2}\n\
         Next == \\E a \\in P : q' = <<a, 3 - q[2]>>\n====\n",
    )?;
    std::fs::write(
        dir.0.join("Pairs.cfg"),
        "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n\
         SYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
    )?;
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::compiled(4),
    ] {
        let (status, row) = symbolic(&dir.0, strategy)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(field(&row, "distinct")?, &Json::from(2_i64));
        assert_eq!(field(&row, "generated")?, &Json::from(12_i64));
        assert_eq!(field(&row, "depth")?, &Json::from(1_i64));
    }
    Ok(())
}
