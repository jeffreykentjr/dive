//! `UNION` and tuple binders in the symbolic strategies, on the
//! specifications of `conformance/corpus/symbolic-union-binders`, against
//! Core's counts.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

macro_rules! spec {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!(
                "../../../conformance/corpus/symbolic-union-binders/specifications/",
                $name,
                "/",
                $name,
                ".tla"
            )),
        )
    };
}

const UNION: (&str, &str) = spec!("UnionForms");
const TUPLES: (&str, &str) = spec!("TupleBinders");

struct Directory(PathBuf, &'static str);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `spec` with `invariant` configured beside the type invariant.
fn written(
    (name, spec): (&'static str, &str),
    invariant: &str,
    case: &str,
) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-union-binders-{case}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let dir = Directory(path, name);
    std::fs::write(dir.0.join(format!("{name}.tla")), spec)?;
    std::fs::write(
        dir.0.join(format!("{name}.cfg")),
        format!("INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT {invariant}\n"),
    )?;
    Ok(dir)
}

fn run(dir: &Directory, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.0.join(format!("{}.tla", dir.1)),
        dir.0.join(format!("{}.cfg", dir.1)),
        strategy,
    );
    request.proof_key = ProofKey::None;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn exact() -> [Strategy; 2] {
    [Strategy::Symbolic, Strategy::compiled(1)]
}

fn path() -> Strategy {
    Strategy::symbolic_path(vec![6], None, PathReceipt::default())
}

/// Core's report on the same files, at one worker.
fn core(dir: &Directory) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.0.join(format!("{}.tla", dir.1)),
        config: Some(dir.0.join(format!("{}.cfg", dir.1))),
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

fn holds(spec: (&'static str, &str), case: &str) -> Checked {
    let dir = written(spec, "Holds", case)?;
    let core = core(&dir)?;
    assert_eq!(core["verdict"], "success", "{core}");
    for strategy in exact() {
        let (status, row) = run(&dir, strategy)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}: {row:?}");
        }
    }
    let (status, row) = run(&dir, path())?;
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}

fn fails(spec: (&'static str, &str), invariant: &str, case: &str) -> Checked {
    let dir = written(spec, invariant, case)?;
    let core = core(&dir)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    for strategy in exact() {
        let (status, row) = run(&dir, strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(field(&row, "depth")?, &number(&core, "depth")?, "{row:?}");
    }
    let (status, row) = run(&dir, path())?;
    assert_eq!(status, Status::Violation, "{row:?}");
    Ok(())
}

#[test]
fn unions_agree_with_core() -> Checked {
    holds(UNION, "union-holds")
}

#[test]
fn a_false_union_invariant_fails_at_core_depth() -> Checked {
    fails(UNION, "Fails", "union-fails")?;
    fails(UNION, "MapFails", "union-map-fails")
}

#[test]
fn tuple_binders_agree_with_core() -> Checked {
    holds(TUPLES, "tuple-holds")
}

#[test]
fn a_false_tuple_invariant_fails_at_core_depth() -> Checked {
    fails(TUPLES, "Fails", "tuple-fails")
}

/// The mutant whose pattern takes the components in the other order breaks
/// the invariant.
#[test]
fn swapping_tuple_names_is_caught() -> Checked {
    let swapped = TUPLES.1.replace(
        "\\A <<a, b>> \\in pairs : mark[<<a, b>>] = 1",
        "\\A <<b, a>> \\in pairs : mark[<<a, b>>] = 1",
    );
    assert_ne!(swapped, TUPLES.1);
    let dir = written((TUPLES.0, &swapped), "Holds", "tuple-swapped")?;
    let core = core(&dir)?;
    assert_ne!(core["verdict"], "success", "{core}");
    for strategy in exact() {
        assert_ne!(run(&dir, strategy)?.0, Status::Success);
    }
    Ok(())
}

/// A reached binding of a member of another length is TLC's error.
#[test]
fn a_tuple_of_another_length_is_not_a_success() -> Checked {
    let short = TUPLES.1.replace("<<2, 2, 1>>}", "<<2, 2>>}");
    assert_ne!(short, TUPLES.1);
    let dir = written((TUPLES.0, &short), "Holds", "tuple-short")?;
    assert_eq!(core(&dir)?["verdict"], "evaluation-error");
    for strategy in exact().into_iter().chain([path()]) {
        let (status, row) = run(&dir, strategy)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
    }
    Ok(())
}

/// D-028. TLC counts the shared record twice per step when one inner set
/// is lazy. Canonical enumeration produces the same states once per step.
#[test]
fn union_of_overlapping_record_sets_counts_each_member_once() -> Checked {
    let spec = (
        "Overlap",
        r"---- MODULE Overlap ----
EXTENDS Naturals
VARIABLES s, x
Init == s = [a : {1, 2}] /\ x = [a |-> 0]
Next == UNCHANGED s /\ x' \in UNION {s, {[a |-> 1]}}
TypeInvariant == s \in {[a : {1, 2}]} /\ x \in [a : 0..2]
Holds == x.a \in 0..2
====
",
    );
    let dir = written(spec, "Holds", "union-overlap")?;
    let report = core(&dir)?;
    assert_eq!(report["verdict"], "success");
    for strategy in exact() {
        let (status, row) = run(&dir, strategy)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for (key, count) in [("generated", 7_u64), ("distinct", 3), ("depth", 2)] {
            assert_eq!(number(&report, key)?, Json::from(count), "{key}");
            assert_eq!(field(&row, key)?, &Json::from(count), "{row:?}");
        }
    }
    Ok(())
}
