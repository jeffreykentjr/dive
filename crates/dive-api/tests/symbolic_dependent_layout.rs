//! A type invariant whose bound reads a variable bounded before it (#1638),
//! such as `n \in 0..2 /\ m \in 0..n`.
//!
//! The layout joins the bound over the earlier variables' bounds; the type
//! invariant is still checked as a property, so a state outside it is a
//! violation, as in Core. The Python engine (`scripts/symbolic/engine.py`)
//! reads the bound the same way.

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

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-dependent-layout-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// Counters `n` and `m` with `m <= n`, and a function `f` whose codomain
/// grows with `n + m`, bounded by `type_ok`, stepping by `next`.
fn module(type_ok: &str, next: &str) -> String {
    format!(
        "---- MODULE Dep ----
EXTENDS Naturals
VARIABLES n, m, f
P == {{1, 2}}
TypeOK == {type_ok}
Init == n = 0 /\\ m = 0 /\\ f = [p \\in P |-> 0]
Next == {next}
Small == m < 2
====
"
    )
}

const TYPE_OK: &str = "n \\in 0..2 /\\ m \\in 0..n /\\ f \\in [P -> 0..(n + m)]";

/// The symbolic routes refuse an assignment whose value may leave the
/// layout on any state, guarded or not, so the steps stay in range with `%`.
const NEXT: &str = "/\\ n < 2
        /\\ n' = (n + 1) % 3
        /\\ m' \\in 0..n'
        /\\ \\E p \\in P : f' = [f EXCEPT ![p] = (n' + m') % 5]";

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

fn write(dir: &Path, source: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Dep.tla"), source)?;
    std::fs::write(dir.join("Dep.cfg"), config)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request =
        CheckRequest::new(dir.join("Dep.tla"), dir.join("Dep.cfg"), Strategy::Symbolic);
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
        file: dir.join("Dep.tla"),
        config: Some(dir.join("Dep.cfg")),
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

/// Asserts that the symbolic route gives Core's verdict, counts and depth,
/// and a validated trace for a violation.
fn agrees(dir: &Path, label: &str) -> Checked {
    let core = core(dir)?;
    let (status, row) = symbolic(dir)?;
    match core["verdict"].as_str() {
        Some("success") => assert_eq!(status, Status::Success, "{label}: {row:?}"),
        Some("invariant-violation") => {
            assert_eq!(status, Status::Violation, "{label}: {row:?}");
            assert_eq!(
                field(&row, "trace_validated")?,
                &Json::from(true),
                "{label}"
            );
            let name = core["property"].as_str().ok_or("no Core property")?;
            assert_eq!(
                field(&row, "ending")?,
                &Json::object([
                    ("kind", Json::from("invariant")),
                    ("name", Json::from(name))
                ]),
                "{label}"
            );
        }
        _ => return Err(format!("{label}: unexpected Core verdict {core}").into()),
    }
    let keys: &[&str] = if status == Status::Success {
        &["distinct", "generated", "depth"]
    } else {
        &["depth"]
    };
    for key in keys {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{label}: {key}");
    }
    Ok(())
}

#[test]
fn dependent_bounds_agree_with_core() -> Checked {
    let dir = folder("agree")?;
    for (label, type_ok) in [
        ("scalar and function", TYPE_OK),
        ("through a definition", "n \\in 0..2 /\\ Rest"),
    ] {
        let source = module(type_ok, NEXT).replace(
            "TypeOK ==",
            "Rest == m \\in 0..n /\\ f \\in [P -> 0..(n + m)]\nTypeOK ==",
        );
        write(&dir.0, &source, CONFIG)?;
        agrees(&dir.0, label)?;
    }
    Ok(())
}

#[test]
fn a_subset_bound_may_read_an_earlier_variable() -> Checked {
    let dir = folder("subset")?;
    let source = "---- MODULE Dep ----
EXTENDS Naturals
VARIABLES n, s
TypeOK == n \\in 0..2 /\\ s \\subseteq 0..n
Init == n = 0 /\\ s = {}
Next == n < 2 /\\ n' = (n + 1) % 3 /\\ \\E k \\in 0..n' : s' = s \\cup {k}
====
";
    write(&dir.0, source, CONFIG)?;
    agrees(&dir.0, "subseteq")
}

#[test]
fn a_violation_under_a_dependent_bound_replays_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    let config = CONFIG.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Small");
    write(&dir.0, &module(TYPE_OK, NEXT), &config)?;
    agrees(&dir.0, "Small")
}

/// The joined layout holds `m = 2` while `n = 1`, which the type invariant
/// excludes: reaching it is a `TypeOK` violation, never an assumption.
#[test]
fn a_state_outside_the_type_invariant_is_a_violation() -> Checked {
    let dir = folder("outside")?;
    let next = "/\\ n < 2
        /\\ n' = (n + 1) % 3
        /\\ m' = IF n' = 1 THEN 2 ELSE 0
        /\\ UNCHANGED f";
    write(&dir.0, &module(TYPE_OK, next), CONFIG)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    assert_eq!(core["property"], "TypeOK", "{core}");
    agrees(&dir.0, "outside")
}

/// A bound that reads a variable bounded later, or one bounded by a set
/// that is not a constant set of scalars, is refused by name.
#[test]
fn unsupported_dependent_bounds_are_refused() -> Checked {
    let dir = folder("refused")?;
    for (type_ok, reason) in [
        (
            "m \\in 0..n /\\ n \\in 0..2 /\\ f \\in [P -> 0..4]",
            "unbound state read in Init or layout: n",
        ),
        (
            "f \\in [P -> 0..4] /\\ n \\in 0..2 /\\ m \\in 0..f[1]",
            "layout bound reads f outside a constant set of scalars",
        ),
    ] {
        write(&dir.0, &module(type_ok, NEXT), CONFIG)?;
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Unsupported, "{type_ok}: {row:?}");
        assert_eq!(field(&row, "reason")?, &Json::from(reason), "{type_ok}");
    }
    Ok(())
}
