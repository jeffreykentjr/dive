//! `DOMAIN` on the symbolic route (#1665): a function's ground domain and a
//! record's field names give Core's counts, depths and replayed
//! counterexamples, and `DOMAIN` of a value that is not a function is
//! refused by name. The Python engine agrees (`corpus/FIX1665.toml`).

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
        "dive-symbolic-domain-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// Writes `M.tla` and `M.cfg` into `dir`.
fn write(dir: &Path, module: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("M.tla"), module)?;
    std::fs::write(dir.join("M.cfg"), config)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), Strategy::Symbolic);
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
        file: dir.join("M.tla"),
        config: Some(dir.join("M.cfg")),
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

const FUNCTION: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE f
TypeOK == f \\in [{1, 2, 3} -> {0, 1}]
Init == f = [i \\in {1, 2, 3} |-> 0]
Next == \\E i \\in DOMAIN f : f' = [f EXCEPT ![i] = 1 - f[i]]
Whole == DOMAIN f = {1, 2, 3}
Few == f[1] + f[2] + f[3] < 2
====
";

const RECORD: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE r
TypeOK == r \\in [a : {0, 1}, b : {0, 1}]
Init == r = [a |-> 0, b |-> 0]
Next == r' = [a |-> r.b, b |-> 1 - r.a]
Fields == DOMAIN r = {\"a\", \"b\"} /\\ \"c\" \\notin DOMAIN r
====
";

#[test]
fn domain_gives_cores_counts() -> Checked {
    let dir = folder("success")?;
    for (module, invariant) in [(FUNCTION, "Whole"), (RECORD, "Fields")] {
        let config = format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT {invariant}\n");
        write(&dir.0, module, &config)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{invariant}: {core}");
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Success, "{invariant}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(
                field(&row, key)?,
                &number(&core, key)?,
                "{invariant}: {key}"
            );
        }
    }
    Ok(())
}

#[test]
fn a_violation_over_domain_replays_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    write(
        &dir.0,
        FUNCTION,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Few\n",
    )?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}

#[test]
fn domain_of_a_value_that_is_not_a_function_is_refused_by_name() -> Checked {
    let dir = folder("refused")?;
    let module = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \\in {0, 1}
Init == x = 0
Next == x' = 1 - x
Bad == DOMAIN x = {}
====
";
    write(
        &dir.0,
        module,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Bad\n",
    )?;
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        field(&row, "reason")?,
        &Json::from("DOMAIN of a value that is not a function")
    );
    Ok(())
}

#[test]
fn variable_length_functions_guard_only_present_positions() -> Checked {
    let dir = folder("variable-length")?;
    let module = r"---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
TypeOK == x \in 0..3
F == [i \in 1..x |-> 1 \div (x-i+1)]
Safe == DOMAIN F = 1..x /\ (x = 0 \/ F[x] = 1)
Bad == Len(F) < 3
Live == x = 0 \/ [i \in 1..x |-> 1 \div (x-i)][x] = 1
Hole == 2 \in DOMAIN [i \in IF x=0 THEN {1,3} ELSE {1,2,3} |-> i]
Flag == TRUE \in DOMAIN [i \in IF x=0 THEN {TRUE} ELSE BOOLEAN |-> 1]
====
";
    for (invariant, expected) in [
        ("Safe", Status::Success),
        ("Bad", Status::Violation),
        ("Live", Status::Violation),
        ("Hole", Status::Violation),
        ("Flag", Status::Unsupported),
    ] {
        let cfg =
            format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {invariant}\nCHECK_DEADLOCK FALSE\n");
        write(&dir.0, module, &cfg)?;
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, expected, "{invariant} {row:?}");
        match invariant {
            "Safe" => {
                for key in ["generated", "distinct", "depth"] {
                    assert_eq!(field(&row, key)?, &Json::from(4_u64), "{row:?}");
                }
            }
            "Bad" => {
                assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
                assert_eq!(field(&row, "depth")?, &Json::from(4_u64));
            }
            "Hole" => {
                assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
                assert_eq!(field(&row, "depth")?, &Json::from(1_u64));
            }
            "Live" => {
                crate::symbolic_golden::evaluation(status, &row, 76, true);
                assert_eq!(field(&row, "reason")?, &Json::from("division by zero"));
                assert_eq!(field(&row, "depth")?, &Json::from(2_u64));
            }
            _ => assert_eq!(
                field(&row, "reason")?,
                &Json::from("symbolic function domain")
            ),
        }
    }
    Ok(())
}
