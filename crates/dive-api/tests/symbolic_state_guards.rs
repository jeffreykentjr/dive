//! State-level guards that TLC follows along one path, against Core at one
//! worker: `=>`, a conjunction inside a disjunction, `\A` over a
//! conjunction, `~` and `<=>`, as in the German protocol's `SendGnt`,
//! `SendInv` and `RecvInvAck`; a Boolean function application, as in
//! `SyncTerminationDetection`'s `active[i]`; an infix disjunction of three
//! arms, as in `EWD840`'s `PassToken`; and a Boolean variable under `=>`.
//!
//! TLC walks `A => B` as `B` where `A` holds and `\A` as the conjunction of
//! its instances, so such a guard yields at most one successor per binding
//! and the symbolic route guards one witness by its value. A disjunction
//! still enumerates its arms where they overlap, and a guard that would
//! branch inside `=>` is refused by name.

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
        "dive-symbolic-state-guards-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// A directory that grants a node a request when `guard` holds, after the
/// German protocol's control part.
fn module(guard: &str) -> String {
    format!(
        "---- MODULE Guards ----
EXTENDS Naturals
VARIABLES cmd, owner, shared, flag, up, busy
Node == {{1, 2}}
TypeOK == /\\ cmd \\in {{\"Empty\", \"ReqS\", \"ReqE\"}}
          /\\ owner \\in 0..2
          /\\ shared \\subseteq Node
          /\\ flag \\in 0..1
          /\\ up \\in [Node -> BOOLEAN]
          /\\ busy \\in BOOLEAN
Init == /\\ cmd = \"Empty\" /\\ owner = 0 /\\ shared = {{}} /\\ flag = 0
        /\\ up = [n \\in Node |-> TRUE] /\\ busy = FALSE
Request == /\\ cmd = \"Empty\"
           /\\ \\E c \\in {{\"ReqS\", \"ReqE\"}} : cmd' = c
           /\\ UNCHANGED <<owner, shared, flag, up, busy>>
Grant(i) == /\\ cmd # \"Empty\"
            /\\ {guard}
            /\\ shared' = shared \\cup {{i}}
            /\\ owner' = i
            /\\ flag' = IF cmd = \"ReqE\" THEN 1 ELSE 0
            /\\ up' = [up EXCEPT ![i] = FALSE]
            /\\ busy' = (cmd = \"ReqE\")
            /\\ cmd' = \"Empty\"
Release(i) == /\\ i \\in shared
              /\\ shared' = shared \\ {{i}}
              /\\ owner' = 0
              /\\ flag' = 0
              /\\ up' = [up EXCEPT ![i] = TRUE]
              /\\ busy' = FALSE
              /\\ UNCHANGED cmd
Next == Request \\/ \\E i \\in Node : Grant(i) \\/ Release(i)
Exclusive == (flag = 1) => (shared = {{owner}})
Directory == (owner = 0) <=> (shared = {{}})
====
"
    )
}

/// The guards, each with the extra configuration lines it runs under.
const GUARDS: &[(&str, &str)] = &[
    // SendGnt: an implication.
    ("cmd = \"ReqE\" => shared = {}", ""),
    // SendInv: a conjunction inside a state-level disjunction.
    ("(cmd = \"ReqE\" \\/ (cmd = \"ReqS\" /\\ flag = 0))", ""),
    // RecvInvAck in the mutex variant: a bounded \A over a conjunction.
    (
        "\\A j \\in Node : (j \\in shared => owner # j) /\\ flag \\in 0..1",
        "",
    ),
    // A negated conjunction and an equivalence.
    ("~(cmd = \"ReqS\" /\\ flag = 1)", ""),
    ("((cmd = \"ReqE\") <=> (shared = {}))", ""),
    // Overlapping arms: each is its own witness, as in TLC's generated count.
    ("(flag = 0 \\/ (flag = 0 /\\ cmd = \"ReqS\"))", ""),
    // SyncTerminationDetection's `active[i]`: a Boolean function application.
    ("up[i]", ""),
    // EWD840's PassToken: `A \\/ B \\/ C`, parsed as `(A \\/ B) \\/ C`.
    ("~ up[i] \\/ flag = 0 \\/ cmd = \"ReqS\"", ""),
    // A Boolean variable as the conclusion of `=>`.
    ("owner # 0 => busy", ""),
    // `<=>` in an invariant that holds.
    ("cmd = \"ReqE\" => shared = {}", "INVARIANT Exclusive\n"),
    // Deadlock checking off.
    ("cmd = \"ReqE\" => shared = {}", "CHECK_DEADLOCK FALSE\n"),
];

fn write(dir: &Path, guard: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Guards.tla"), module(guard))?;
    std::fs::write(
        dir.join("Guards.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\n{config}"),
    )
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Guards.tla"),
        dir.join("Guards.cfg"),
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
        file: dir.join("Guards.tla"),
        config: Some(dir.join("Guards.cfg")),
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

/// The `kind` and, when there is one, `name` of the row's ending.
fn ending(row: &Row) -> Result<(Option<&str>, Option<&str>), String> {
    let ending = field(row, "ending")?;
    Ok((
        ending.get("kind").and_then(Json::as_str),
        ending.get("name").and_then(Json::as_str),
    ))
}

/// Core's verdict, and the symbolic route agrees with it: counts on
/// success; otherwise the ending, a validated trace and its length, which
/// is Core's counterexample's (`statistics.depth` is how far Core's search
/// had got).
fn agrees(dir: &Path, label: &str) -> Result<String, Box<dyn std::error::Error>> {
    let core = core(dir)?;
    let verdict = core["verdict"]
        .as_str()
        .ok_or("no Core verdict")?
        .to_owned();
    let (status, row) = symbolic(dir)?;
    match verdict.as_str() {
        "success" => {
            assert_eq!(status, Status::Success, "{label}: {row:?}");
            for key in ["distinct", "generated", "depth"] {
                assert_eq!(field(&row, key)?, &number(&core, key)?, "{label}: {key}");
            }
            return Ok(verdict);
        }
        "deadlock" => {
            assert_eq!(status, Status::Violation, "{label}: {row:?}");
            assert_eq!(ending(&row)?.0, Some("deadlock"), "{label}: {row:?}");
        }
        "invariant-violation" => {
            let name = core["property"].as_str().ok_or("no Core property")?;
            assert_eq!(status, Status::Violation, "{label}: {row:?}");
            assert_eq!(
                ending(&row)?,
                (Some("invariant"), Some(name)),
                "{label}: {row:?}"
            );
        }
        other => return Err(format!("{label}: Core answered {other}: {core}").into()),
    }
    let trace = core["counterexample"]["states"]
        .as_array()
        .ok_or("no Core counterexample")?;
    assert_eq!(
        field(&row, "depth")?,
        &Json::from(trace.len()),
        "{label}: {core}"
    );
    assert_eq!(
        field(&row, "trace_validated")?,
        &Json::from(true),
        "{label}"
    );
    Ok(verdict)
}

#[test]
fn one_path_guards_agree_with_core() -> Checked {
    let dir = folder("agree")?;
    for (guard, config) in GUARDS {
        write(&dir.0, guard, config)?;
        agrees(&dir.0, &format!("{guard} [{config}]"))?;
    }
    Ok(())
}

/// `Directory` fails once one node releases while the other still shares:
/// found through an implication guard at Core's trace length.
#[test]
fn an_equivalence_invariant_fails_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    write(
        &dir.0,
        "cmd = \"ReqE\" => shared = {}",
        "INVARIANT Directory\n",
    )?;
    assert_eq!(agrees(&dir.0, "directory")?, "invariant-violation");
    Ok(())
}

/// A conclusion that is a disjunction may branch in TLC's walk, so the
/// implication is not read as one guard: it is refused by name where Core
/// checks it.
#[test]
fn an_implication_that_may_branch_is_refused() -> Checked {
    let dir = folder("refused")?;
    write(&dir.0, "cmd = \"ReqE\" => (shared = {} \\/ flag = 1)", "")?;
    let core = core(&dir.0)?;
    assert_ne!(core["verdict"], "error", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        field(&row, "reason")?,
        &Json::from("unsupported action guard: Implies")
    );
    Ok(())
}
