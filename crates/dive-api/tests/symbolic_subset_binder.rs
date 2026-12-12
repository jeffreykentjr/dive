//! `\E r \in SUBSET S` in actions against Core at one worker (#1690).
//!
//! TLC and Core evaluate `S` in the current state and walk the body once
//! for each subset of it; every successor of every binding counts toward
//! generated. The symbolic route binds each subset `T` of the members of
//! `S` under the condition that all of `T` is in `S`, so a subset with a
//! member that has left `S` takes no step and no valid subset is lost.
//! More than 16 members refuse by name.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;
use serde_json::Value;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-subset-binder-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// A pool that each step takes a nonempty subset out of: `held` is the
/// subset taken and `last` the pool it was taken from.
const POOL: &str = "---- MODULE Subsets ----
EXTENDS Naturals, FiniteSets
VARIABLES pool, held, last
TypeOK == pool \\subseteq 1..3 /\\ held \\subseteq 1..3 /\\ last \\subseteq 1..3
Init == pool = {1, 2, 3} /\\ held = {} /\\ last = {1, 2, 3}
Next == \\E r \\in SUBSET pool :
          /\\ r # {}
          /\\ held' = r
          /\\ pool' = pool \\ r
          /\\ last' = pool
Within == held \\subseteq last
Safe == ~(pool = {} /\\ held = {3})
====
";

/// A counter set from `Cardinality(r)`, with `r = {}` as its own arm:
/// several subsets give one successor, so generated exceeds distinct.
const CARDINALITY: &str = "---- MODULE Subsets ----
EXTENDS Naturals, FiniteSets
VARIABLES n, picked
TypeOK == n \\in 0..3 /\\ picked \\subseteq 1..3
Init == n = 0 /\\ picked = {}
Next == \\E r \\in SUBSET {1, 2, 3} :
          \\/ r = {} /\\ n' = 0 /\\ picked' = picked
          \\/ r # {} /\\ n' = Cardinality(r) /\\ picked' = r
====
";

/// `SUBSET {}` binds only `{}`.
const EMPTY: &str = "---- MODULE Subsets ----
EXTENDS Naturals
VARIABLES n, picked
TypeOK == n \\in 0..2 /\\ picked \\subseteq 1..3
Init == n = 0 /\\ picked = {}
Next == \\E r \\in SUBSET {} : r = {} /\\ n' = (n + 1) % 3 /\\ picked' = picked \\cup r
====
";

/// A chosen subset united into a set-valued function entry, as in bosco's
/// `Receive`.
const UNION: &str = "---- MODULE Subsets ----
VARIABLES rcvd
TypeOK == rcvd \\in [{0, 1} -> SUBSET {1, 2}]
Init == rcvd = [i \\in {0, 1} |-> {}]
Next == \\E self \\in {0, 1} : \\E r \\in SUBSET {1, 2} :
          /\\ rcvd[self] \\subseteq r
          /\\ rcvd' = [rcvd EXCEPT ![self] = rcvd[self] \\cup r]
====
";

/// A counter that reads `Cardinality(r)` over the subsets of `1..size`.
fn wide(size: usize) -> String {
    format!(
        "---- MODULE Subsets ----
EXTENDS Naturals, FiniteSets
VARIABLE n
TypeOK == n \\in 0..1
Init == n = 0
Next == \\E r \\in SUBSET (1..{size}) : n' = Cardinality(r) % 2
====
"
    )
}

fn write(dir: &Path, module: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Subsets.tla"), module)?;
    std::fs::write(
        dir.join("Subsets.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\n{config}"),
    )
}

fn symbolic(
    dir: &Path,
    trace: Option<PathBuf>,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Subsets.tla"),
        dir.join("Subsets.cfg"),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    request.trace = trace;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's report on the same files, at one worker.
fn core(dir: &Path) -> Result<Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("Subsets.tla"),
        config: Some(dir.join("Subsets.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

fn number(report: &Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

/// Core succeeds and the symbolic route agrees on distinct, generated and
/// depth.
fn agrees_on_success(dir: &Path, label: &str) -> Checked {
    let core = core(dir)?;
    assert_eq!(core["verdict"], "success", "{label}: {core}");
    let (status, row) = symbolic(dir, None)?;
    assert_eq!(status, Status::Success, "{label}: {row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{label}: {key}");
    }
    Ok(())
}

/// Constant, empty and state-dependent `S`, `Cardinality(r)` and `r = {}`
/// in the body, and a subset united into a set-valued variable. In the
/// pool, `Within` fails if a subset with a member already taken out of
/// the pool took a step, and the generated count drops if a valid subset
/// was lost.
#[test]
fn subset_binders_agree_with_core() -> Checked {
    let dir = folder("success")?;
    for (label, module, config) in [
        ("cardinality", CARDINALITY, ""),
        ("empty", EMPTY, ""),
        ("union", UNION, ""),
        ("pool", POOL, "INVARIANT Within\nCHECK_DEADLOCK FALSE\n"),
    ] {
        write(&dir.0, module, config)?;
        agrees_on_success(&dir.0, label)?;
    }
    Ok(())
}

/// Once the pool is empty only `{}` binds, and `r # {}` rules it out: both
/// report the deadlock of the same two-state trace. Core's
/// `statistics.depth` is how deep its search had reached, so the depth is
/// compared with its counterexample's length.
#[test]
fn an_emptied_pool_deadlocks_at_cores_depth() -> Checked {
    let dir = folder("deadlock")?;
    write(&dir.0, POOL, "")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "deadlock", "{core}");
    let (status, row) = symbolic(&dir.0, None)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    let ending = field(&row, "ending")?;
    assert_eq!(ending.get("kind"), Some(&Json::from("deadlock")), "{row:?}");
    let trace = core["counterexample"]["states"]
        .as_array()
        .ok_or("no Core counterexample")?;
    assert_eq!(field(&row, "depth")?, &Json::from(trace.len()), "{core}");
    assert_eq!(trace.len(), 2, "{core}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    Ok(())
}

/// The members of a trace's set value.
fn members(value: &Value) -> Result<Vec<i64>, String> {
    value["set"]
        .as_array()
        .ok_or_else(|| format!("not a set: {value}"))?
        .iter()
        .map(|member| {
            member
                .as_i64()
                .ok_or_else(|| format!("not an integer: {member}"))
        })
        .collect()
}

/// `Safe` fails only after two steps, through `{3}` taken from the pool
/// `{3}`. The trace validates, and each step's chosen subset (`held` in
/// the next state) is a nonempty subset of the pool in its state.
#[test]
fn a_violation_through_a_chosen_subset_replays_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    write(&dir.0, POOL, "INVARIANT Safe\nCHECK_DEADLOCK FALSE\n")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    assert_eq!(core["property"], "Safe", "{core}");
    let trace = dir.0.join("witness.json");
    let (status, row) = symbolic(&dir.0, Some(trace.clone()))?;
    assert_eq!(status, Status::Violation, "{row:?}");
    let depth = field(&row, "depth")?;
    assert_eq!(depth, &number(&core, "depth")?);
    assert_eq!(depth, &Json::from(3_u64));
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    let written: Value = serde_json::from_slice(&std::fs::read(&trace)?)?;
    let path = written["states"].as_array().ok_or("no states")?;
    assert_eq!(path.len(), 3, "{written}");
    for step in path.windows(2) {
        let pool = members(&step[0]["values"]["pool"])?;
        let chosen = members(&step[1]["values"]["held"])?;
        assert!(!chosen.is_empty(), "{written}");
        assert!(
            chosen.iter().all(|member| pool.contains(member)),
            "{chosen:?} is not a subset of {pool:?}: {written}"
        );
    }
    Ok(())
}

/// A pool of 17 that each step takes a subset of.
const WIDE_POOL: &str = "---- MODULE Subsets ----
EXTENDS Naturals
VARIABLE pool
TypeOK == pool \\subseteq 1..17
Init == pool = 1..17
Next == \\E r \\in SUBSET pool : pool' = pool \\ r
====
";

/// More than 16 members refuse by name before all their subsets are
/// formed. Over a state-dependent `S` the symbolic binder refuses; over a
/// constant `S` the export, which makes one action per subset, refuses
/// first at its limit of 65,536 actions. Sixteen constant members are
/// accepted ([`sixteen_members_bind_every_subset`]).
#[test]
fn seventeen_members_refuse_by_name() -> Checked {
    let dir = folder("seventeen")?;
    write(&dir.0, WIDE_POOL, "CHECK_DEADLOCK FALSE\n")?;
    let (status, row) = symbolic(&dir.0, None)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        field(&row, "reason")?,
        &Json::from("binder over SUBSET of more than 16 elements")
    );
    write(&dir.0, &wide(17), "")?;
    let (status, row) = symbolic(&dir.0, None)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    let reason = field(&row, "reason")?.as_str().ok_or("no reason")?;
    assert!(
        reason.contains("next-state action expansion limit"),
        "{reason}"
    );
    Ok(())
}

/// All 65536 subsets of sixteen constant members bind and agree with
/// Core. Slow, so left out of the `ci` nextest profile.
#[test]
fn sixteen_members_bind_every_subset() -> Checked {
    let dir = folder("sixteen")?;
    write(&dir.0, &wide(16), "")?;
    agrees_on_success(&dir.0, "sixteen")
}
