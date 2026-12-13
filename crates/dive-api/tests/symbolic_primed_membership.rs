//! `x' \in S` in an action on the symbolic route (#1583).
//!
//! The witness walk binds a primed variable not yet assigned to each member
//! of `S`, as TLC's `getNextStates` enumerates it, so the counts, depths and
//! replayed counterexamples agree with Core's on the same files and with the
//! `\E p \in S : x' = p` form. The Python engine binds it the same way;
//! the probe ladder's `FIX1807` slice compares the two engines' streams.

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

/// `next` as the action of a two-variable ring, with the invariants the
/// configurations name.
fn module(next: &str) -> String {
    format!(
        "---- MODULE Ring ----
EXTENDS Naturals
CONSTANTS Peers
VARIABLES owner, count
TypeOK == owner \\in Peers /\\ count \\in 0..2
Init == owner \\in Peers /\\ count = 0
Next == {next}
Small == count < 2
====
"
    )
}

const CONFIG: &str = "CONSTANT Peers = {\"p1\", \"p2\", \"p3\"}\n\
                      INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-primed-membership-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// Writes `Ring.tla` with `next` and `Ring.cfg` with `config` into `dir`.
fn write(dir: &Path, next: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Ring.tla"), module(next))?;
    std::fs::write(dir.join("Ring.cfg"), config)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Ring.tla"),
        dir.join("Ring.cfg"),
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
        file: dir.join("Ring.tla"),
        config: Some(dir.join("Ring.cfg")),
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

/// Each action, with `x' \in S` over a constant set, a state-dependent set,
/// an empty set and as a guard after an assignment, against the `\E` form.
const ACTIONS: &[(&str, &str)] = &[
    (
        "owner' \\in Peers /\\ count' = (count + 1) % 3",
        "\\E p \\in Peers : owner' = p /\\ count' = (count + 1) % 3",
    ),
    (
        "owner' \\in {owner, \"p1\"} /\\ count' = (count + 1) % 3",
        "\\E p \\in {owner, \"p1\"} : owner' = p /\\ count' = (count + 1) % 3",
    ),
    (
        "\\/ count < 2 /\\ owner' \\in Peers /\\ count' \\in {count + 1}
        \\/ count = 2 /\\ owner' \\in {owner} /\\ count' \\in {}
        \\/ count = 2 /\\ UNCHANGED <<owner, count>>",
        "\\/ count < 2 /\\ \\E p \\in Peers : owner' = p /\\ count' = (count + 1) % 3
        \\/ count = 2 /\\ UNCHANGED <<owner, count>>",
    ),
    (
        "owner' = owner /\\ owner' \\in Peers /\\ count' = (count + 1) % 3",
        "owner' = owner /\\ count' = (count + 1) % 3",
    ),
];

#[test]
fn primed_membership_binds_like_the_existential_form() -> Checked {
    let dir = folder("success")?;
    for &(membership, existential) in ACTIONS {
        write(&dir.0, membership, CONFIG)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{membership}: {core}");
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Success, "{membership}: {row:?}");
        for key in ["distinct", "generated"] {
            assert_eq!(
                field(&row, key)?,
                &number(&core, key)?,
                "{membership}: {key}"
            );
        }
        write(&dir.0, existential, CONFIG)?;
        let (status, same) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Success, "{existential}: {same:?}");
        for key in ["distinct", "depth"] {
            assert_eq!(field(&row, key)?, field(&same, key)?, "{membership}: {key}");
        }
    }
    Ok(())
}

#[test]
fn primed_membership_violations_replay_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    let config = CONFIG.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Small");
    write(&dir.0, ACTIONS[0].0, &config)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "verdict")?, &Json::from("invariant-violation"));
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}

/// TLC enumerates `x' \in S` as it enumerates `x \in S` in `Init`, so a
/// lazy set whose enumeration may repeat a member is refused as there. The
/// evaluator refuses an infinite set.
#[test]
fn unprovable_primed_membership_is_refused_by_name() -> Checked {
    let dir = folder("refused")?;
    for (next, reason) in [
        (
            "owner' \\in Peers \\ {owner} /\\ count' = (count + 1) % 3",
            "Next membership may enumerate duplicate witnesses in a lazy set",
        ),
        (
            "owner' \\in Peers /\\ count' \\in Nat",
            "IR standard operator NaturalsNat",
        ),
    ] {
        write(&dir.0, next, CONFIG)?;
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Unsupported, "{next}: {row:?}");
        assert_eq!(field(&row, "reason")?, &Json::from(reason), "{next}");
    }
    Ok(())
}
