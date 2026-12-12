//! Membership in function sets drawn from `Nat` and `Int` on the symbolic
//! routes (#1737).
//!
//! `TypeOK == contents \in [Jug -> Nat]` (`APDieHarder`) and `counter \in
//! [Node -> [Node -> Nat]]` (`APCRDT`) name infinite sets that no engine
//! enumerates. The symbolic engines decide such a membership point by point:
//! the function's domain must equal the set's, and each value must be a
//! natural, a member of a filter of `Nat` (`{n \in Nat : n > 0}`), or in turn
//! a member of the nested function set. A value outside `Nat` makes the
//! membership false, as in Core. Core refuses a filter of `Nat` as the
//! codomain in an invariant, so only the `ASSUME` uses one here. Any other
//! infinite codomain, and a value that is not a function where a function
//! set expects one, is refused by name. The Python engine
//! (`scripts/symbolic/engine.py`) decides them the same way.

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

/// Jugs filled to a capacity and emptied; `Spill` drives one below zero.
const ROOT: &str = "---- MODULE Jugs ----
EXTENDS Naturals
VARIABLE contents
Jug == {\"small\", \"big\"}
Cap == [j \\in Jug |-> IF j = \"small\" THEN 3 ELSE 5]
ASSUME Cap \\in [Jug -> {n \\in Nat : n > 0}]
TypeOK == contents \\in [Jug -> (0 - 1)..5]
Init == contents = [j \\in Jug |-> 0]
Fill == \\E j \\in Jug : contents[j] < Cap[j] /\\ contents' = [contents EXCEPT ![j] = Cap[j]]
Empty == \\E j \\in Jug : contents[j] > 0 /\\ contents' = [contents EXCEPT ![j] = 0]
Next == Fill \\/ Empty
Spill == \\E j \\in Jug : contents[j] = 0 /\\ contents' = [contents EXCEPT ![j] = 0 - 1]
SpillNext == Next \\/ Spill
NatOK == contents \\in [Jug -> Nat]
NotNat == contents \\notin [Jug -> Nat] => \\E j \\in Jug : contents[j] < 0
Nested == [j \\in Jug |-> contents] \\in [Jug -> [Jug -> Nat]]
Domain == ~([j \\in {\"small\"} |-> contents[j]] \\in [Jug -> Nat])
====
";

const HOLDS: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK NatOK NotNat Nested Domain\n";

fn folder(name: &str, source: &str, config: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-nat-function-sets-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let folder = Directory(path);
    std::fs::write(folder.0.join("Jugs.tla"), source)?;
    std::fs::write(folder.0.join("Jugs.cfg"), config)?;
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

fn text(row: &Row, key: &str) -> String {
    row.get(key)
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

#[test]
fn natural_function_sets_agree_with_core() -> Checked {
    let dir = folder("holds", ROOT, HOLDS)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    Ok(())
}

/// A value below zero is no natural: the membership is false, not an
/// error, in Core and in the symbolic engines.
#[test]
fn a_negative_value_falsifies_the_membership_at_cores_depth() -> Checked {
    let dir = folder(
        "violation",
        ROOT,
        "INIT Init\nNEXT SpillNext\nINVARIANT TypeOK NotNat NatOK\n",
    )?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}

/// Other infinite codomains, and a value that is not a function, are
/// refused by name.
#[test]
fn other_codomains_and_non_functions_are_refused() -> Checked {
    for (name, invariant, reason) in [
        (
            "strings",
            "Strings == contents \\in [Jug -> STRING]",
            "String",
        ),
        (
            "subsets",
            "Subsets == [j \\in Jug |-> {contents[j]}] \\in [Jug -> SUBSET Nat]",
            "NaturalsNat",
        ),
        (
            "scalar",
            "Scalar == contents[\"small\"] \\in [Jug -> Nat]",
            "function-set element kind",
        ),
        (
            "nested",
            "Inner == contents \\in [Jug -> [Jug -> Nat]]",
            "function-set element kind",
        ),
    ] {
        let source = ROOT.replace("====", &format!("{invariant}\n===="));
        let label = invariant.split(' ').next().unwrap_or_default();
        let dir = folder(
            name,
            &source,
            &format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {label}\n"),
        )?;
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        assert!(text(&row, "reason").contains(reason), "{name}: {row:?}");
    }
    Ok(())
}
