//! `--property-proof NAME` and the other configured invariants (#1844).
//!
//! The set proved for `NAME` holds `Init` and every successor of its
//! admitted states, so it holds every state Core checks. Each other
//! configured invariant it implies is proved; one it does not imply, or
//! whose reading refuses, is unchecked, and the run is unsupported instead
//! of reporting `inductive-safety`.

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
        "dive-property-others-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// A counter over `0..3` stepping by `next`, with `extra` definitions.
fn module(next: &str, extra: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nTypeInvariant == x \\in 0..3\n\
         Init == x = 0\nNext == {next}\nSafe == x \\in 0..3\n{extra}\n====\n"
    )
}

const AROUND: &str = r"x' = (x + 1) % 4";
const TOGGLE: &str = r"x' = (IF x = 0 THEN 1 ELSE 0)";

fn write(dir: &Path, module: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("M.tla"), module)?;
    std::fs::write(dir.join("M.cfg"), config)
}

fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("M.tla"),
        config: Some(dir.join("M.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn proof(dir: &Path, property: &str) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeInvariant".to_owned());
    request.mode = symbolic::Mode::PropertyProof {
        property: property.to_owned(),
    };
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn text<'a>(row: &'a Row, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

fn names(row: &Row, key: &str) -> Vec<String> {
    match row.get(key) {
        Some(Json::Array(items)) => items
            .iter()
            .filter_map(|item| match item {
                Json::Str(name) => Some(name.clone()),
                other => other.get("name").and_then(Json::as_str).map(str::to_owned),
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The issue's repro: `Small` fails at depth 3, where Core stops; the proof
/// of `Safe` names it unchecked.
#[test]
fn an_invariant_core_finds_violated_is_unchecked() -> Checked {
    let dir = folder("repro")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Small\nINVARIANT Safe\n";
    write(&dir.0, &module(AROUND, "Small == x < 2"), cfg)?;
    let found = core(&dir.0)?;
    assert_eq!(found["verdict"], "invariant-violation", "{found}");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "proof"), Some("inconclusive"), "{row:?}");
    assert_eq!(names(&row, "implied_invariants"), ["TypeInvariant"]);
    assert_eq!(names(&row, "unchecked_invariants"), ["Small"]);
    assert_eq!(
        text(&row, "reason"),
        Some("invariant Small not proved: not implied by the proved set of Safe")
    );
    Ok(())
}

/// Every invariant holds and the proved set implies each: the proof is a
/// success, as Core's search is.
#[test]
fn every_implied_invariant_keeps_the_proof() -> Checked {
    let dir = folder("all-hold")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Small\nINVARIANT Safe\n";
    write(&dir.0, &module(AROUND, "Small == x < 4"), cfg)?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "proof"), Some("inductive-safety"));
    assert_eq!(
        names(&row, "implied_invariants"),
        ["TypeInvariant", "Small"]
    );
    assert!(names(&row, "unchecked_invariants").is_empty(), "{row:?}");
    assert_eq!(row.get("reason"), None);
    Ok(())
}

/// The check is conservative: `Small` holds on every state Core reaches,
/// but the set proved for `Safe` is every state of the layout, so `Small`
/// is unchecked rather than proved.
#[test]
fn an_invariant_the_proved_set_does_not_imply_is_unchecked() -> Checked {
    let dir = folder("coarse")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Small\nINVARIANT Safe\n";
    write(&dir.0, &module(TOGGLE, "Small == x < 2"), cfg)?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(names(&row, "unchecked_invariants"), ["Small"]);
    // Proving `Small` itself decides it.
    let (status, row) = proof(&dir.0, "Small")?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(names(&row, "implied_invariants"), ["TypeInvariant", "Safe"]);
    Ok(())
}

/// A partial operator that can fail on the proved set leaves the invariant
/// unchecked with its reason, though Core never reaches `x = 2`.
#[test]
fn an_invariant_whose_reading_refuses_is_unchecked() -> Checked {
    let dir = folder("partial")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Odd\nINVARIANT Safe\n";
    write(&dir.0, &module(TOGGLE, r"Odd == 6 % (2 - x) # 5"), cfg)?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(names(&row, "unchecked_invariants"), ["Odd"]);
    assert_eq!(
        text(&row, "reason"),
        Some("invariant Odd not proved: modulus must be a positive integer")
    );
    Ok(())
}

/// `Cons` admits `x \in 0..1`. Core reads the invariants of `x = 2`, the
/// successor it excludes, so `Two` fails there; the set proved for `Low`
/// holds that successor and names `Two` unchecked. `Three` holds on it.
#[test]
fn an_invariant_failing_on_an_excluded_successor_is_unchecked() -> Checked {
    let dir = folder("constraint")?;
    let extra = "Low == x < 3\nTwo == x # 2\nThree == x # 3\nCons == x < 2";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Low\n\
               INVARIANT Three\nINVARIANT Two\nCONSTRAINT Cons\n";
    write(&dir.0, &module(AROUND, extra), cfg)?;
    let found = core(&dir.0)?;
    assert_eq!(found["verdict"], "invariant-violation", "{found}");
    let (status, row) = proof(&dir.0, "Low")?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        names(&row, "implied_invariants"),
        ["TypeInvariant", "Three"]
    );
    assert_eq!(names(&row, "unchecked_invariants"), ["Two"]);
    // Without `Two`, Core succeeds and the proof does too.
    let cfg = cfg.replace("INVARIANT Two\n", "");
    write(&dir.0, &module(AROUND, extra), &cfg)?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Low")?;
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}
