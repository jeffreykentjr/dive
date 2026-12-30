//! `--property-proof NAME` and the other configured invariants (#1844).
//!
//! The set proved for `NAME` holds `Init` and every successor of its
//! admitted states, so it holds every state Core checks. Each other
//! configured invariant it implies is proved; one it does not imply, or
//! whose reading refuses, is unchecked, and the run is unsupported instead
//! of reporting `inductive-safety`. With deadlock checking on, a state of
//! the set that satisfies the constraint and enables no action is a
//! deadlock when a behavior reaches it (#1873, #2029).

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
    check(&request)
}

fn check(request: &CheckRequest) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| rows.push(row.clone()))?;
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

/// The violation of the proved property gives way to whatever Core finds
/// first: another invariant, a deadlock or an evaluation error (#2237).
#[test]
fn a_violated_property_reports_what_core_finds_first() -> Checked {
    for (name, next, extra, cfg) in [
        (
            "earlier-invariant",
            AROUND,
            "Low == x < 1\nHigh == x < 2",
            "INVARIANT Low\nINVARIANT High\n",
        ),
        (
            "earlier-deadlock",
            r"x < 1 /\ x' = x + 1",
            "High == x < 1",
            "INVARIANT High\n",
        ),
        (
            "earlier-error",
            r"x < 3 /\ x' = x + 1",
            "Odd == 6 % (1 - x) # 5\nHigh == x < 2",
            "INVARIANT Odd\nINVARIANT High\n",
        ),
        ("the-property", AROUND, "High == x < 2", "INVARIANT High\n"),
    ] {
        let dir = folder(name)?;
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n{cfg}");
        write(&dir.0, &module(next, extra), &cfg)?;
        let found = core(&dir.0)?;
        let (status, row) = proof(&dir.0, "High")?;
        assert_eq!(status, Status::Violation, "{name}: {row:?}");
        assert_eq!(
            text(&row, "verdict"),
            found["verdict"].as_str(),
            "{name}: {found}"
        );
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::from(true)),
            "{name}: {row:?}"
        );
        let length = found["counterexample"]["trace"]["states"]
            .as_array()
            .map(Vec::len);
        assert!(length.is_some(), "{name}: {found}");
        assert_eq!(
            row.get("depth"),
            length.map(Json::from).as_ref(),
            "{name}: {row:?}"
        );
    }
    Ok(())
}

/// The property proof checks all labelings (D-075). With a second
/// invariant configured it asks Core which failure comes first. That
/// search must retain the labeling where IA fails too.
#[test]
fn the_first_failure_of_a_property_proof_keeps_asymmetric_states() -> Checked {
    use dive_api::symbolic::{ExitStatus, Mode, Replay};

    const PAIR: &str = "symbolic-proof-symmetry/specifications/Asymmetric";
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let golden = |cfg: &str| -> Result<serde_json::Value, Box<dyn std::error::Error>> {
        let file = root.join(format!(
            "golden/tlc-2026.10.06.014338/{PAIR}/{cfg}.cfg.json"
        ));
        let report: serde_json::Value = serde_json::from_slice(&std::fs::read(file)?)?;
        Ok(report["result"].clone())
    };
    let full = golden("Unreduced")?;
    assert_eq!(full["verdict"], "safety-violation");
    assert_eq!(golden("Reduced")?["verdict"], "success");
    let dir = root.join("corpus").join(PAIR);
    let module = dir.join("Asymmetric.tla");
    for cfg in ["Reduced", "Unreduced"] {
        let config = dir.join(format!("{cfg}.cfg"));
        let mut request = CheckRequest::new(module.clone(), config.clone(), Strategy::Symbolic);
        request.proof_key = ProofKey::None;
        request.type_invariant = Some("TypeOK".into());
        if cfg == "Reduced" {
            let (status, row) = check(&request)?;
            assert_eq!(status, Status::Unsupported);
            assert_eq!(
                text(&row, "reason"),
                Some("asymmetric Init, constraint or invariant")
            );
        }
        request.mode = Mode::PropertyProof {
            property: "IA".into(),
        };
        let (status, row) = check(&request)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        if cfg == "Reduced" {
            assert_eq!(names(&row, "not_applied"), ["SYMMETRY"]);
        } else {
            assert!(row.get("not_applied").is_none());
        }
        let mut exit = ExitStatus::default();
        exit.observe(&row);
        assert_eq!(
            exit.code(status, dive_api::ExitConvention::Tlc),
            full["exit_code"]
        );
        let result: serde_json::Value = serde_json::from_str(&row.dumps()?)?;
        assert_eq!(result["ending"]["name"], full["violated_property"]);
        assert_eq!(result["depth"], full["trace"]["length"]);
        assert_eq!(result["trace_validated"], true);
        let revision = request.revisions.first().ok_or("missing proof revision")?;
        symbolic::validate_trace(
            revision,
            row.get("trace").ok_or("no trace")?,
            Replay::Default,
        )?;

        request.compat_tlc = true;
        let (status, row) = check(&request)?;
        assert_eq!(status, Status::Unsupported);
        assert_eq!(
            text(&row, "reason"),
            Some("CHOOSE over names in TLC's intern order")
        );
    }
    Ok(())
}

/// Naming the distinguished counter directly also lets the TLC profile
/// check the violation. Depending on the name, the reduced TLC run can
/// either find the violation or miss it.
#[test]
fn both_profiles_replay_the_counterexample_with_a_named_counter() -> Checked {
    let base = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-proof-symmetry/specifications/Asymmetric");
    let source = std::fs::read_to_string(base.join("Asymmetric.tla"))?
        .replace("MODULE Asymmetric", "MODULE M")
        .replace("CONSTANT P", "CONSTANTS P, Focus")
        .replace(r"(CHOOSE x \in P : TRUE)", "Focus");
    let cfg = std::fs::read_to_string(base.join("Reduced.cfg"))?;
    let dir = folder("named-counter")?;
    for focus in ["p1", "p2"] {
        write(&dir.0, &source, &format!("{cfg}CONSTANT Focus = {focus}\n"))?;
        for compat_tlc in [false, true] {
            let mut request =
                CheckRequest::new(dir.0.join("M.tla"), dir.0.join("M.cfg"), Strategy::Symbolic);
            request.compat_tlc = compat_tlc;
            request.proof_key = ProofKey::None;
            request.type_invariant = Some("TypeOK".into());
            request.mode = symbolic::Mode::PropertyProof {
                property: "IA".into(),
            };
            let (status, row) = check(&request)?;
            assert_eq!(status, Status::Violation, "{focus}: {row:?}");
            assert_eq!(names(&row, "not_applied"), ["SYMMETRY"]);
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            assert_eq!(row.get("depth"), Some(&Json::from(2_usize)));
            assert_eq!(
                row.get("ending").and_then(|e| e.get("name")),
                Some(&Json::from("IA"))
            );
        }
    }
    Ok(())
}

/// The declaration changes between revisions. Only the proof that sees
/// it should list it, alongside the existing ALIAS notice.
#[test]
fn a_property_proof_reports_symmetry_per_revision() -> Checked {
    let dir = folder("unreduced")?;
    let base = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-proof-symmetry/specifications/Asymmetric");
    let source = std::fs::read_to_string(base.join("Asymmetric.tla"))?
        .replace("MODULE Asymmetric", "MODULE M")
        .replace("====", "Shown == [counters |-> f]\n====");
    let cfg =
        std::fs::read_to_string(base.join("Unreduced.cfg"))?.replace("INVARIANT IA", "ALIAS Shown");
    write(&dir.0, &source, &cfg)?;
    let second = dir.0.join("Second.cfg");
    std::fs::write(&second, format!("{cfg}SYMMETRY Sym\n"))?;
    let module = dir.0.join("M.tla");
    let mut request = CheckRequest::new(module.clone(), dir.0.join("M.cfg"), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".into());
    request.mode = symbolic::Mode::PropertyProof {
        property: "TypeOK".into(),
    };
    request
        .revisions
        .push(symbolic::Revision::new(module, second));
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    assert_eq!(outcome, Outcome::Done(Status::Success), "{rows:?}");
    let [first, second] = rows.as_slice() else {
        return Err("missing proof revision".into());
    };
    assert_eq!(names(first, "not_applied"), ["ALIAS"]);
    assert_eq!(names(second, "not_applied"), ["ALIAS", "SYMMETRY"]);
    Ok(())
}

const STOPS: &str = r"x < 2 /\ x' = x + 1";

/// #1873, #2029: Core finds `x = 2` deadlocked, and so does the proof; with
/// `CHECK_DEADLOCK FALSE` the proof succeeds as Core does.
#[test]
fn a_reachable_deadlock_is_reported() -> Checked {
    let dir = folder("deadlock")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\n";
    write(&dir.0, &module(STOPS, ""), cfg)?;
    let found = core(&dir.0)?;
    assert_eq!(found["verdict"], "deadlock", "{found}");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(text(&row, "verdict"), Some("deadlock"), "{row:?}");
    assert_eq!(text(&row, "deadlock"), Some("reachable"), "{row:?}");
    assert_eq!(row.get("depth"), Some(&Json::from(3_usize)), "{row:?}");
    assert_eq!(
        row.get("trace_validated"),
        Some(&Json::from(true)),
        "{row:?}"
    );
    assert!(names(&row, "unchecked_invariants").is_empty(), "{row:?}");
    let off = format!("{cfg}CHECK_DEADLOCK FALSE\n");
    write(&dir.0, &module(STOPS, ""), &off)?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "deadlock"), Some("disabled"), "{row:?}");
    Ok(())
}

/// A model where every state enables an action proves deadlock freedom.
#[test]
fn deadlock_freedom_is_proved_on_the_set() -> Checked {
    let dir = folder("no-deadlock")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\n";
    write(&dir.0, &module(AROUND, ""), cfg)?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "deadlock"), Some("proved"), "{row:?}");
    Ok(())
}

/// Only states inside `CONSTRAINT` can deadlock: `x = 2` and `x = 3` enable
/// no action but `Cons` excludes them, so Core succeeds and the proof
/// proves deadlock freedom.
#[test]
fn a_state_outside_the_constraint_does_not_deadlock() -> Checked {
    let dir = folder("deadlock-constraint")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\nCONSTRAINT Cons\n";
    write(&dir.0, &module(STOPS, "Cons == x < 2"), cfg)?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "deadlock"), Some("proved"), "{row:?}");
    Ok(())
}

/// `x = 3` enables no action and the set proved for `Safe` holds it, but no
/// behavior reaches it, so there is no deadlock.
#[test]
fn an_unreachable_stuck_state_in_the_proved_set_is_no_deadlock() -> Checked {
    let dir = folder("deadlock-coarse")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\nINVARIANT Low\n";
    write(
        &dir.0,
        &module(r"x < 3 /\ x' = (x + 1) % 3", "Low == x < 3"),
        cfg,
    )?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Safe")?;
    // `Low` is not implied by the set proved for `Safe`; deadlock is decided.
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(names(&row, "unchecked_invariants"), ["Low"]);
    assert_eq!(text(&row, "deadlock"), Some("proved"), "{row:?}");
    let (status, row) = proof(&dir.0, "Low")?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "deadlock"), Some("proved"), "{row:?}");
    Ok(())
}

/// An invariant whose value TLA+ leaves open on the proved set is not
/// implied by it: `[a |-> x] = <<x>>` holds if `"a" = 1` (D-062), so a
/// proof may not read the differing domains as FALSE. Core stops with
/// `unspecified-value`.
#[test]
fn an_invariant_over_an_open_domain_comparison_is_unchecked() -> Checked {
    let dir = folder("open-domain")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Rec\nINVARIANT Safe\n";
    write(&dir.0, &module(AROUND, "Rec == ~([a |-> x] = <<x>>)"), cfg)?;
    let found = core(&dir.0)?;
    assert_eq!(found["verdict"], "evaluation-error", "{found}");
    assert!(
        found["message"]
            .as_str()
            .is_some_and(|m| m.contains("unspecified-value: ")),
        "{found}"
    );
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_ne!(status, Status::Success, "{row:?}");
    assert!(
        !names(&row, "implied_invariants").contains(&"Rec".to_owned()),
        "{row:?}"
    );
    Ok(())
}

/// `D` fails at `x = 2`, which the constraint excludes from `Next`, and
/// `Next` reads it first. TLC reports the evaluation error there for the
/// invariant, so the retained guard must not count it as implied.
const GUARDS: &str = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\n\
    TypeInvariant == x \\in 0..3\ntab == [i \\in {0, 1} |-> 0]\nD == tab[x] # 1\n\
    E == D /\\ x >= 0\nF == x < 2 => D\nSafe == x # 3\nCon == x < 2\nInit == x = 0\n\
    Next == x < 2 /\\ D /\\ x' = x + 1\n====\n";

fn guards(invariant: &str, constraint: &str) -> String {
    format!(
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\n\
         INVARIANT {invariant}\n{constraint}CHECK_DEADLOCK FALSE\n"
    )
}

#[test]
fn a_guard_that_fails_on_an_excluded_state_is_unchecked() -> Checked {
    for (name, invariant) in [("excluded", "D"), ("excluded-nested", "E")] {
        let dir = folder(name)?;
        write(&dir.0, GUARDS, &guards(invariant, "CONSTRAINT Con\n"))?;
        let (status, row) = proof(&dir.0, "Safe")?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(
            names(&row, "implied_invariants"),
            ["TypeInvariant"],
            "{row:?}"
        );
        assert_eq!(names(&row, "unchecked_invariants"), [invariant]);
    }
    Ok(())
}

/// The invariant reads `D` only where it cannot fail, and `Next` does not
/// read it.
#[test]
fn a_guarded_invariant_is_implied() -> Checked {
    let dir = folder("guarded")?;
    let unread = GUARDS.replace("x < 2 /\\ D /\\ x' = x + 1", "x < 2 /\\ x' = x + 1");
    write(&dir.0, &unread, &guards("F", ""))?;
    assert_eq!(core(&dir.0)?["verdict"], "success");
    let (status, row) = proof(&dir.0, "Safe")?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(names(&row, "implied_invariants"), ["TypeInvariant", "F"]);
    Ok(())
}

/// `Next` reads `D` as an action, exploring both disjuncts; an invariant
/// reads it as an expression, where the first one short-circuits.
#[test]
fn an_invariant_short_circuits_a_guard_that_next_read_first() -> Checked {
    for (name, definitions, invariant) in [
        ("notin", r"D == x \notin DOMAIN tab \/ tab[x] = 0", "D"),
        ("above", r"D == x > 1 \/ tab[x] = 0", "D"),
        (
            "through",
            "D == x > 1 \\/ tab[x] = 0\nE == D /\\ x >= 0",
            "E",
        ),
    ] {
        let dir = folder(name)?;
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nTypeInvariant == x \\in 0..3\n\
             tab == [i \\in {{0, 1}} |-> 0]\nSafe == x # 3\nCon == x < 2\n{definitions}\n\
             Init == x = 0\nNext == x < 2 /\\ D /\\ x' = x + 1\n====\n"
        );
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\n\
             INVARIANT {invariant}\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n"
        );
        write(&dir.0, &module, &cfg)?;
        let (status, row) = proof(&dir.0, "Safe")?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        assert_eq!(
            names(&row, "implied_invariants"),
            ["TypeInvariant", invariant]
        );
    }
    Ok(())
}

/// The failing states of a definition are those its reader looks at, whoever
/// read it first: a bound around it, and a constraint that short-circuits,
/// keep them out.
#[test]
fn a_reader_meets_a_partial_operator_only_where_it_reads() -> Checked {
    for (name, definitions, invariant, constraint) in [
        ("bounded", "D == tab[x] # 1\nF == x < 2 => D", "F", "Con"),
        ("constraint", r"D == x > 1 \/ tab[x] = 0", "D", "D"),
        (
            "constraint-through",
            "D == x > 1 \\/ tab[x] = 0\nE == D /\\ x >= 0",
            "E",
            "D",
        ),
    ] {
        let dir = folder(&format!("reader-{name}"))?;
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nTypeInvariant == x \\in 0..3\n\
             tab == [i \\in {{0, 1}} |-> 0]\nSafe == x # 3\nCon == x < 2\n{definitions}\n\
             Init == x = 0\nNext == x < 2 /\\ D /\\ x' = x + 1\n====\n"
        );
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\n\
             INVARIANT {invariant}\nCONSTRAINT {constraint}\nCHECK_DEADLOCK FALSE\n"
        );
        write(&dir.0, &module, &cfg)?;
        let (status, row) = proof(&dir.0, "Safe")?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        assert_eq!(
            names(&row, "implied_invariants"),
            ["TypeInvariant", invariant]
        );
    }
    Ok(())
}

/// #2225: an invariant the proof leaves unchecked fails or errors before the
/// deadlock, or on a shorter behavior. Core's verdict and exit status are
/// reported, with a validated trace.
#[test]
fn an_unproved_invariant_that_fails_first_wins_over_the_deadlock() -> Checked {
    const FORK: &str = r"(x < 2 /\ x' = x + 1) \/ (x = 0 /\ x' = 3)";
    for (name, next, extra, verdict, depth, status) in [
        (
            "fails",
            STOPS,
            "Other == x < 1",
            "invariant-violation",
            2_usize,
            12,
        ),
        (
            "last",
            STOPS,
            "Other == x < 2",
            "invariant-violation",
            3,
            12,
        ),
        (
            "branch",
            FORK,
            "Other == x # 3",
            "invariant-violation",
            2,
            12,
        ),
        (
            "errors",
            STOPS,
            "Other == (x = 1) => (1 \\div 0 = 0)",
            "evaluation-error",
            2,
            76,
        ),
    ] {
        let dir = folder(name)?;
        let body = module(next, extra);
        let cfg =
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\nINVARIANT Other\n";
        write(&dir.0, &body, cfg)?;
        let found = core(&dir.0)?;
        assert_eq!(found["verdict"], verdict, "{name}: {found}");
        let (ended, row) = proof(&dir.0, "Safe")?;
        assert_eq!(ended, Status::Violation, "{name}: {row:?}");
        assert_eq!(text(&row, "verdict"), Some(verdict), "{name}: {row:?}");
        assert_eq!(text(&row, "witness_strategy"), Some("core"), "{name}");
        assert_eq!(
            row.get("depth"),
            Some(&Json::from(depth)),
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::from(true)),
            "{name}: {row:?}"
        );
        let mut exit = symbolic::ExitStatus::default();
        exit.observe(&row);
        assert_eq!(
            exit.code(ended, dive_api::ExitConvention::Tlc),
            status,
            "{name}: {row:?}"
        );
    }
    Ok(())
}

/// Core needs far longer than the time limit to reach the violation the proof
/// finds, so the proof reports its own validated one.
#[test]
fn a_time_stop_in_the_core_search_keeps_the_validated_violation() -> Checked {
    let dir = folder("core-stopped")?;
    let module = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE s\n\
        TypeInvariant == s \\in [1..28 -> BOOLEAN]\n\
        Init == s = [i \\in 1..28 |-> FALSE]\n\
        Next == \\E i \\in 1..28 : s' = [s EXCEPT ![i] = TRUE]\n\
        Safe == \\E i \\in 1..28 : ~s[i]\n====\n";
    write(
        &dir.0,
        module,
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\n",
    )?;
    let mut request =
        CheckRequest::new(dir.0.join("M.tla"), dir.0.join("M.cfg"), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeInvariant".to_owned());
    request.mode = symbolic::Mode::PropertyProof {
        property: "Safe".to_owned(),
    };
    request.budget.time_limit = Some(std::time::Duration::from_secs(20));
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let row = rows.pop().ok_or("no row")?;
    assert_eq!(outcome, Outcome::Done(Status::Violation), "{row:?}");
    assert_eq!(
        text(&row, "verdict"),
        Some("invariant-violation"),
        "{row:?}"
    );
    assert_eq!(
        row.get("trace_validated"),
        Some(&Json::from(true)),
        "{row:?}"
    );
    assert!(row.get("core_search_stopped").is_some(), "{row:?}");
    assert!(row.get("witness_strategy").is_none(), "{row:?}");
    Ok(())
}
