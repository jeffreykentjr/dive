//! Models whose type invariant gives no finite layout are checked over a
//! layout inferred from `Init` (#2025, #2026), and a counter's inferred
//! layout grows with the path bound (#2027). The expected verdicts and
//! counts are those of the pinned TLC.

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

/// Checks the module body `body` with the invariants `invariants`.
fn run(
    name: &str,
    body: &str,
    invariants: &str,
    set: impl FnOnce(&mut CheckRequest),
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-inferred-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("M.tla"),
        format!("---- MODULE M ----\nEXTENDS Naturals\n{body}\n====\n"),
    )?;
    std::fs::write(
        dir.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\n"),
    )?;
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    set(&mut request);
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()));
    let _ = std::fs::remove_dir_all(&dir);
    let Outcome::Done(status) = outcome? else {
        return Err("no rows".into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn count(row: &Row, key: &str) -> Option<String> {
    row.get(key)
        .and_then(|value| dive_symbolic::pyjson::dumps(value).ok())
}

fn text<'a>(row: &'a Row, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

const NAT_RANGE: &str = "VARIABLE f\nInit == f = [i \\in {1, 2} |-> 0]\nNext == UNCHANGED f\n\
                         TypeOK == f \\in [{1, 2} -> Nat]";
const TOGGLE: &str = "VARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nSafe == x # 2\n\
                      Bad == x # 1";
const PARTIAL: &str = "VARIABLES d, x\nInit == d = {} /\\ x = 0\n\
                       Next == d' = (IF d = {} THEN {1} ELSE {}) /\\ x' = x\n\
                       TypeInvariant == (d \\in {{1}} \\/ d = {}) /\\ x \\in {0}";
const COUNTER: &str = "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nTypeOK == x \\in Nat";

#[test]
fn an_unusable_type_invariant_is_checked_over_an_inferred_layout() -> Checked {
    for (name, body, invariant, named, states) in [
        ("nat", NAT_RANGE, "TypeOK", false, "1"),
        ("nat-named", NAT_RANGE, "TypeOK", true, "1"),
        ("none", TOGGLE, "Safe", false, "2"),
        ("partial", PARTIAL, "TypeInvariant", false, "2"),
    ] {
        let (status, row) = run(name, body, invariant, |request| {
            request.type_invariant = named.then(|| invariant.to_owned());
        })?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        assert_eq!(
            count(&row, "distinct").as_deref(),
            Some(states),
            "{name}: {row:?}"
        );
        assert_eq!(text(&row, "layout"), Some("inferred"), "{name}: {row:?}");
    }
    let (status, row) = run("violated", TOGGLE, "Bad", |_| {})?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(
        text(&row, "verdict"),
        Some("invariant-violation"),
        "{row:?}"
    );
    Ok(())
}

#[test]
fn a_property_proof_infers_a_layout_its_type_invariant_cannot_give() -> Checked {
    let (status, row) = run("proof", NAT_RANGE, "TypeOK", |request| {
        request.type_invariant = Some("TypeOK".to_owned());
        request.mode = symbolic::Mode::PropertyProof {
            property: "TypeOK".to_owned(),
        };
    })?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "proof"), Some("inductive-safety"), "{row:?}");
    assert_eq!(text(&row, "layout"), Some("inferred"), "{row:?}");
    Ok(())
}

#[test]
fn a_counter_is_bounded_by_the_path() -> Checked {
    for bound in [5, 10, 20] {
        let (status, row) = run(&format!("counter-{bound}"), COUNTER, "TypeOK", |request| {
            request.strategy =
                Strategy::symbolic_path(vec![bound], None, symbolic::PathReceipt::default());
        })?;
        assert_eq!(status, Status::Success, "{bound}: {row:?}");
        assert_eq!(
            text(&row, "verdict"),
            Some("bounded-safe"),
            "{bound}: {row:?}"
        );
    }
    Ok(())
}
