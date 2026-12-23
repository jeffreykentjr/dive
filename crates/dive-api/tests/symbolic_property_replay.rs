//! A property proof replays its counterexample against the property it
//! proves: another configured check that fails earlier on the same behavior
//! does not turn the violation into a refusal (#2160).

use dive_api::symbolic::{self, CheckRequest, Mode, Outcome, ProofKey, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

const MODULE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
TypeInvariant == x \in 0..3
Small == x < 1
Safe == x < 2
====
";

/// `Safe` fails at its third state and `Small` at the second.
#[test]
fn an_earlier_failing_invariant_does_not_hide_the_violation() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-property-replay-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Model.tla"), MODULE)?;
    std::fs::write(
        dir.join("Model.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Small\nINVARIANT Safe\n\
         CHECK_DEADLOCK FALSE\n",
    )?;
    let mut request = CheckRequest::new(
        dir.join("Model.tla"),
        dir.join("Model.cfg"),
        Strategy::Symbolic,
    );
    request.mode = Mode::PropertyProof {
        property: "Safe".to_owned(),
    };
    request.proof_key = ProofKey::None;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()));
    let _ = std::fs::remove_dir_all(&dir);
    let row = rows.pop().ok_or("no row")?;
    assert_eq!(outcome?, Outcome::Done(Status::Violation), "{row:?}");
    assert_eq!(
        row.get("trace_validated"),
        Some(&Json::Bool(true)),
        "{row:?}"
    );
    assert_eq!(row.get("depth"), Some(&Json::from(3_u64)), "{row:?}");
    Ok(())
}
