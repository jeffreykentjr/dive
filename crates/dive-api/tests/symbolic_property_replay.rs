//! A property proof's counterexample replays: where another configured check
//! fails earlier on the same behavior, the proof reports that failure, as
//! `dive check` does, instead of refusing (#2160, #2237).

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
fn an_earlier_failing_invariant_is_reported() -> Checked {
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
    assert_eq!(row.get("depth"), Some(&Json::from(2_u64)), "{row:?}");
    Ok(())
}
