//! Recursive actions whose argument depends on the state, over layouts with a
//! code no state takes, on the models of
//! `conformance/corpus/symbolic-recursive-action`.

use std::path::Path;

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, ProofKey, Status, Strategy};

use crate::symbolic_golden::{self, Checked};

const CORPUS: &str = "symbolic-recursive-action";
const MODELS: &[&str] = &["Unrolled", "Descent", "DescentLow"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

#[test]
fn compiled_search_matches_tlc() -> Checked {
    for (name, expected) in [
        ("Descent", Status::Success),
        ("DescentLow", Status::Violation),
    ] {
        let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
            "../../conformance/corpus/{CORPUS}/specifications/{name}"
        ));
        let mut request = CheckRequest::new(
            folder.join(format!("{name}.tla")),
            folder.join(format!("{name}.cfg")),
            Strategy::compiled(1),
        );
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        assert!(
            matches!(outcome, Outcome::Done(status) if status == expected),
            "{name}: {outcome:?} {rows:?}"
        );
        let row = rows.pop().ok_or("no row")?;
        let golden = symbolic_golden::golden(CORPUS, name)?;
        assert_eq!(
            row.get("depth"),
            golden["counts"]["depth"].as_u64().map(Json::from).as_ref(),
            "{name}: {row:?}"
        );
    }
    Ok(())
}

/// The base case is met from `x = 1` and `x = 2` and never from the reached
/// state `x = 0`.
#[test]
fn a_recursion_endless_from_one_reached_state_is_refused() -> Checked {
    let (_, status, row) = symbolic_golden::inline(
        "recursive-action-endless",
        r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
RECURSIVE Reset(_)
Reset(k) == IF k = 1 THEN x' = 1 ELSE Reset(k - 1)
Init == x = 2
Next == Reset(x) \/ (x > 0 /\ x' = x - 1)
TypeInvariant == x \in 0..2
====
",
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n",
    )?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        row.get("reason").and_then(Json::as_str),
        Some("RECURSIVE operator Reset does not end within the depth limit")
    );
    Ok(())
}
