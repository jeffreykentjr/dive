//! A variable the layout invariant omits, bounded by `Init` alone (#2028).
//!
//! The released `EmergencyCall` solution configs give such a variable as
//! `UNION {..}` of constant sets. The expected verdicts and counts are
//! those of the pinned TLC.

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

/// Checks `M` with `s` bounded by `bound` in `Init` and `invariant` over it.
fn run(
    name: &str,
    bound: &str,
    invariant: &str,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-init-only-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("M.tla"),
        format!(
            "---- MODULE M ----\nVARIABLE s, r\nTypeInvariant == r \\in [f : {{0, 1}}]\n\
             Init == TypeInvariant /\\ {bound}\nNext == UNCHANGED <<s, r>>\n\
             Holds == {invariant}\n====\n"
        ),
    )?;
    std::fs::write(
        dir.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Holds\n",
    )?;
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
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

#[test]
fn constant_init_bounds_a_variable_the_layout_omits() -> Checked {
    for (name, bound, states) in [
        ("union", "s = UNION {{1}, {2}}", "2"),
        ("set", "s = {1, 2}", "2"),
        ("member", "s \\in {{1}, {2}}", "4"),
    ] {
        let (status, row) = run(name, bound, "s \\subseteq {1, 2}")?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        assert_eq!(
            count(&row, "distinct").as_deref(),
            Some(states),
            "{name}: {row:?}"
        );
    }
    let (status, row) = run("violated", "s = UNION {{1}, {2}}", "s \\subseteq {1}")?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(
        row.get("verdict").and_then(Json::as_str),
        Some("invariant-violation"),
        "{row:?}"
    );
    Ok(())
}
