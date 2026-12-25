//! A reachable state that breaks the invariant which gives the layout is a
//! violation with a replayable trace, not a refusal (#2024). Each depth is
//! the pinned TLC's trace length.

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

/// `(name, module body, states of TLC's trace)`. Each configuration checks
/// `TypeInvariant`.
const CASES: [(&str, &str, u64); 5] = [
    (
        "counter",
        "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nTypeInvariant == x \\in 0..2",
        4,
    ),
    (
        "string",
        "VARIABLE x\nInit == x = \"a\"\nNext == x' = \"b\"\nTypeInvariant == x \\in {\"a\"}",
        2,
    ),
    (
        "function",
        "VARIABLE f\nInit == f = [i \\in 1..2 |-> 0]\n\
         Next == \\E i \\in 1..2 : f' = [f EXCEPT ![i] = @ + 1]\n\
         TypeInvariant == f \\in [1..2 -> 0..1]",
        3,
    ),
    (
        "record",
        "VARIABLE r\nTypeInvariant == r \\in [s : {\"a\", \"b\"}]\n\
         Init == r = [s |-> \"a\"]\n\
         Next == \\/ r.s = \"a\" /\\ r' = [s |-> \"b\"]\n        \
         \\/ r.s = \"b\" /\\ r' = [s |-> \"d\"]",
        3,
    ),
    (
        "guarded",
        "VARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
         Next == \\/ x < 2 /\\ x' = x + 1 /\\ y' = y\n        \
         \\/ x = 2 /\\ y' = 5 /\\ x' = x\n\
         TypeInvariant == x \\in 0..2 /\\ y \\in 0..1",
        4,
    ),
];

fn run(
    name: &str,
    body: &str,
    strategy: Strategy,
    named: bool,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-escape-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("M.tla"),
        format!("---- MODULE M ----\nEXTENDS Naturals\n{body}\n====\n"),
    )?;
    std::fs::write(
        dir.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nCHECK_DEADLOCK FALSE\n",
    )?;
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), strategy);
    request.proof_key = ProofKey::None;
    request.refine_domains = name.starts_with("refine-");
    request.type_invariant = named.then(|| "TypeInvariant".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()));
    let _ = std::fs::remove_dir_all(&dir);
    let Outcome::Done(status) = outcome? else {
        return Err("no rows".into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn check(strategy: &Strategy, label: &str) -> Checked {
    let mut failures = Vec::new();
    for (name, body, states) in CASES {
        for named in [false, true] {
            let (status, row) = run(
                &format!("{label}-{name}-{named}"),
                body,
                strategy.clone(),
                named,
            )?;
            let depth = row
                .get("trace")
                .and_then(|trace| match trace.get("states") {
                    Some(Json::Array(word)) => u64::try_from(word.len()).ok(),
                    _ => None,
                });
            let found = status == Status::Violation
                && row.get("verdict").and_then(Json::as_str) == Some("invariant-violation")
                && row.get("trace_validated") == Some(&Json::Bool(true))
                && depth == Some(states);
            if !found {
                failures.push(format!("{name} named={named}: {status:?} {row:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    Ok(())
}

#[test]
fn symbolic_reports_the_violation() -> Checked {
    check(&Strategy::Symbolic, "symbolic")
}

#[test]
fn symbolic_path_reports_the_violation() -> Checked {
    check(
        &Strategy::symbolic_path(vec![5], None, PathReceipt::default()),
        "path",
    )
}

/// Set-domain refinement takes the same fallback as a plain search.
#[test]
fn symbolic_with_refined_domains_reports_the_violation() -> Checked {
    check(&Strategy::Symbolic, "refine")
}
