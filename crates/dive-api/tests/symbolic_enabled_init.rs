//! `ENABLED` in `Init`: its unprimed variables read the state the conjuncts
//! to its left have assigned, its primed ones the successor its action
//! assigns.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Mode, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

/// The configurations of `InitEnabled` that TLC answers, with a configured
/// layout or without.
const TYPED: &[&str] = &["EveryTyped", "NegatedTyped", "EarlyTyped", "ValueTyped"];
const INFERRED: &[&str] = &["Every", "Primed", "Negated", "Early", "Value"];

type Failure = Box<dyn std::error::Error>;

fn conformance() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance")
}

/// What pinned TLC reports under `config`.
fn golden(config: &str) -> Result<serde_json::Value, Failure> {
    let path = conformance().join(format!(
        "golden/tlc-2026.10.06.014338/symbolic-enabled-init/specifications/InitEnabled/{config}.cfg.json"
    ));
    let document: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    Ok(document["result"].clone())
}

fn check(
    config: &str,
    strategy: Strategy,
    mode: Mode,
    compat_tlc: bool,
) -> Result<(Status, Row), Failure> {
    let folder = conformance().join("corpus/symbolic-enabled-init/specifications/InitEnabled");
    let mut request = CheckRequest::new(
        folder.join("InitEnabled.tla"),
        folder.join(format!("{config}.cfg")),
        strategy,
    );
    request.mode = mode;
    request.proof_key = ProofKey::None;
    request.compat_tlc = compat_tlc;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no row: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn number(row: &Row, key: &str) -> Option<u64> {
    match row.get(key) {
        Some(Json::Int(value)) => u64::try_from(value.clone()).ok(),
        _ => None,
    }
}

/// The verdict of `strategy` is TLC's under every configuration, with TLC's
/// counts where `counts` says it reports them.
fn matches_tlc(strategy: impl Fn() -> Strategy, counts: bool) -> Result<(), Failure> {
    for config in TYPED.iter().chain(INFERRED) {
        let expected = golden(config)?;
        for compat_tlc in [false, true] {
            let (status, row) = check(config, strategy(), Mode::Search, compat_tlc)?;
            if expected["verdict"] == "safety-violation" {
                assert_eq!(status, Status::Violation, "{config}: {row:?}");
                assert_eq!(
                    row.get("trace_validated"),
                    Some(&Json::Bool(true)),
                    "{config}: {row:?}"
                );
                continue;
            }
            assert_eq!(expected["verdict"], "success", "{config}");
            assert_eq!(status, Status::Success, "{config}: {row:?}");
            for (ours, theirs) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                if counts {
                    assert_eq!(
                        number(&row, ours),
                        expected["counts"][theirs].as_u64(),
                        "{config} {ours}: {row:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn exhaustive_search_matches_tlc() -> Result<(), Failure> {
    matches_tlc(|| Strategy::Symbolic, true)
}

#[test]
fn compiled_search_matches_tlc() -> Result<(), Failure> {
    matches_tlc(|| Strategy::compiled(1), true)
}

#[test]
fn bounded_paths_match_tlc() -> Result<(), Failure> {
    matches_tlc(
        || Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        false,
    )
}

/// A proof holds only where TLC succeeds, and starts from its initial states.
#[test]
fn proofs_start_from_the_initial_states_of_tlc() -> Result<(), Failure> {
    for config in TYPED {
        let holds = golden(config)?["verdict"] == "success";
        for mode in [
            Mode::ProveInductive,
            Mode::PropertyProof {
                property: if *config == "ValueTyped" {
                    "Marked"
                } else {
                    "One"
                }
                .to_owned(),
            },
        ] {
            let (status, row) = check(config, Strategy::Symbolic, mode, false)?;
            assert_eq!(status == Status::Success, holds, "{config}: {row:?}");
        }
    }
    Ok(())
}

/// What every search says of `Init == {init}`, with two variables and an
/// instance that renames them.
fn answers(case: usize, init: &str) -> Result<Vec<(Outcome, Row)>, Failure> {
    let folder = std::env::temp_dir().join(format!(
        "dive-symbolic-enabled-init-{}-{case}",
        std::process::id()
    ));
    std::fs::create_dir_all(&folder)?;
    std::fs::write(
        folder.join("Sub.tla"),
        "---- MODULE Sub ----\nVARIABLES v, w\n\
         Can == ENABLED (v' = 1 /\\ w' = 0 /\\ v = 1)\n====\n",
    )?;
    std::fs::write(
        folder.join("Case.tla"),
        format!(
            "---- MODULE Case ----\nEXTENDS Integers\nVARIABLES x, y\n\
             Renamed == INSTANCE Sub WITH v <- x, w <- y\n\
             TypeInvariant == x \\in 0..2 /\\ y \\in 0..1\n\
             Init == {init}\nNext == UNCHANGED <<x, y>>\n====\n"
        ),
    )?;
    std::fs::write(
        folder.join("Case.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n",
    )?;
    let mut answers = Vec::new();
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
    ] {
        let mut request =
            CheckRequest::new(folder.join("Case.tla"), folder.join("Case.cfg"), strategy);
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        answers.push((outcome, rows.pop().ok_or("no row")?));
    }
    std::fs::remove_dir_all(folder)?;
    Ok(answers)
}

/// The renamed `ENABLED` keeps the initial state with `x = 1`. The counts are
/// the pinned TLC's.
#[test]
fn an_initial_predicate_asks_about_a_renamed_instance() -> Result<(), Failure> {
    for (case, init, distinct) in [
        (10, r"x \in 0..2 /\ y = 0 /\ Renamed!Can", 1),
        (11, r"x \in 0..2 /\ y = 0 /\ ~Renamed!Can", 2),
    ] {
        for (at, (outcome, row)) in answers(case, init)?.into_iter().enumerate() {
            assert_eq!(outcome, Outcome::Done(Status::Success), "{init}: {row:?}");
            // A bounded path counts nothing.
            if at < 2 {
                assert_eq!(number(&row, "distinct"), Some(distinct), "{row:?}");
                assert_eq!(number(&row, "generated"), Some(2 * distinct), "{row:?}");
            }
        }
    }
    Ok(())
}

/// TLC stops with an error where `ENABLED` reads a variable `Init` has not
/// assigned yet.
#[test]
fn an_initial_state_enabled_cannot_read_is_refused_by_name() -> Result<(), Failure> {
    let unbound = "unbound state read in Init or layout: y";
    for (case, (init, reason)) in [
        (
            r"x \in 0..2 /\ ENABLED (x' = 1 /\ y' = 0 /\ y = 0) /\ y \in 0..1",
            unbound,
        ),
        (
            r"x \in 0..2 /\ ENABLED (x' = 1 /\ UNCHANGED y) /\ y \in 0..1",
            unbound,
        ),
        (
            r"y \in 0..1 /\ Renamed!Can /\ x \in 0..2",
            "unbound state read in Init or layout: x",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        for (outcome, row) in answers(case, init)? {
            assert_eq!(
                outcome,
                Outcome::Done(Status::Unsupported),
                "{init}: {row:?}"
            );
            let Some(Json::Str(found)) = row.get("reason") else {
                return Err(format!("no reason: {row:?}").into());
            };
            assert!(found.contains(reason), "{init}: {found}");
        }
    }
    Ok(())
}
