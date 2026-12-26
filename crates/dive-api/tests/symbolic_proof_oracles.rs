//! The pinned TLC results decide which revision is safe. A predicate
//! from a successful check must never prove the faulty transition safe.

use std::path::Path;

use dive_api::ExitConvention;
use dive_api::symbolic::{self, CheckRequest, ExitStatus, Mode, Outcome, ProofKey, Strategy};
use serde_json::Value;

use crate::symbolic_golden::{Checked, golden};

const CORPUS: &str = "symbolic-smt";
const WHOLE: &str = "symbolic-whole-proof";
const SAFE: &str = "TCommit";
const MUTANT: &str = "TCommitMutant";

fn request(corpus: &str, name: &str, strategy: Strategy, mode: Mode) -> CheckRequest {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
        "../../conformance/corpus/{corpus}/specifications/{name}/{name}"
    ));
    let mut check = CheckRequest::new(
        path.with_extension("tla"),
        path.with_extension("cfg"),
        strategy,
    );
    if check.strategy != Strategy::FiniteInduction {
        check.type_invariant = Some("TypeOK".into());
    }
    check.mode = mode;
    check.proof_key = ProofKey::Bytes([7; 32]);
    check
}

/// Observe the installed command's exit convention, including the
/// distinction between an inconclusive proof and a real counterexample.
fn revisions(
    check: &CheckRequest,
    expected: &Value,
) -> Result<Vec<Value>, Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    let Outcome::Done(status) = symbolic::check(check, &mut |row| rows.push(row.clone()))? else {
        return Err("no proof outcome".into());
    };
    let mut exit = ExitStatus::default();
    let mut reports = Vec::new();
    for row in &rows {
        exit.observe(row);
        reports.push(serde_json::from_str(&row.dumps()?)?);
    }
    assert_eq!(
        exit.code(status, ExitConvention::Tlc),
        u8::try_from(expected.as_u64().ok_or("exit code")?)?,
        "{rows:?}"
    );
    Ok(reports)
}

fn run(check: &CheckRequest, expected: &Value) -> Result<Value, Box<dyn std::error::Error>> {
    let rows = revisions(check, expected)?;
    let [row] = rows.try_into().map_err(|_| "expected one proof row")?;
    Ok(row)
}

fn compare(strategy: Strategy, mode: Mode) -> Checked {
    compare_pair(CORPUS, SAFE, MUTANT, strategy, mode)
}

fn compare_pair(
    corpus: &str,
    original_name: &str,
    mutant_name: &str,
    strategy: Strategy,
    mode: Mode,
) -> Checked {
    let safe = golden(corpus, original_name)?;
    let bad = golden(corpus, mutant_name)?;
    assert_eq!(safe["verdict"], "success");
    assert_eq!(bad["verdict"], "safety-violation");
    let proof = if mode == Mode::Search {
        "search"
    } else {
        "property"
    };
    let directory = std::env::temp_dir().join(format!(
        "dive-proof-{corpus}-{proof}-{}-{}",
        strategy.name(),
        std::process::id()
    ));
    std::fs::create_dir_all(&directory)?;
    let path = directory.join("predicate.json");
    let mut original = request(corpus, original_name, strategy.clone(), mode.clone());
    original.write_predicate = Some(path.clone());
    let fresh = run(&original, &safe["exit_code"])?;
    if mode == Mode::Search && strategy != Strategy::FiniteInduction {
        assert_eq!(fresh["verdict"], "success");
        assert_eq!(fresh["distinct"], safe["counts"]["distinct_states"]);
        assert_eq!(fresh["generated"], safe["counts"]["states_generated"]);
        assert_eq!(fresh["depth"], safe["counts"]["depth"]);
    } else {
        assert_eq!(fresh["proof"], "inductive-safety");
    }
    let mut unchanged = request(corpus, original_name, strategy.clone(), mode.clone());
    unchanged.verify_predicate = Some(path.clone());
    let verified = run(&unchanged, &safe["exit_code"])?;
    assert_eq!(verified["proof"], "inductive-safety");
    if strategy == Strategy::FiniteInduction || corpus == WHOLE {
        assert_eq!(verified["authorized_closure"], true);
    }

    // The fault changes the transition while preserving the layout.
    let incremental = strategy == Strategy::Symbolic;
    let mut edited = request(corpus, mutant_name, strategy, mode);
    edited.verify_predicate = Some(path);
    let rejected = run(&edited, &Value::from(3))?;
    assert_eq!(rejected["proof"], "inconclusive", "{rejected}");
    assert!(rejected["failed_obligation"].is_string(), "{rejected}");
    if corpus == WHOLE {
        assert_eq!(fresh["encoding"], "whole-values");
        assert_eq!(verified["encoding"], "whole-values");
        assert_eq!(rejected["authorized_closure"], false);
        assert_eq!(rejected["failed_obligation"], "Next closure");
    }
    edited.verify_predicate = None;
    let found = run(&edited, &bad["exit_code"])?;
    assert_eq!(found["verdict"], "invariant-violation");
    assert_eq!(found["ending"]["name"], bad["violated_property"]);
    assert_eq!(found["depth"], bad["trace"]["length"]);
    assert_eq!(found["trace_validated"], true);
    if incremental {
        original.write_predicate = None;
        original.revisions.extend(edited.revisions);
        let rows = revisions(&original, &bad["exit_code"])?;
        let [before, after] = rows.as_slice() else {
            return Err(format!("expected both revisions: {rows:?}").into());
        };
        for key in ["verdict", "proof", "depth", "generated", "distinct"] {
            assert_eq!(before[key], fresh[key], "first revision {key}");
        }
        for key in ["verdict", "depth", "ending", "trace_validated"] {
            assert_eq!(after[key], found[key], "edited revision {key}: {after}");
        }
    }
    std::fs::remove_dir_all(directory)?;
    Ok(())
}

/// The unreachable transition from "unused" leaves the layout,
/// selecting whole-value search in both revisions. The faulty edit
/// leads from "ready" to "bad", inside the layout but outside Safety.
#[test]
fn whole_record_predicates_track_tlc() -> Checked {
    compare_pair(
        WHOLE,
        "WholeProof",
        "WholeProofBad",
        Strategy::Symbolic,
        Mode::Search,
    )
}

#[test]
fn occupancy_support_tracks_tlc() -> Checked {
    compare(Strategy::occupancy(None), Mode::Search)
}

#[test]
fn finite_induction_tracks_tlc() -> Checked {
    compare(Strategy::FiniteInduction, Mode::Search)
}

#[test]
fn symbolic_reachability_tracks_tlc() -> Checked {
    compare(Strategy::Symbolic, Mode::Search)
}

#[test]
fn property_proofs_track_tlc() -> Checked {
    compare(
        Strategy::Symbolic,
        Mode::PropertyProof {
            property: "Consistent".into(),
        },
    )
}

#[test]
fn configured_invariants_are_inductive_only_for_the_safe_transition() -> Checked {
    let safe = golden(CORPUS, SAFE)?;
    let bad = golden(CORPUS, MUTANT)?;
    assert_eq!(safe["verdict"], "success");
    assert_eq!(bad["verdict"], "safety-violation");
    for strategy in [Strategy::occupancy(None), Strategy::Symbolic] {
        let original = request(CORPUS, SAFE, strategy.clone(), Mode::ProveInductive);
        let proof = run(&original, &safe["exit_code"])?;
        assert_eq!(proof["proof"], "inductive-safety");
        let edited = request(CORPUS, MUTANT, strategy, Mode::ProveInductive);
        let rejected = run(&edited, &Value::from(3))?;
        assert_eq!(rejected["proof"], "inconclusive", "{rejected}");
        assert!(rejected["failed_obligation"].is_string(), "{rejected}");
    }
    Ok(())
}
