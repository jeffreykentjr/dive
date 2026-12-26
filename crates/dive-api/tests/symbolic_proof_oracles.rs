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

/// Pinned one-worker TLC with SYMMETRY Symmetric reports 71 generated,
/// 19 distinct and depth 9 with four managers. With six, the mutant
/// violates Consistent at depth 9. Replay must use the original managers.
#[test]
fn symmetry_keeps_the_proof_and_replays_the_original_labels() -> Checked {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};

    let dir = std::env::temp_dir().join(format!("dive-proof-symmetry-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let module = dir.join("TCommit.tla");
    let config = dir.join("TCommit.cfg");
    let install = |name, managers: &str| -> Result<_, Box<dyn std::error::Error>> {
        let original = request(CORPUS, name, Strategy::Symbolic, Mode::Search);
        let model = original.revisions.first().ok_or("missing source")?;
        let source = std::fs::read_to_string(&model.module)?
            .replacen("MODULE TCommitMutant", "MODULE TCommit", 1)
            .replace("EXTENDS Naturals", "EXTENDS Naturals, TLC")
            .replace("====", "Symmetric == Permutations(RM)\n====");
        let mut cfg = std::fs::read_to_string(&model.config)?.replace("{r1, r2, r3}", managers);
        cfg.push_str("\nSYMMETRY Symmetric\n");
        std::fs::write(&module, &source)?;
        std::fs::write(&config, &cfg)?;
        Ok((source, cfg))
    };
    let safe = golden(CORPUS, SAFE)?;
    let bad = golden(CORPUS, MUTANT)?;
    let four = "{r1, r2, r3, r4}";
    install(SAFE, four)?;
    let mut check = CheckRequest::new(module.clone(), config.clone(), Strategy::Symbolic);
    check.type_invariant = Some("TypeOK".into());
    check.proof_key = ProofKey::Bytes([7; 32]);
    let fresh = run(&check, &safe["exit_code"])?;
    assert_eq!(fresh["verdict"], "success");
    assert_eq!(fresh["generated"], 71);
    assert_eq!(fresh["distinct"], 19);
    assert_eq!(fresh["depth"], 9);

    check.write_predicate = Some(dir.join("closed.json"));
    let written = run(&check, &safe["exit_code"])?;
    for key in ["verdict", "generated", "distinct", "depth"] {
        assert_eq!(written[key], fresh[key], "{key}");
    }
    check.verify_predicate = check.write_predicate.take();
    let verified = run(&check, &safe["exit_code"])?;
    assert_eq!(verified["proof"], "inductive-safety");
    install(MUTANT, four)?;
    let stale = run(&check, &Value::from(3))?;
    assert_eq!(stale["proof"], "inconclusive");
    assert_eq!(stale["failed_obligation"], "Next closure");

    let (source, cfg) = install(MUTANT, "{r1, r2, r3, r4, r5, r6}")?;
    check.verify_predicate = None;
    let found = run(&check, &bad["exit_code"])?;
    assert_eq!(found["verdict"], "invariant-violation");
    assert_eq!(found["depth"], 9);
    assert_eq!(found["ending"]["name"], bad["violated_property"]);
    assert_eq!(found["trace_validated"], true);
    let model = SpecModel::from_source("TCommit.tla", &source, &cfg, &TraceOptions::default())?;
    let mut word = found["trace"].clone();
    let trace = TraceDoc::from_json(&word)?;
    assert_eq!(model.validate(&trace).validation, Validation::Valid);
    // Every first step must change one resource manager.
    word["states"][1]["values"] = word["states"][0]["values"].clone();
    let corrupt = TraceDoc::from_json(&word)?;
    assert!(matches!(
        model.validate(&corrupt).validation,
        Validation::Invalid(f) if f.check == dive_trace::Check::Next
    ));
    std::fs::remove_dir_all(dir)?;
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

/// Change the transition at the original path. The named induction cache
/// uses the file stem to decide which obligations it may retain.
#[test]
fn a_named_proof_does_not_survive_the_faulty_action_edit() -> Checked {
    use dive_api::symbolic::{NamedInduction, ObligationRequest, Revision, Status};

    let safe = golden(CORPUS, SAFE)?;
    let bad = golden(CORPUS, MUTANT)?;
    assert_eq!(safe["verdict"], "success");
    assert_eq!(bad["verdict"], "safety-violation");
    assert_eq!(bad["violated_property"], "Consistent");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../conformance/corpus/{CORPUS}/specifications"));
    let model = root.join(SAFE).join(SAFE);
    let mutant = root.join(MUTANT).join(MUTANT);
    let dir = std::env::temp_dir().join(format!("dive-named-proof-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let module = dir.join("TCommit.tla");
    let config = dir.join("TCommit.cfg");
    let original = std::fs::read_to_string(model.with_extension("tla"))?;
    let edited = std::fs::read_to_string(mutant.with_extension("tla"))?.replacen(
        "MODULE TCommitMutant",
        "MODULE TCommit",
        1,
    );
    let cfg = std::fs::read(model.with_extension("cfg"))?;
    assert_eq!(cfg, std::fs::read(mutant.with_extension("cfg"))?);
    std::fs::write(&config, cfg)?;
    std::fs::write(&module, &original)?;

    let mut fresh = ObligationRequest::new(Revision::new(&module, config));
    fresh.layout = Some("TypeOK".into());
    fresh.property = Some("Consistent".into());
    fresh.candidate = Some("Consistent".into());
    let mut cached = fresh.clone();
    cached.proof_key = ProofKey::Bytes([7; 32]);
    cached.obligation_cache = Some(dir.join("receipt.json"));
    let mut proof = NamedInduction::new(cached.clone());
    proof.save = Some(dir.join("proof.json"));
    let (status, first) = symbolic::named_induction(&proof);
    assert_eq!(status, Status::Success, "{first:?}");
    proof.verify = proof.save.take();
    let (status, unchanged) = symbolic::named_induction(&proof);
    assert_eq!(status, Status::Success, "{unchanged:?}");
    let report: Value = serde_json::from_str(&unchanged.dumps()?)?;
    assert_eq!(report["reuse"]["input"], "authenticated");

    std::fs::write(&module, edited)?;
    let (status, stale) = symbolic::named_induction(&proof);
    assert_eq!(status, Status::Unsupported, "{stale:?}");
    let report: Value = serde_json::from_str(&stale.dumps()?)?;
    assert_eq!(
        report["reason"],
        "certificate belongs to a different source or configuration"
    );
    // Destination safety is checked before candidate preservation.
    // The weaker TypeOK goal isolates the latter obligation.
    for (target, failure) in [
        ("Consistent", "undischarged Next destination safety"),
        ("TypeOK", "undischarged Next preservation clause 1"),
    ] {
        for mut check in [cached.clone(), fresh.clone()] {
            check.property = Some(target.into());
            let row = symbolic::source_obligations(&check);
            let report: Value = serde_json::from_str(&row.dumps()?)?;
            assert_eq!(report["result"], "inconclusive", "{report}");
            assert!(
                report["reason"]
                    .as_str()
                    .is_some_and(|s| s.starts_with(failure)),
                "{report}"
            );
        }
    }
    std::fs::write(&module, original)?;
    let (status, restored) = symbolic::named_induction(&proof);
    assert_eq!(status, Status::Success, "{restored:?}");
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
