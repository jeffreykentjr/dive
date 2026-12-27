//! `--simulate` checks a state or step that a constraint excludes, and
//! continues only from an admitted state, against TLC goldens.

use std::path::Path;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

use crate::symbolic_golden::{Checked, number};

const MODEL: &str = "symbolic-simulate-constraint/specifications/SampleConstraint";

type Run = Result<(Status, Row), Box<dyn std::error::Error>>;

fn conformance() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance")
}

fn golden(config: &str) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let path = conformance()
        .join("golden/tlc-2026.10.06.014338")
        .join(MODEL)
        .join(format!("{config}.cfg.json"));
    let golden: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    Ok(golden["result"].clone())
}

fn walk(config: &str, seed: i64, compat_tlc: bool) -> Run {
    let config = conformance()
        .join("corpus")
        .join(MODEL)
        .join(format!("{config}.cfg"));
    walk_with(&config, seed, compat_tlc)
}

fn walk_with(config: &Path, seed: i64, compat_tlc: bool) -> Run {
    let strategy = Strategy::symbolic_path(vec![6], None, PathReceipt::default());
    check(config, strategy, Some(seed), compat_tlc)
}

fn check(config: &Path, strategy: Strategy, seed: Option<i64>, compat_tlc: bool) -> Run {
    let folder = conformance().join("corpus").join(MODEL);
    let mut request = CheckRequest::new(
        folder.join("SampleConstraint.tla"),
        config.to_path_buf(),
        strategy,
    );
    request.proof_key = ProofKey::None;
    request.compat_tlc = compat_tlc;
    request.simulation_seed = seed;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let row = rows.pop().ok_or("no row")?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("{}: {outcome:?}", config.display()).into());
    };
    Ok((status, row))
}

fn text<'a>(row: &'a Row, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

#[test]
fn an_excluded_state_or_step_is_checked() -> Checked {
    // Fork can sample the excluded state 4 at every step. That must not end
    // the walk before it reaches the violation.
    for (config, name, states) in [
        ("State", "Below", 4),
        ("Start", "Below", 1),
        ("Action", "Below", 4),
        ("Fork", "NotThree", 4),
        ("Step", "Steps", 4),
    ] {
        let tlc = golden(config)?;
        let (theirs, verdict) = if config == "Step" {
            ("action-property-violation", "action-property-violation")
        } else {
            ("safety-violation", "invariant-violation")
        };
        assert_eq!(tlc["verdict"], theirs, "{config}");
        assert_eq!(tlc["violated_property"], name, "{config}");
        assert_eq!(tlc["trace"]["length"], states, "{config}");
        for seed in 0..8 {
            for compat_tlc in [false, true] {
                let (status, row) = walk(config, seed, compat_tlc)?;
                assert_eq!(status, Status::Violation, "{config}");
                assert_eq!(text(&row, "verdict"), Some(verdict), "{config}: {row:?}");
                let ending = row.get("ending").ok_or("no ending")?;
                assert_eq!(ending.get("name").and_then(Json::as_str), Some(name));
                assert_eq!(number(&row, "path_depth"), Some(states - 1), "{config}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            }
        }
    }
    Ok(())
}

#[test]
fn a_walk_stops_at_the_constraint_without_a_deadlock() -> Checked {
    for config in ["Past", "Edge", "ActionEdge"] {
        let tlc = golden(config)?;
        assert_eq!(tlc["verdict"], "success", "{config}");
        let depth = tlc["counts"]["depth"].as_u64().ok_or("depth")?;
        for seed in 0..8 {
            let (status, row) = walk(config, seed, false)?;
            assert_eq!(status, Status::Success, "{config}");
            assert_eq!(
                text(&row, "verdict"),
                Some("simulated"),
                "{config}: {row:?}"
            );
            assert_eq!(number(&row, "path_depth"), Some(depth - 1), "{config}");
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        }
    }
    Ok(())
}

#[test]
fn a_seed_replays_a_walk_that_samples_an_excluded_state() -> Checked {
    for seed in 0..8 {
        let (_, first) = walk("Fork", seed, false)?;
        let (_, again) = walk("Fork", seed, false)?;
        assert!(first.get("trace").is_some(), "{first:?}");
        assert_eq!(first.get("trace"), again.get("trace"));
        assert_eq!(first.get("seed"), Some(&Json::from(seed)));
    }
    Ok(())
}

#[test]
fn an_excluded_state_that_cannot_be_evaluated_is_not_passed() -> Checked {
    assert_eq!(golden("Partial")?["verdict"], "evaluation-error");
    for seed in 0..8 {
        let (status, row) = walk("Partial", seed, false)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), Some("division by zero"), "{row:?}");
    }
    Ok(())
}

/// TLC reads the constraints of every successor, so no seed may pass over
/// one that has no value by drawing another successor. In `Rejected` the
/// `ACTION_CONSTRAINT` rejects that successor, but TLC reads the
/// `CONSTRAINT` first.
#[test]
fn a_walk_never_skips_a_constraint_without_a_value() -> Checked {
    for config in ["SkippedState", "SkippedAction", "Rejected"] {
        assert_eq!(golden(config)?["verdict"], "evaluation-error", "{config}");
        for seed in 0..16 {
            for compat_tlc in [false, true] {
                let (status, row) = walk(config, seed, compat_tlc)?;
                assert_eq!(status, Status::Unsupported, "{config} {seed}: {row:?}");
                assert_eq!(text(&row, "reason"), Some("division by zero"), "{config}");
            }
        }
    }
    Ok(())
}

/// The same at the initial states. TLC stops there too, with an exit code the
/// harness does not classify, so this one has no golden.
#[test]
fn a_walk_never_skips_an_initial_constraint_without_a_value() -> Checked {
    let config = std::env::temp_dir().join(format!(
        "dive-simulate-constraint-start-{}.cfg",
        std::process::id()
    ));
    std::fs::write(
        &config,
        "INIT TypeOK\nNEXT Leave\nINVARIANT TypeOK\nCONSTRAINT Low\n",
    )?;
    let runs: Vec<Run> = (0..16)
        .flat_map(|seed| [false, true].map(|compat_tlc| (seed, compat_tlc)))
        .map(|(seed, compat_tlc)| walk_with(&config, seed, compat_tlc))
        .collect();
    std::fs::remove_file(&config)?;
    for run in runs {
        let (status, row) = run?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), Some("division by zero"));
    }
    Ok(())
}

/// In `Guarded` the first `CONSTRAINT` excludes the state where the second
/// has no value. In `Excluded` the `CONSTRAINT` has a value at every
/// successor and excludes each, so TLC never reads the `ACTION_CONSTRAINT`.
#[test]
fn a_constraint_is_not_read_where_an_earlier_one_fails() -> Checked {
    for config in ["Guarded", "Excluded"] {
        let tlc = golden(config)?;
        assert_eq!(tlc["verdict"], "success", "{config}");
        let depth = tlc["counts"]["depth"].as_u64().ok_or("depth")?;
        let file = conformance()
            .join("corpus")
            .join(MODEL)
            .join(format!("{config}.cfg"));
        for compat_tlc in [false, true] {
            for seed in 0..16 {
                let (status, row) = walk(config, seed, compat_tlc)?;
                assert_eq!(status, Status::Success, "{config} {seed}: {row:?}");
                assert_eq!(text(&row, "verdict"), Some("simulated"), "{config}");
                assert_eq!(number(&row, "path_depth"), Some(depth - 1), "{config}");
            }
            let mut strategies = vec![Strategy::Symbolic];
            // `compiled` does not take an `ACTION_CONSTRAINT`.
            if config == "Guarded" {
                strategies.push(Strategy::compiled(1));
            }
            for strategy in strategies {
                let (status, row) = check(&file, strategy, None, compat_tlc)?;
                assert_eq!(status, Status::Success, "{config}: {row:?}");
                for (key, count) in [
                    ("distinct", "distinct_states"),
                    ("generated", "states_generated"),
                    ("depth", "depth"),
                ] {
                    let theirs = tlc["counts"][count].as_u64();
                    assert_eq!(number(&row, key), theirs, "{config} {key}");
                }
            }
            let path = Strategy::symbolic_path(vec![6], None, PathReceipt::default());
            let (status, row) = check(&file, path, None, compat_tlc)?;
            assert_eq!(status, Status::Success, "{config}: {row:?}");
        }
    }
    Ok(())
}
