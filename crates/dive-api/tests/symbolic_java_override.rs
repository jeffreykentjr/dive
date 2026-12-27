//! The symbolic strategies read what binding substitutes, or refuse: the
//! pinned `Bits.class` override (#2074), and configured values and `<-`
//! substitutions. The models and their TLC goldens are in the `bits-override`
//! and `symbolic-replacements` corpora.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Mode, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// The row of `strategy` on a model of the corpus, whose class file must sit
/// beside its module.
fn row_of(name: &str, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/bits-override/specifications")
        .join(name);
    let request = CheckRequest::new(
        folder.join(format!("{name}.tla")),
        folder.join(format!("{name}.cfg")),
        strategy,
    );
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no row: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn path() -> Strategy {
    Strategy::symbolic_path(vec![4], None, PathReceipt::default())
}

fn count(row: &Row, key: &str) -> Option<i64> {
    row.get(key)
        .and_then(Json::as_int)
        .and_then(|value| i64::try_from(value).ok())
}

/// The placeholder body satisfies the invariant; the override violates it.
#[test]
fn a_violation_only_the_override_shows_is_found() -> Checked {
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::auto(1),
        path(),
    ] {
        let (status, row) = row_of("BitsViolated", strategy.clone())?;
        assert_eq!(status, Status::Violation, "{strategy:?}: {row:?}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::Bool(true)),
            "{strategy:?}: {row:?}"
        );
    }
    Ok(())
}

/// The counts are the pinned TLC's, as in the corpus golden.
#[test]
fn successors_come_from_the_override() -> Checked {
    for strategy in [Strategy::Symbolic, Strategy::compiled(1), Strategy::auto(1)] {
        let (status, row) = row_of("BitsTyped", strategy.clone())?;
        assert_eq!(status, Status::Success, "{strategy:?}: {row:?}");
        assert_eq!(count(&row, "distinct"), Some(10), "{strategy:?}: {row:?}");
        assert_eq!(count(&row, "generated"), Some(14), "{strategy:?}: {row:?}");
    }
    for name in ["BitsState", "BitsTyped"] {
        let (status, row) = row_of(name, path())?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
    }
    Ok(())
}

/// A model of the `symbolic-replacements` corpus: only what binding
/// substitutes violates its invariant `Ok`. The goldens are TLC's.
fn replaced(name: &str, strategy: Strategy, proof: bool) -> CheckRequest {
    let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-replacements/specifications")
        .join(name);
    let mut request = CheckRequest::new(
        folder.join(format!("{name}.tla")),
        folder.join(format!("{name}.cfg")),
        strategy,
    );
    request.proof_key = ProofKey::None;
    if proof {
        request.type_invariant = Some("TypeInvariant".to_owned());
        request.mode = Mode::PropertyProof {
            property: "Ok".to_owned(),
        };
    }
    request
}

/// Whatever a symbolic strategy cannot honor it refuses; none reports success.
#[test]
fn no_strategy_passes_a_model_that_only_a_replacement_violates() {
    for name in [
        "BooleanOverride",
        "ConfiguredValue",
        "ConstantOverride",
        "InstanceRootValue",
        "InstanceValue",
        "OperatorOverride",
        "ScopedOverride",
        "ScopedValue",
        "ShadowedOverride",
        "ZeroArityOverride",
    ] {
        let mut requests = vec![
            replaced(name, Strategy::Symbolic, false),
            replaced(name, Strategy::Symbolic, true),
            replaced(name, path(), false),
            replaced(name, Strategy::compiled(1), false),
            replaced(name, Strategy::auto(1), false),
            replaced(name, Strategy::occupancy(None), false),
            replaced(name, Strategy::FiniteInduction, false),
        ];
        for request in &mut requests {
            let mut rows = Vec::new();
            // An error is a refusal too.
            if let Ok(Outcome::Done(status)) =
                symbolic::check(request, &mut |row| rows.push(row.clone()))
            {
                assert_ne!(
                    status,
                    Status::Success,
                    "{name} {:?} {:?}: {rows:?}",
                    request.strategy,
                    request.mode
                );
            }
        }
    }
}

/// The replacements the export carries are found by every strategy that
/// reads this shape of model.
#[test]
fn configured_replacements_are_violations() -> Checked {
    for name in ["ConfiguredValue", "ConstantOverride", "InstanceRootValue"] {
        for (strategy, proof) in [
            (Strategy::Symbolic, false),
            (Strategy::Symbolic, true),
            (path(), false),
            (Strategy::compiled(1), false),
            (Strategy::auto(1), false),
        ] {
            let mut rows = Vec::new();
            let outcome = symbolic::check(&replaced(name, strategy.clone(), proof), &mut |row| {
                rows.push(row.clone());
            })?;
            assert!(
                matches!(outcome, Outcome::Done(Status::Violation)),
                "{name} {strategy:?}: {outcome:?} {rows:?}"
            );
        }
    }
    Ok(())
}

/// Only the Community Modules override of `Contains` detects this failure.
/// The local definition returns TRUE for every argument.
#[test]
fn the_contains_override_reports_the_pinned_third_state() -> Checked {
    for strategy in [Strategy::Symbolic, path(), Strategy::compiled(1)] {
        let mut rows = Vec::new();
        let request = replaced("ShadowedOverride", strategy, false);
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
        let row = rows.pop().ok_or("no row")?;
        assert_eq!(count(&row, "depth"), Some(3), "{row:?}");
        assert_eq!(
            row.get("ending")
                .and_then(|ending| ending.get("name"))
                .and_then(Json::as_str),
            Some("Ok"),
            "{row:?}"
        );
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::Bool(true)),
            "{row:?}"
        );
    }
    Ok(())
}
