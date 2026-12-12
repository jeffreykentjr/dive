//! In TLC's simulator, `TLCGet("level")` is a state's position in the
//! behavior, not its breadth-first discovery level (#1712). A word that
//! simulation wrote says so (`"search": "simulation"`), and its violation is
//! checked at its positions' levels. The same word without that record is a
//! breadth-first counterexample, whose levels must still be proved.
#![allow(clippy::expect_used, clippy::panic, reason = "fixed test sources")]

use dive_trace::stream::{StateSource, Streamed};
use dive_trace::{Ending, Label, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;

/// `x` alternates, so state 2 (`x = 0`) is the initial state again: its
/// breadth-first level is 1, its simulation level 3.
const SOURCE: &str = "---- MODULE S ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == TLCGet(\"level\") < 3\n====\n";

fn session() -> Session {
    let analysis = dive_sema::analyze_source("S.tla", SOURCE, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let config = dive_config::parse("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .into_config()
        .expect("config");
    Session::new(
        dive_model::Recipe::new(ir, config, dive_eval::Options::dive(), false),
        None,
    )
}

fn label(k: usize) -> Option<Label> {
    (k > 0).then(|| Label {
        name: "Next".into(),
        location: Some(format!("<Next line {k}>")),
    })
}

fn document(xs: &[i64], simulation: bool) -> TraceDoc {
    let mut doc = TraceDoc::behavior(xs.iter().map(|x| json!({ "x": x })).collect())
        .expect("word")
        .with_ending(Ending::Invariant("Inv".into()));
    for k in 1..xs.len() {
        doc.labels[k] = label(k);
    }
    if simulation {
        doc = doc.with_simulation();
    }
    doc
}

fn whole(xs: &[i64], simulation: bool) -> Validation {
    session().read(&document(xs, simulation)).0.validation
}

/// A source that produces the values of `x` one at a time.
struct Values(Vec<i64>);

impl StateSource for Values {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn states(&self, each: &mut dyn FnMut(Streamed) -> Result<(), String>) -> Result<(), String> {
        for (k, x) in self.0.iter().enumerate() {
            let serde_json::Value::Object(values) = json!({ "x": x }) else {
                unreachable!()
            };
            each(Streamed {
                values,
                label: label(k),
                witnesses: Vec::new(),
                draws: Vec::new(),
            })?;
        }
        Ok(())
    }
}

fn streamed(xs: &[i64], simulation: bool) -> Validation {
    let mut header = document(&[], simulation);
    header.variables = vec!["x".into()];
    session()
        .read_sampled_source(&header, &Values(xs.to_vec()), None)
        .expect("completed")
        .validation
}

#[test]
fn a_simulation_violation_reads_its_position_as_the_level() {
    assert_eq!(whole(&[0, 1, 0], true), Validation::Valid);
    assert_eq!(streamed(&[0, 1, 0], true), Validation::Valid);
}

#[test]
fn a_simulation_violation_must_hold_at_its_position() {
    // At position 1 the level is 2, and `Inv` holds there.
    for validation in [whole(&[0, 1], true), streamed(&[0, 1], true)] {
        assert!(
            matches!(validation, Validation::Invalid(_)),
            "{validation:?}"
        );
    }
}

#[test]
fn the_same_word_labelled_as_breadth_first_still_needs_the_proof() {
    // Unlabelled, through either entry point, the word is a breadth-first
    // counterexample: state 2 is first discovered at level 1, so the
    // violation at level 3 is not TLC's.
    for validation in [whole(&[0, 1, 0], false), streamed(&[0, 1, 0], false)] {
        assert!(!matches!(validation, Validation::Valid), "{validation:?}");
    }
}

#[test]
fn the_record_round_trips_through_the_document() {
    let doc = document(&[0, 1, 0], true);
    let text = doc.to_json();
    assert_eq!(text["search"], "simulation");
    let read = TraceDoc::from_json(&text).expect("document");
    assert!(read.simulation);
    let plain = TraceDoc::from_json(&document(&[0, 1, 0], false).to_json()).expect("document");
    assert!(!plain.simulation);
    let mut bad = text;
    bad["search"] = json!("bfs");
    assert!(TraceDoc::from_json(&bad).is_err());
}

/// A simulation deadlock is decided at the last state's position: `Next`
/// is disabled once the level reaches `bound`.
fn sampled_deadlock(bound: usize, xs: &[i64], constrained: bool) -> Validation {
    let source = format!(
        "---- MODULE D ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == TLCGet(\"level\") < {bound} /\\ x' = (x + 1) % 3\nC == x < 5\n====\n"
    );
    let analysis = dive_sema::analyze_source("D.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let cfg = if constrained {
        "INIT Init\nNEXT Next\nCONSTRAINT C\n"
    } else {
        "INIT Init\nNEXT Next\n"
    };
    let config = dive_config::parse(cfg).into_config().expect("config");
    let session = Session::new(
        dive_model::Recipe::new(ir, config, dive_eval::Options::dive(), false),
        None,
    );
    let mut doc = TraceDoc::behavior(xs.iter().map(|x| json!({ "x": x })).collect())
        .expect("word")
        .with_ending(Ending::Deadlock)
        .with_simulation();
    for k in 1..xs.len() {
        doc.labels[k] = label(k);
    }
    session
        .read_sampled_deadlock(&doc, None)
        .expect("completed")
        .0
        .validation
}

#[test]
fn a_simulation_deadlock_is_decided_at_its_position() {
    for constraint in [false, true] {
        assert_eq!(
            sampled_deadlock(4, &[0, 1, 2, 0], constraint),
            Validation::Valid,
            "{constraint:?}"
        );
        // The initial state is level 1.
        assert_eq!(
            sampled_deadlock(1, &[0], constraint),
            Validation::Valid,
            "{constraint:?}"
        );
        // At position 3 the level is 3, and `Next` is enabled.
        let early = sampled_deadlock(4, &[0, 1, 2], constraint);
        assert!(matches!(early, Validation::Invalid(_)), "{early:?}");
        let initial = sampled_deadlock(2, &[0], constraint);
        assert!(matches!(initial, Validation::Invalid(_)), "{initial:?}");
    }
}
