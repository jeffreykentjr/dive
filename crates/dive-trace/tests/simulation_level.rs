//! In TLC's simulator, `TLCGet("level")` is a state's position in the
//! behavior, not its breadth-first discovery level (#1712). A simulation
//! violation that revisits a state is valid at its position's level; the
//! same word claimed as a breadth-first counterexample is not.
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

fn simulated(xs: &[i64]) -> Validation {
    let mut header = TraceDoc::behavior(Vec::new())
        .expect("header")
        .with_ending(Ending::Invariant("Inv".into()));
    header.variables = vec!["x".into()];
    session()
        .read_sampled_source(&header, &Values(xs.to_vec()), None)
        .expect("completed")
        .validation
}

#[test]
fn a_simulation_violation_reads_its_position_as_the_level() {
    assert_eq!(simulated(&[0, 1, 0]), Validation::Valid);
}

#[test]
fn a_simulation_violation_must_hold_at_its_position() {
    // At position 1 the level is 2, and `Inv` holds there.
    assert!(
        matches!(simulated(&[0, 1]), Validation::Invalid(_)),
        "{:?}",
        simulated(&[0, 1])
    );
}

#[test]
fn the_same_word_as_a_breadth_first_counterexample_is_not_valid() {
    let mut doc = TraceDoc::behavior(vec![json!({"x": 0}), json!({"x": 1}), json!({"x": 0})])
        .expect("word")
        .with_ending(Ending::Invariant("Inv".into()));
    for k in 1..3 {
        doc.labels[k] = label(k);
    }
    let (report, _) = session().read(&doc);
    assert!(
        !matches!(report.validation, Validation::Valid),
        "{:?}",
        report.validation
    );
}
