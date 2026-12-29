//! A simulation deadlock is a state none of whose successors lies inside the
//! model's constraints (issue #896); an exhaustive deadlock has no successor.
#![allow(clippy::expect_used, clippy::panic, reason = "fixed test sources")]

use dive_eval::{HostControl, Interrupted};
use dive_trace::{Check, Ending, Session, TraceDoc, Validation};
use std::sync::Arc;

#[derive(Debug)]
struct Continue;
impl HostControl for Continue {
    fn check(&self) -> Result<(), Interrupted> {
        Ok(())
    }
}

const SOURCE: &str = "---- MODULE D ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nC == x < 3\nA == x' < 3\nL == TLCGet(\"level\") < 4\nI == x # 3\nJ == x # 4\nP == [][x' # 3]_x\n====\n";

fn session(constraint: &str, options: dive_eval::Options) -> Session {
    let analysis = dive_sema::analyze_source("D.tla", SOURCE, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let config = dive_config::parse(&format!("INIT Init\nNEXT Next\n{constraint}\n"))
        .into_config()
        .expect("config");
    Session::new(dive_model::Recipe::new(ir, config, options, false), None)
}

fn deadlock(last: i64) -> TraceDoc {
    TraceDoc::behavior((0..=last).map(|x| serde_json::json!({ "x": x })).collect())
        .expect("word")
        .with_ending(Ending::Deadlock)
}

fn sampled(session: &Session, doc: &TraceDoc) -> Validation {
    session
        .read_sampled_deadlock(doc, None)
        .expect("completed replay")
        .0
        .validation
}

#[test]
fn sampled_deadlock_requires_every_successor_outside_the_constraints() {
    for options in [dive_eval::Options::dive(), dive_eval::Options::tlc()] {
        for constraint in ["CONSTRAINT C", "ACTION_CONSTRAINT A", "CONSTRAINT L"] {
            let session = session(constraint, options);
            assert_eq!(
                sampled(&session, &deadlock(2)),
                Validation::Valid,
                "{constraint}"
            );
            // x = 2 is inside the model, so x = 1 is not a simulation deadlock.
            match sampled(&session, &deadlock(1)) {
                Validation::Invalid(failure) => {
                    assert_eq!((failure.state, failure.check), (1, Check::Ending));
                }
                other => panic!("{constraint}: {other:?}"),
            }
            // Exhaustive checking keeps the successor-free deadlock.
            assert!(matches!(
                session
                    .read_controlled(&deadlock(2), Arc::new(Continue))
                    .expect("completed replay")
                    .0
                    .validation,
                Validation::Invalid(_)
            ));
        }
        // Without constraints a deadlock still needs no successor at all.
        let session = session("", options);
        assert!(matches!(
            sampled(&session, &deadlock(2)),
            Validation::Invalid(_)
        ));
        // The operation never accepts another ending.
        let behavior = TraceDoc::behavior(vec![serde_json::json!({ "x": 0 })])
            .expect("word")
            .with_ending(Ending::Behavior);
        assert!(matches!(
            sampled(&session, &behavior),
            Validation::Invalid(_)
        ));
    }
}

fn terminal(last: i64) -> TraceDoc {
    TraceDoc::behavior((0..=last).map(|x| serde_json::json!({ "x": x })).collect())
        .expect("word")
        .with_ending(Ending::Terminal)
}

/// With deadlock checking off, TLC's simulator ends a trace at a state with
/// no admitted successor (issue #1424); the `terminal` word is certified as
/// a sampled deadlock is, and is invalid where deadlock checking is on.
#[test]
fn terminal_word_requires_deadlock_checking_off_and_no_admitted_successor() {
    for options in [dive_eval::Options::dive(), dive_eval::Options::tlc()] {
        for constraint in ["CONSTRAINT C", "ACTION_CONSTRAINT A", "CONSTRAINT L"] {
            let off = session(&format!("{constraint}\nCHECK_DEADLOCK FALSE"), options);
            assert_eq!(
                sampled(&off, &terminal(2)),
                Validation::Valid,
                "{constraint}"
            );
            match sampled(&off, &terminal(1)) {
                Validation::Invalid(failure) => {
                    assert_eq!((failure.state, failure.check), (1, Check::Ending));
                    assert!(failure.detail.contains("terminal state"), "{failure:?}");
                }
                other => panic!("{constraint}: {other:?}"),
            }
            // With deadlock checking on, that state is a deadlock instead.
            let on = session(constraint, options);
            assert!(matches!(sampled(&on, &terminal(2)), Validation::Invalid(_)));
            assert_eq!(sampled(&on, &deadlock(2)), Validation::Valid);
        }
        // Without constraints a terminal state has no successor at all.
        let off = session("CHECK_DEADLOCK FALSE", options);
        assert!(matches!(
            sampled(&off, &terminal(2)),
            Validation::Invalid(_)
        ));
        // The plain sample operation keeps its `behavior` ending only.
        assert!(matches!(
            off.read_sampled(&terminal(2), None)
                .expect("completed replay")
                .0
                .validation,
            Validation::Invalid(_)
        ));
    }
}

/// TLC's simulator checks invariants and `[][A]_v` parts on every generated
/// successor before the constraints exclude it, so a successor the
/// constraints exclude still decides the ending when it violates one.
#[test]
fn excluded_successor_violating_a_property_refutes_the_ending() {
    for options in [dive_eval::Options::dive(), dive_eval::Options::tlc()] {
        for (properties, violated) in [
            ("INVARIANT I", Some("I")),
            ("PROPERTY P", Some("P")),
            ("INVARIANT J", None),
        ] {
            let off = session(
                &format!("CONSTRAINT C\n{properties}\nCHECK_DEADLOCK FALSE"),
                options,
            );
            let on = session(&format!("CONSTRAINT C\n{properties}"), options);
            for (session, doc) in [(&off, terminal(2)), (&on, deadlock(2))] {
                match (sampled(session, &doc), violated) {
                    (Validation::Valid, None) => {}
                    (Validation::Invalid(failure), Some(name)) => {
                        assert_eq!((failure.state, failure.check), (2, Check::Ending));
                        assert!(
                            failure.detail.contains(&format!("violates {name}")),
                            "{failure:?}"
                        );
                    }
                    (other, _) => panic!("{properties}: {other:?}"),
                }
            }
        }
    }
}

/// A simulated prefix ends in an evaluation error when generating a successor
/// of its last state, or reading a constraint on one, has no value there.
#[test]
fn a_sampled_error_needs_a_step_without_a_value() {
    const ERRORS: &str = "---- MODULE D ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nFails == x' = x + 1 + 0 * (1 \\div (2 - x))\nC == 1 \\div (3 - x) # 9\nA == 1 \\div (3 - x') # 9\nI == x # 1\n====\n";
    let analysis = dive_sema::analyze_source("D.tla", ERRORS, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let word = |last: i64| {
        TraceDoc::behavior((0..=last).map(|x| serde_json::json!({ "x": x })).collect())
            .expect("word")
    };
    for options in [dive_eval::Options::dive(), dive_eval::Options::tlc()] {
        let read = |config: &str, last: i64| {
            let config = dive_config::parse(&format!("INIT Init\n{config}\n"))
                .into_config()
                .expect("config");
            let recipe = dive_model::Recipe::new(Arc::clone(&ir), config, options, false);
            let doc = word(last);
            Session::new(recipe, None)
                .read_sampled_error_source(&doc.header(), &doc, None)
                .expect("completed replay")
                .validation
        };
        for config in [
            "NEXT Fails",
            "NEXT Next CONSTRAINT C",
            "NEXT Next ACTION_CONSTRAINT A",
        ] {
            assert_eq!(read(config, 2), Validation::Valid, "{config}");
            assert!(
                matches!(read(config, 1), Validation::Unsupported(_)),
                "{config}"
            );
        }
        assert!(matches!(read("NEXT Next", 2), Validation::Unsupported(_)));
        // Every row passed the checks that simulation makes.
        assert!(matches!(
            read("NEXT Fails INVARIANT I", 2),
            Validation::Invalid(_)
        ));
    }
}
