//! Lassos that close on a shifted state (`"shift"`, issue #1848): the last
//! state's successor is the loop's first state with a prefix inserted into
//! every sequence, and the validator proves the loop the same on every pass.
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use std::sync::Arc;

use dive_model::Model;
use dive_trace::format::SHIFT_VERSION;
use dive_trace::{Check, Ending, Shift, TraceDoc, Validation, validate_doc};
use serde_json::{Value as J, json};

fn bound(source: &str, cfg: &str) -> Model {
    let name = source.split_whitespace().nth(2).expect("name");
    let a = dive_sema::analyze_source(
        &format!("{name}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    let ir = Arc::new(dive_ir::lower(&a).expect("lower"));
    let cfg = dive_config::parse(cfg).into_config().expect("config");
    dive_model::bind(ir, &cfg, &dive_model::BindOptions::default()).expect("bind")
}

fn result(model: &Model, doc: &TraceDoc) -> Validation {
    validate_doc(model, doc, &[]).0.validation
}

/// Both logs grow by one `"a"` a step, forever; the view drops their
/// common prefix, so every reachable state has the same view.
const GROW: &str = "---- MODULE Grow ----\nEXTENDS Naturals, Sequences\nVARIABLE f\n\
    D == {1, 2}\nInit == f = [d \\in D |-> << >>]\n\
    Next == f' = [d \\in D |-> f[d] \\o <<\"a\">>]\n\
    Spec == Init /\\ [][Next]_f /\\ WF_f(Next)\n\
    Halts == <>[][FALSE]_f\nLong == <>(Len(f[1]) > 5)\n\
    Typed == f \\in [D -> Seq({\"a\"})]\nView == 0\n====\n";

fn logs(n: usize) -> J {
    let log: Vec<J> = std::iter::repeat_n(json!("a"), n).collect();
    json!({"f": {"seq": [{"seq": log}, {"seq": log}]}})
}

fn word(property: &str, prefix: J) -> TraceDoc {
    TraceDoc::behavior(vec![logs(0), logs(1)])
        .expect("word")
        .with_ending(Ending::Lasso { back_to: 1 })
        .with_properties(vec![property.into()])
        .with_shift(Shift {
            variable: "f".into(),
            prefix,
        })
}

const CFG: &str = "SPECIFICATION Spec\nPROPERTY Halts\nINVARIANT Typed\nVIEW View\n";

#[test]
fn a_growing_loop_validates_when_shifted() {
    let m = bound(GROW, CFG);
    let doc = word("Halts", json!({"seq": ["a"]}));
    assert_eq!(result(&m, &doc), Validation::Valid);
    // The same loop without the shift closes on the view alone and refuses.
    let mut plain = doc;
    plain.shift = None;
    assert!(
        matches!(result(&m, &plain), Validation::Unsupported(_)),
        "{:?}",
        result(&m, &plain)
    );
}

#[test]
fn an_atom_that_reads_the_prefix_refuses() {
    // On the word `Len(f[1]) > 5` never holds, but on the behavior it does.
    let m = bound(GROW, "SPECIFICATION Spec\nPROPERTY Long\n");
    let doc = word("Long", json!({"seq": ["a"]}));
    assert!(
        matches!(result(&m, &doc), Validation::Unsupported(why) if why.contains("shifted lasso")),
        "{:?}",
        result(&m, &doc)
    );
}

#[test]
fn a_wrong_prefix_is_not_a_next_step() {
    let m = bound(GROW, CFG);
    let doc = word("Halts", json!({"seq": ["a", "a"]}));
    assert!(
        matches!(result(&m, &doc), Validation::Invalid(f) if f.check == Check::Next),
        "{:?}",
        result(&m, &doc)
    );
}

#[test]
fn the_shift_claim_round_trips_and_needs_its_version_and_a_lasso() {
    let doc = word("Halts", json!({"seq": ["a"]}));
    let j = doc.to_json();
    assert_eq!(j["version"], SHIFT_VERSION);
    assert_eq!(j["shift"]["variable"], "f");
    assert_eq!(TraceDoc::from_json(&j).expect("read"), doc);
    let mut old = j.clone();
    old["version"] = json!(1);
    assert!(TraceDoc::from_json(&old).is_err());
    let mut stutter = j;
    stutter["ending"] = json!({"kind": "stuttering"});
    assert!(TraceDoc::from_json(&stutter).is_err());
}
