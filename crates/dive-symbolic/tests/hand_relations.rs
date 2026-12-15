//! The hand-written relations against their Python originals on CUDD.
//!
//! `fixtures/hand-rows.json` is a frozen record of the Python originals
//! (`ewd998.py`, `test_ewd998_probe.py`, `kvs_symbolic.py` and
//! `kvs_history.py`); its generator was removed with the Python engine. The examples
//! `ewd998_ring` and `kvs_hand` must print the same rows, at every image
//! thread count. The KVS row differs in `backend` alone, which names the
//! engine.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::path::Path;

use dive_symbolic::pyjson::{self, Json};
use serde_json::Value;

#[path = "../examples/ewd998_ring.rs"]
#[allow(
    dead_code,
    reason = "the example's command line is not called from tests"
)]
mod ewd998_ring;
#[path = "../examples/kvs_hand.rs"]
#[allow(
    dead_code,
    reason = "the example's command line is not called from tests"
)]
mod kvs_hand;

use ewd998_ring::Ring;
use kvs_hand::{CONFIGS, Config};

const ROWS: &str = include_str!("fixtures/hand-rows.json");
const THREADS: [usize; 3] = [1, 4, 8];

fn fixture() -> Value {
    serde_json::from_str(ROWS).expect("hand-rows.json")
}

fn text(row: &Json) -> String {
    pyjson::dumps(row).expect("a row of integers and strings")
}

fn python_row<'a>(fixture: &'a Value, group: &str, name: &str) -> &'a str {
    fixture[group][name].as_str().expect("a recorded row")
}

fn ring_row(nodes: usize, threads: usize) -> String {
    let mut ring = Ring::new(nodes, threads).expect("a ring");
    text(&ring.check().expect("every property holds"))
}

fn config(name: &str) -> &'static Config {
    (CONFIGS.iter().find(|config| config.name == name)).expect("a pinned configuration")
}

/// The Python row with the engine's own name in `backend`.
fn kvs_row(fixture: &Value, name: &str) -> String {
    let row = python_row(fixture, "kvs", name);
    assert!(row.ends_with("/ CUDD\"}"), "{row}");
    row.replace("/ CUDD\"}", "/ dive-bdd\"}")
}

#[test]
fn two_node_ring_prints_the_python_row_at_every_thread_count() {
    let fixture = fixture();
    for threads in THREADS {
        assert_eq!(ring_row(2, threads), python_row(&fixture, "ewd998", "2"));
    }
}

#[test]
fn three_node_ring_prints_the_python_row() {
    assert_eq!(ring_row(3, 1), python_row(&fixture(), "ewd998", "3"));
}

#[test]
fn three_node_ring_prints_the_python_row_on_four_threads() {
    assert_eq!(ring_row(3, 4), python_row(&fixture(), "ewd998", "3"));
}

#[test]
fn three_node_ring_prints_the_python_row_on_eight_threads() {
    assert_eq!(ring_row(3, 8), python_row(&fixture(), "ewd998", "3"));
}

#[test]
fn directed_probe_leaves_the_constraint_and_detects_in_nine_steps() {
    let fixture = fixture();
    for threads in THREADS {
        let row = text(&ewd998_ring::directed_probe(threads).expect("the probe detects"));
        let row: Value = serde_json::from_str(&row).expect("a JSON row");
        assert_eq!(row, fixture["probe"]);
    }
    assert_eq!(fixture["probe"]["steps_to_detection"], 9);
}

#[test]
fn ring_admission_names_what_is_missing() {
    let nowhere = Path::new("/nonexistent/ewd998");
    let Err(ewd998_ring::Failure::Check(reason)) = ewd998_ring::admit(nowhere, nowhere) else {
        panic!("an absent model was admitted");
    };
    assert!(reason.contains("EWD998.cfg"), "{reason}");
    assert!(Ring::new(1, 1).is_err());
}

#[test]
fn graph_comparison_rejects_an_incomplete_graph() {
    let state = |id: i64, active: &str| {
        format!(
            "{id} [label=\"/\\\\ active = (0 :> {active} @@ 1 :> FALSE)\\n\
             /\\\\ color = (0 :> \\\"white\\\" @@ 1 :> \\\"white\\\")\\n\
             /\\\\ counter = (0 :> 0 @@ 1 :> 0)\\n/\\\\ pending = (0 :> 0 @@ 1 :> 0)\\n\
             /\\\\ token = [pos |-> 0, q |-> 0, color |-> \\\"black\\\"]\",style = filled]\n"
        )
    };
    let check = |dot: &str| match ewd998_ring::compare_graph(dot, 1) {
        Err(ewd998_ring::Failure::Check(reason)) => reason,
        other => panic!("accepted or stopped: {other:?}"),
    };
    // One of the 32 initial states.
    let one = state(-7, "FALSE");
    assert_eq!(check(&one), "state decoding or initial-state mismatch");
    assert_eq!(
        check(&format!("{one}{one}")),
        "duplicate TLC state declaration: -7"
    );
    assert_eq!(
        check(&format!("{one}-7 -> 8 [label=\"Send\"]\n")),
        "undeclared TLC edge endpoint"
    );
    let unreached = state(8, "TRUE").replace(",style = filled", "");
    assert_eq!(
        check(&format!("{one}{unreached}")),
        "unreachable TLC state declaration"
    );
    assert!(check("1 [label=\"/\\\\ active = 3\"]\n").starts_with("unreadable TLC state"));
}

#[test]
fn kvs_small_prints_the_python_row() {
    let fixture = fixture();
    let outcome = kvs_hand::solve(config("Small"), 1).expect("Small holds");
    assert_eq!(text(&outcome.row()), kvs_row(&fixture, "Small"));
    let golden = include_str!(
        "../../../conformance/golden/tlc-2026.10.06.014338/examples/specifications/KeyValueStore/MCKVSSafetySmall.cfg.json"
    );
    kvs_hand::check_golden(&outcome, golden).expect("the TLC golden agrees");
}

#[test]
fn kvs_small_prints_the_python_row_on_four_and_eight_threads() {
    let fixture = fixture();
    for threads in [4, 8] {
        let outcome = kvs_hand::solve(config("Small"), threads).expect("Small holds");
        assert_eq!(text(&outcome.row()), kvs_row(&fixture, "Small"));
    }
}

#[test]
fn kvs_medium_prints_the_python_row_at_every_thread_count() {
    let fixture = fixture();
    let golden = include_str!(
        "../../../conformance/golden/tlc-2026.10.06.014338/examples/specifications/KeyValueStore/MCKVSSafetyMedium.cfg.json"
    );
    for threads in THREADS {
        let outcome = kvs_hand::solve(config("Medium"), threads).expect("Medium holds");
        assert_eq!(text(&outcome.row()), kvs_row(&fixture, "Medium"));
        kvs_hand::check_golden(&outcome, golden).expect("the TLC golden agrees");
        let mut wrong = outcome.clone();
        wrong.depth += 1;
        assert!(kvs_hand::check_golden(&wrong, golden).is_err());
    }
}

#[test]
fn kvs_counts_equal_the_transaction_history_formula() {
    // `solve` fails unless the explored counts equal the closed form; here
    // the closed form itself is compared with the Python one.
    let fixture = fixture();
    let history = fixture["history"].as_array().expect("history vectors");
    assert_eq!(history.len(), 72);
    for vector in history {
        let number = |at: usize| vector[at].as_u64().expect("a domain size");
        let keys = u32::try_from(number(0)).expect("a small key count");
        let symmetry = vector[3].as_bool().expect("a flag");
        let counts = kvs_hand::transaction_history_counts(keys, number(1), number(2), symmetry)
            .expect("nonempty domains");
        assert_eq!(counts.distinct.to_string(), vector[4], "{vector}");
        assert_eq!(counts.generated.to_string(), vector[5], "{vector}");
    }
    for empty in [(0, 1, 1), (1, 0, 1), (1, 1, 0)] {
        let (keys, values, tx) = empty;
        assert!(kvs_hand::transaction_history_counts(keys, values, tx, true).is_err());
    }
}

#[test]
fn an_unpinned_kvs_domain_equals_the_formula() {
    // Two keys, one value and two transactions, without and with symmetry.
    for symmetry in [false, true] {
        let mut model = kvs_hand::Model::new(2, 1, 2, 1).expect("a model");
        let (reached, _) = model.explore().expect("the invariants hold");
        let counts = model.counts(&reached, symmetry).expect("complete orbits");
        let formula =
            kvs_hand::transaction_history_counts(2, 1, 2, symmetry).expect("nonempty domains");
        assert_eq!(counts, formula);
    }
}

#[test]
fn kvs_pin_check_names_the_file() {
    let missing = Path::new("/nonexistent/MCKVS.tla");
    let Err(kvs_hand::Failure::Check(reason)) = kvs_hand::check_pin(missing, "00") else {
        panic!("an absent source passed its pin");
    };
    assert!(reason.starts_with("MCKVS.tla"), "{reason}");
}
