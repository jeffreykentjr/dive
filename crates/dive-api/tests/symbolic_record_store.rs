//! A record chosen as one value and stored in a function of records,
//! against the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Outcome, PathReceipt, Row, Status, Strategy,
};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

#[test]
fn a_chosen_record_is_stored_as_tlc_does() {
    for model in ["RecordStore", "RecordStoreBad"] {
        let directory = repository(&format!(
            "conformance/corpus/symbolic-record-store/specifications/{model}"
        ));
        let request = CheckRequest::new(
            directory.join(format!("{model}.tla")),
            directory.join(format!("{model}.cfg")),
            Strategy::Symbolic,
        );
        let golden = std::fs::read_to_string(repository(&format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-record-store/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = serde_json::from_str::<serde_json::Value>(&golden).unwrap();
        let expected = &golden["result"];
        let mut rows: Vec<Row> = Vec::new();
        let mut exit = ExitStatus::default();
        let outcome = symbolic::check(&request, &mut |row| {
            exit.observe(row);
            rows.push(row.clone());
        })
        .unwrap();
        let row = rows.pop().expect("a row");
        let Outcome::Done(status) = outcome else {
            panic!("{model}: {outcome:?} {row:?}");
        };
        assert_eq!(
            Some(u64::from(exit.code(status, ExitConvention::Tlc))),
            expected["exit_code"].as_u64(),
            "{model}: {row:?}"
        );
        if expected["verdict"] == "success" {
            for (field, name) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                let count = Json::from(expected["counts"][name].as_u64().unwrap());
                assert_eq!(row.get(field), Some(&count), "{model}: {row:?}");
            }
        } else {
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::from(true)),
                "{model}: {row:?}"
            );
            assert_eq!(
                row.get("depth"),
                Some(&Json::from(expected["trace"]["length"].as_u64().unwrap())),
                "{model}: {row:?}"
            );
        }
    }
}

const STRATEGIES: [&str; 3] = ["symbolic", "compiled", "symbolic-path"];

/// A strategy's answer on a configuration of a module, and the golden result.
fn answer(strategy: &str, module: &str, config: &str) -> (Outcome, Row, serde_json::Value) {
    let corpus = "symbolic-record-store/specifications";
    let directory = repository(&format!("conformance/corpus/{corpus}/{module}"));
    let request = CheckRequest::new(
        directory.join(format!("{module}.tla")),
        directory.join(format!("{config}.cfg")),
        match strategy {
            "symbolic" => Strategy::Symbolic,
            "compiled" => Strategy::compiled(1),
            _ => Strategy::symbolic_path(vec![6], None, PathReceipt::default()),
        },
    );
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone())).unwrap();
    let golden = std::fs::read_to_string(repository(&format!(
        "conformance/golden/tlc-2026.10.06.014338/{corpus}/{module}/{config}.cfg.json"
    )))
    .unwrap();
    let golden: serde_json::Value = serde_json::from_str(&golden).unwrap();
    (
        outcome,
        rows.pop().expect("a row"),
        golden["result"].clone(),
    )
}

/// A set read from a message becomes the value of a set variable. Another
/// message holds a model value in the same field. The message is a member of
/// a set in `Mailbox` and the head of a sequence in `Channel`.
#[test]
fn a_set_read_from_a_record_is_stored_as_tlc_does() {
    for strategy in STRATEGIES {
        for module in ["Mailbox", "Channel"] {
            let (outcome, row, expected) = answer(strategy, module, module);
            assert_eq!(expected["verdict"], "success");
            assert_eq!(
                outcome,
                Outcome::Done(Status::Success),
                "{strategy}: {row:?}"
            );
            if strategy == "symbolic-path" {
                continue;
            }
            for (field, golden) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                let count = Json::from(expected["counts"][golden].as_u64().unwrap());
                assert_eq!(row.get(field), Some(&count), "{strategy} {field}: {row:?}");
            }
        }
    }
}

#[test]
fn a_violation_through_a_stored_set_is_found_at_tlcs_depth() {
    for strategy in STRATEGIES {
        for (module, config) in [("Mailbox", "MailboxBoth"), ("Channel", "ChannelBoth")] {
            let (outcome, row, expected) = answer(strategy, module, config);
            assert_eq!(expected["violated_property"], "NeverBoth");
            assert_eq!(
                outcome,
                Outcome::Done(Status::Violation),
                "{strategy}: {row:?}"
            );
            assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
            let length = expected["trace"]["length"].as_u64().unwrap();
            let (field, value) = match strategy {
                "symbolic-path" => ("path_depth", length - 1),
                _ => ("depth", length),
            };
            assert_eq!(
                row.get(field),
                Some(&Json::from(value)),
                "{strategy}: {row:?}"
            );
        }
    }
}

/// Where a step can store the model value, TLC reports the invariant. The
/// variable has no place for it here, so no strategy may report success.
#[test]
fn a_model_value_stored_in_a_set_variable_is_refused() {
    for strategy in STRATEGIES {
        for (module, config) in [("Mailbox", "MailboxAny"), ("Channel", "ChannelAny")] {
            let (outcome, row, expected) = answer(strategy, module, config);
            assert_eq!(expected["verdict"], "safety-violation");
            assert_eq!(
                outcome,
                Outcome::Done(Status::Unsupported),
                "{strategy}: {row:?}"
            );
            let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
            assert!(reason.starts_with("expected a finite set"), "{row:?}");
        }
    }
}

/// The step is also read as the subject of a fairness condition.
/// `symbolic-path` does not take a temporal property.
#[test]
fn a_stored_set_under_fairness_is_judged_as_tlc_does() {
    for strategy in ["symbolic", "compiled"] {
        for (config, verdict, status) in [
            ("MailboxFair", "success", Status::Success),
            ("MailboxUnfair", "liveness-violation", Status::Violation),
        ] {
            let (outcome, row, expected) = answer(strategy, "Mailbox", config);
            assert_eq!(expected["verdict"], verdict);
            assert_eq!(
                outcome,
                Outcome::Done(status),
                "{strategy} {config}: {row:?}"
            );
        }
    }
}

/// The set read from the message is assigned to a variable by itself. The
/// subscript of an action property and `UNCHANGED` then compare it with the
/// variable.
#[test]
fn a_stored_set_is_compared_with_the_variable_it_replaces() {
    for strategy in ["symbolic", "compiled"] {
        let (outcome, row, expected) = answer(strategy, "Slot", "Slot");
        assert_eq!(expected["verdict"], "success");
        assert_eq!(
            outcome,
            Outcome::Done(Status::Success),
            "{strategy}: {row:?}"
        );
        for (field, golden) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
            ("depth", "depth"),
        ] {
            let count = Json::from(expected["counts"][golden].as_u64().unwrap());
            assert_eq!(row.get(field), Some(&count), "{strategy} {field}: {row:?}");
        }
        let (outcome, row, expected) = answer(strategy, "Slot", "SlotFrozen");
        assert_eq!(expected["violated_property"], "Frozen");
        assert_eq!(
            outcome,
            Outcome::Done(Status::Violation),
            "{strategy}: {row:?}"
        );
        assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        let length = expected["trace"]["length"].as_u64().unwrap();
        assert_eq!(
            row.get("depth"),
            Some(&Json::from(length)),
            "{strategy}: {row:?}"
        );
    }
}
