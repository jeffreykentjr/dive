//! A quantifier beside an element where its body has no value, against TLC
//! goldens (D-083). Only a walked `\A` that a defined element makes FALSE may
//! be answered where TLC stops with an error.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

use crate::symbolic_golden::{Checked, number};

const MODEL: &str = "symbolic-quantifier-decided/specifications/DecidedEarly";

fn conformance() -> PathBuf {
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

/// What each symbolic strategy answers in each profile.
fn answers(module: &Path, config: &Path) -> Result<Vec<(Status, Row)>, Box<dyn std::error::Error>> {
    let mut answers = Vec::new();
    for compat_tlc in [false, true] {
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
        ] {
            let mut request =
                CheckRequest::new(module.to_path_buf(), config.to_path_buf(), strategy);
            request.proof_key = ProofKey::None;
            request.compat_tlc = compat_tlc;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            let row = rows.pop().ok_or("no row")?;
            let Outcome::Done(status) = outcome else {
                return Err(format!("{}: {outcome:?}", config.display()).into());
            };
            answers.push((status, row));
        }
    }
    Ok(answers)
}

fn of_corpus(config: &str) -> Result<Vec<(Status, Row)>, Box<dyn std::error::Error>> {
    let folder = conformance().join("corpus").join(MODEL);
    answers(
        &folder.join("DecidedEarly.tla"),
        &folder.join(format!("{config}.cfg")),
    )
}

/// A refusal or TLC's evaluation error.
fn assert_unanswered(status: Status, row: &Row) {
    assert_ne!(status, Status::Success, "{row:?}");
    let verdict = row.get("verdict").and_then(Json::as_str);
    assert!(
        matches!(verdict, Some("unsupported" | "evaluation-error")),
        "{row:?}"
    );
}

/// The states and steps left when the guard is FALSE.
#[test]
fn a_defined_false_element_decides_a_walked_universal_guard() -> Checked {
    for (config, distinct, generated) in [("Forall", 1, 1), ("Middle", 1, 1)] {
        assert_eq!(golden(config)?["verdict"], "evaluation-error", "{config}");
        for (status, row) in of_corpus(config)? {
            assert_eq!(status, Status::Success, "{config}: {row:?}");
            if row.get("distinct").is_some() {
                assert_eq!(number(&row, "distinct"), Some(distinct), "{config}");
                assert_eq!(number(&row, "generated"), Some(generated), "{config}");
            }
        }
    }
    Ok(())
}

#[test]
fn a_quantifier_no_defined_element_decides_is_not_answered() -> Checked {
    // `Exists` has a TRUE element, but a walked `\E` takes every element.
    for config in ["OpenForall", "OpenExists", "Exists"] {
        assert_eq!(golden(config)?["verdict"], "evaluation-error", "{config}");
        for (status, row) in of_corpus(config)? {
            assert_unanswered(status, &row);
        }
    }
    Ok(())
}

/// TLC reads the FALSE element at 3 before 1, which has no value. The
/// symbolic strategies read 1 first and refuse rather than answer.
#[test]
fn an_earlier_element_without_a_value_is_not_passed_over() -> Checked {
    assert_eq!(golden("Skipped")?["verdict"], "success");
    for (status, row) in of_corpus("Skipped")? {
        assert_unanswered(status, &row);
    }
    Ok(())
}

#[test]
fn an_evaluated_exists_stops_at_a_true_element() -> Checked {
    let tlc = golden("ExistsLast")?;
    assert_eq!(tlc["verdict"], "success");
    for (status, row) in of_corpus("ExistsLast")? {
        assert_eq!(status, Status::Success, "{row:?}");
        if row.get("distinct").is_some() {
            for (key, count) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                assert_eq!(number(&row, key), tlc["counts"][count].as_u64(), "{key}");
            }
        }
    }
    Ok(())
}

/// The example of the user documentation, as a step and as an initial
/// predicate. TLC stops at `m = 3` in each, with an error the harness does
/// not classify, so they have no golden.
#[test]
fn a_choose_without_a_witness_is_a_missing_value() -> Checked {
    let folder =
        std::env::temp_dir().join(format!("dive-quantifier-decided-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let module = folder.join("Chosen.tla");
    let config = folder.join("Chosen.cfg");
    let mut found = Vec::new();
    for (set, decided) in [("{0, 1, 3}", true), ("{0, 3}", false)] {
        for init in ["Init", "Start"] {
            std::fs::write(
                &module,
                format!(
                    r"---- MODULE Chosen ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Start == \/ Init
         \/ x = 1 /\ (\A m \in {set} : (CHOOSE e \in {{0, 1}} : e = m) = 0) /\ y = 1
Step == /\ \A m \in {set} : (CHOOSE e \in {{0, 1}} : e = m) = 0
        /\ x' = 1 - x
        /\ y' = y
Stay == x' = x /\ y' = y
====
"
                ),
            )?;
            let next = if init == "Init" { "Step" } else { "Stay" };
            std::fs::write(
                &config,
                format!("INIT {init}\nNEXT {next}\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"),
            )?;
            found.push((set, init, decided, answers(&module, &config)));
        }
    }
    std::fs::remove_dir_all(&folder)?;
    for (set, init, decided, answers) in found {
        for (status, row) in answers? {
            if decided {
                assert_eq!(status, Status::Success, "{set} {init}: {row:?}");
            } else {
                assert_unanswered(status, &row);
            }
        }
    }
    Ok(())
}
