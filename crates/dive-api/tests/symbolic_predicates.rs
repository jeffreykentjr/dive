//! `--init` and `--next`: the predicates named on the command line in place
//! of the configuration's (#2094).
//!
//! A check with named predicates answers as the same check of a
//! configuration that names them, which Core confirms here and the pinned
//! TLC and Apalache confirmed when the case was written.

use std::path::{Path, PathBuf};

use dive_api::Predicates;
use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

const MODULE: &str = r"---- MODULE Roles ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..9
Small == x < 8
Init == x = 0
Next == x < 3 /\ x' = x + 1
Start == x \in 4..5
Step == x < 8 /\ x' = x + 2
Spec == Init /\ [][Next]_x
Fair == Spec /\ WF_x(Next)
Reaches == <>(x = 3)
====
";

const TAIL: &str = "INVARIANT TypeOK\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n";

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!("dive-predicates-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    std::fs::write(path.join("Roles.tla"), MODULE)?;
    Ok(Directory(path))
}

fn predicates(init: Option<&str>, next: Option<&str>) -> Predicates {
    Predicates {
        init: init.map(str::to_owned),
        next: next.map(str::to_owned),
    }
}

fn request(dir: &Path, strategy: Strategy, named: &Predicates) -> CheckRequest {
    let mut request = CheckRequest::new(dir.join("Roles.tla"), dir.join("Roles.cfg"), strategy);
    request.proof_key = ProofKey::None;
    // Finite induction takes its layout from the invariants it is given.
    if request.strategy != Strategy::FiniteInduction {
        request.type_invariant = Some("TypeOK".to_owned());
    }
    for revision in &mut request.revisions {
        revision.predicates.clone_from(named);
    }
    request
}

fn run(request: &CheckRequest) -> Result<(Outcome, Vec<Row>), Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| rows.push(row.clone()))?;
    Ok((outcome, rows))
}

/// What a row says of the model, without timings and input digests.
fn answer(row: &Row) -> Vec<(&'static str, Option<Json>)> {
    [
        "verdict",
        "distinct",
        "generated",
        "depth",
        "ending",
        "trace",
        "trace_validated",
        "queries",
    ]
    .into_iter()
    .map(|key| (key, row.get(key).cloned()))
    .collect()
}

fn strategies() -> [Strategy; 4] {
    [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![1, 4], None, PathReceipt::default()),
        Strategy::FiniteInduction,
    ]
}

#[test]
fn named_predicates_answer_as_a_configuration_that_names_them() -> Checked {
    let dir = folder("agree")?;
    let config = dir.0.join("Roles.cfg");
    let initial = "INIT Init\nNEXT Next\n";
    let cases = [
        (initial, Some("Start"), None, "Start", "Next"),
        (initial, None, Some("Step"), "Init", "Step"),
        (initial, Some("Start"), Some("Step"), "Start", "Step"),
        (
            "SPECIFICATION Spec\n",
            Some("Start"),
            Some("Step"),
            "Start",
            "Step",
        ),
        ("", Some("Start"), Some("Step"), "Start", "Step"),
    ];
    for strategy in strategies() {
        for (head, init, next, named_init, named_next) in cases {
            let what = format!("{strategy:?} {head:?} {init:?} {next:?}");
            std::fs::write(
                &config,
                format!("INIT {named_init}\nNEXT {named_next}\n{TAIL}"),
            )?;
            let (expected, expected_rows) =
                run(&request(&dir.0, strategy.clone(), &Predicates::default()))?;
            std::fs::write(&config, format!("{head}{TAIL}"))?;
            let (outcome, rows) = run(&request(&dir.0, strategy.clone(), &predicates(init, next)))?;
            assert_eq!(outcome, expected, "{what}: {rows:?}");
            assert_eq!(
                rows.iter().map(answer).collect::<Vec<_>>(),
                expected_rows.iter().map(answer).collect::<Vec<_>>(),
                "{what}"
            );
        }
    }
    Ok(())
}

/// The verdicts themselves, so that predicates ignored alike by both sides
/// above would still fail.
#[test]
fn named_predicates_change_the_verdict() -> Checked {
    let dir = folder("verdict")?;
    std::fs::write(
        dir.0.join("Roles.cfg"),
        format!("INIT Init\nNEXT Next\n{TAIL}"),
    )?;
    for (init, next, status) in [
        (None, None, Status::Success),
        (Some("Start"), None, Status::Success),
        (None, Some("Step"), Status::Violation),
        (Some("Start"), Some("Step"), Status::Violation),
    ] {
        let (outcome, rows) = run(&request(
            &dir.0,
            Strategy::Symbolic,
            &predicates(init, next),
        ))?;
        assert_eq!(
            outcome,
            Outcome::Done(status),
            "{init:?} {next:?}: {rows:?}"
        );
    }
    Ok(())
}

#[test]
fn a_receipt_of_other_predicates_does_not_verify() -> Checked {
    let dir = folder("receipt")?;
    std::fs::write(
        dir.0.join("Roles.cfg"),
        format!("INIT Init\nNEXT Next\n{TAIL}"),
    )?;
    let receipt = dir.0.join("receipt.json");
    let path = |write: bool| {
        let file = Some(receipt.clone());
        let receipt = if write {
            PathReceipt::new(file, None)
        } else {
            PathReceipt::new(None, file)
        };
        Strategy::symbolic_path(vec![2], None, receipt)
    };
    let (written, rows) = run(&request(&dir.0, path(true), &Predicates::default()))?;
    assert_eq!(written, Outcome::Done(Status::Success), "{rows:?}");
    let (same, rows) = run(&request(&dir.0, path(false), &Predicates::default()))?;
    assert_eq!(same, Outcome::Done(Status::Success), "{rows:?}");
    let (other, rows) = run(&request(
        &dir.0,
        path(false),
        &predicates(Some("Start"), None),
    ))?;
    assert_ne!(other, Outcome::Done(Status::Success), "{rows:?}");
    Ok(())
}

#[test]
fn predicates_that_cannot_stand_in_are_usage_errors() -> Checked {
    let dir = folder("usage")?;
    std::fs::write(
        dir.0.join("Roles.cfg"),
        format!("SPECIFICATION Spec\n{TAIL}"),
    )?;
    for named in [
        predicates(Some("Start"), None),
        predicates(None, Some("Step")),
        predicates(Some("Start Step"), Some("Step")),
    ] {
        let request = request(&dir.0, Strategy::Symbolic, &named);
        assert!(symbolic::check(&request, &mut |_| {}).is_err(), "{named:?}");
    }
    Ok(())
}

/// Replacing a `SPECIFICATION` drops its fairness, so no temporal property is
/// then checked under it. Without fairness, or without a property, it is
/// replaced.
#[test]
fn fairness_is_not_dropped_from_under_a_property() -> Checked {
    let dir = folder("fairness")?;
    let named = predicates(Some("Init"), Some("Next"));
    let core = |named: &Predicates| {
        dive_api::check_file(&dive_api::CheckRequest {
            file: dir.0.join("Roles.tla"),
            config: Some(dir.0.join("Roles.cfg")),
            predicates: named.clone(),
            ..dive_api::CheckRequest::default()
        })
    };
    std::fs::write(
        dir.0.join("Roles.cfg"),
        format!("SPECIFICATION Fair\nPROPERTY Reaches\n{TAIL}"),
    )?;
    for strategy in [Strategy::Symbolic, Strategy::auto(1)] {
        let (outcome, rows) = run(&request(&dir.0, strategy, &named))?;
        assert_eq!(outcome, Outcome::Done(Status::Unsupported), "{rows:?}");
        let reason = rows.first().and_then(|row| row.get("reason"));
        assert!(format!("{reason:?}").contains("fairness"), "{rows:?}");
    }
    let refused = core(&named).err().map(|error| error.to_string());
    assert!(
        refused
            .as_deref()
            .is_some_and(|why| why.contains("fairness")),
        "{refused:?}"
    );
    for config in [
        format!("SPECIFICATION Spec\nPROPERTY Reaches\n{TAIL}"),
        format!("SPECIFICATION Fair\n{TAIL}"),
    ] {
        std::fs::write(dir.0.join("Roles.cfg"), &config)?;
        assert!(core(&named).is_ok(), "{config}");
    }
    Ok(())
}
