//! Whole-values predicate files, their seal, and the invariant recheck of
//! a kept whole-values closure.
//!
//! The predicate cases are `test_whole_value_predicate.py`'s, run in
//! process: a file written with and without the proof key, checked after
//! edits to the invariants, the relation, the alphabet and the deadlock
//! check, and after edits to the file itself. The recheck cases are
//! `test_fragment.py`'s `check_whole_values` sessions, the six-revision
//! reuse pattern among them. `rows/W2.toml` compares the same cases with
//! the Python checker row by row, without a key.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::input::{InputFormat, NamedExpr, SymbolicInput};
use dive_symbolic::probe::Silent;
use dive_symbolic::pyjson::Json;
use dive_symbolic::whole::predicate as whole_predicate;
use dive_symbolic::{Error, Limits, Options, Session, Step, limits, predicate};
use serde_json::Value;

const KEY: [u8; 32] = [0x5a; 32];

/// `check.py --write-predicate` on `test_whole_value_predicate.py`'s model,
/// without a key: the reached set over the layout.
const PYTHON_PREDICATE: &str = include_str!("fixtures/whole-predicate.json");

fn on_stack<T: Send>(body: impl FnOnce() -> T + Send) -> T {
    limits::on_engine_stack(body).expect("the engine stack")
}

fn lower(source: &str) -> Arc<Ir> {
    let module = source.split_whitespace().nth(2).expect("a module name");
    let analysis = dive_sema::analyze_source(
        &format!("{module}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    Arc::new(dive_ir::lower(&analysis).expect("a lowered module"))
}

fn body(ir: &Ir, name: &str) -> ExprId {
    ir.def(ir.root_def(name).unwrap_or_else(|| panic!("no {name}")))
        .body
}

/// The document the exporter writes for a module without constants.
fn document(source: &str, invariants: &[&str], check_deadlock: bool) -> SymbolicInput {
    let ir = lower(source);
    SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init"),
        invariants: invariants
            .iter()
            .map(|name| NamedExpr {
                name: (*name).to_owned(),
                expr: body(&ir, name),
            })
            .collect(),
        next: body(&ir, "Next"),
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    }
}

/// `test_whole_value_predicate.py`'s `ORIGINAL`, with `ControlInputs`'s
/// `StepValue` inlined.
const CONTROL: &str = r#"---- MODULE WholeControl ----
VARIABLE item
StepValue == {"a"}
TypeInvariant == item \in [members: SUBSET {"a","b","c"}, stage: {"set","empty"}]
Init == /\ TypeInvariant
        /\ item = [members |-> {}, stage |-> "empty"]
Next == /\ item.stage = "empty"
        /\ item' = [members |-> StepValue, stage |-> "set"]
Bounded == item.members # {"a", "b", "c"}
====
"#;

fn control(edit: Option<(&str, &str)>, invariants: &[&str], check_deadlock: bool) -> SymbolicInput {
    let source = match edit {
        Some((old, new)) => {
            assert_eq!(CONTROL.matches(old).count(), 1, "{old}");
            CONTROL.replace(old, new)
        }
        None => CONTROL.to_owned(),
    };
    document(&source, invariants, check_deadlock)
}

fn both() -> SymbolicInput {
    control(None, &["TypeInvariant", "Bounded"], false)
}

fn step(input: &SymbolicInput, options: &Options) -> Result<Step, Error> {
    Session::new(Limits::default()).step(input, options, &mut Silent)
}

/// `--write-predicate`: the session's predicate bytes.
fn written(key: Option<&[u8]>) -> Vec<u8> {
    let mut options = Options::default();
    options.write_predicate = true;
    options.retain = true;
    options.proof_key = key.map(<[u8]>::to_vec);
    let step = step(&both(), &options).expect("a written predicate");
    assert_eq!(step.row.get("encoding"), Some(&Json::from("whole-values")));
    assert_eq!(step.row.get("verdict"), Some(&Json::from("success")));
    step.predicate.expect("predicate bytes")
}

/// `--verify-predicate`: the row's `failed_obligation` and
/// `authorized_closure`.
fn verified(
    input: &SymbolicInput,
    file: &[u8],
    key: Option<&[u8]>,
) -> Result<(Option<String>, bool), Error> {
    let mut options = Options::default();
    options.verify_predicate = Some(file.to_vec());
    options.proof_key = key.map(<[u8]>::to_vec);
    let step = step(input, &options)?;
    assert_eq!(step.row.get("encoding"), Some(&Json::from("whole-values")));
    let failed = match step.row.get("failed_obligation") {
        Some(Json::Str(name)) => Some(name.clone()),
        Some(Json::Null) => None,
        other => panic!("failed_obligation {other:?}"),
    };
    let proof = if failed.is_some() {
        "inconclusive"
    } else {
        "inductive-safety"
    };
    assert_eq!(step.row.get("proof"), Some(&Json::from(proof)));
    let authorized = step
        .row
        .get("authorized_closure")
        .and_then(Json::as_bool)
        .expect("authorized_closure");
    Ok((failed, authorized))
}

/// The file with its JSON members edited.
fn edited(file: &[u8], edit: impl FnOnce(&mut serde_json::Map<String, Value>)) -> Vec<u8> {
    let mut doc: Value = serde_json::from_slice(file).expect("a predicate document");
    edit(doc.as_object_mut().expect("an object"));
    serde_json::to_vec(&doc).expect("JSON")
}

#[test]
fn rust_writes_python_predicate_bytes_without_a_key() {
    on_stack(|| {
        let bytes = written(None);
        assert_eq!(
            String::from_utf8(bytes).expect("ASCII"),
            PYTHON_PREDICATE,
            "check.py --write-predicate wrote another file"
        );
    });
}

#[test]
fn a_sealed_file_authorizes_its_closure_only_with_the_key() {
    on_stack(|| {
        let sealed = written(Some(&KEY));
        let text = std::str::from_utf8(&sealed).expect("ASCII");
        assert!(
            text.starts_with(r#"{"format":"dive-whole-values-predicate-v1","layout":""#),
            "{text}"
        );
        assert!(
            text.contains(r#","seal":""#) && text.ends_with("}\n"),
            "{text}"
        );
        // The unsealed members are the keyless file's.
        let unsealed = edited(&sealed, |members| {
            members.remove("seal");
        });
        let plain: Value = serde_json::from_str(PYTHON_PREDICATE).expect("JSON");
        assert_eq!(
            serde_json::from_slice::<Value>(&unsealed).expect("JSON"),
            plain
        );

        let check = |input: &SymbolicInput, file: &[u8], key: Option<&[u8]>| {
            verified(input, file, key).expect("a verification row")
        };
        assert_eq!(check(&both(), &sealed, Some(&KEY)), (None, true));
        assert_eq!(check(&both(), &sealed, None), (None, false));
        assert_eq!(check(&both(), &sealed, Some(&[0x5b; 32])), (None, false));
        // The seal binds everything but the invariants.
        let reduced = control(None, &["TypeInvariant"], false);
        assert_eq!(check(&reduced, &sealed, Some(&KEY)), (None, true));
        assert_eq!(check(&both(), &sealed, Some(&KEY)), (None, true));
        let step = control(
            Some((r#"StepValue == {"a"}"#, r#"StepValue == {"b"}"#)),
            &["TypeInvariant", "Bounded"],
            false,
        );
        assert_eq!(
            check(&step, &sealed, Some(&KEY)),
            (Some("Next closure".to_owned()), false)
        );
        let members = control(
            Some(("members |-> StepValue", r#"members |-> {"c"}"#)),
            &["TypeInvariant", "Bounded"],
            false,
        );
        assert_eq!(
            check(&members, &sealed, Some(&KEY)),
            (Some("Next closure".to_owned()), false)
        );
        let alphabet = control(
            Some((r#"SUBSET {"a","b","c"}"#, r#"SUBSET {"a","b","c","d"}"#)),
            &["TypeInvariant", "Bounded"],
            false,
        );
        assert_eq!(
            check(&alphabet, &sealed, Some(&KEY)),
            (Some("whole-value encoding".to_owned()), false)
        );
        let deadlock = control(None, &["TypeInvariant", "Bounded"], true);
        assert_eq!(
            check(&deadlock, &sealed, Some(&KEY)),
            (Some("deadlock".to_owned()), false)
        );
        let empty = edited(&sealed, |members| {
            members.insert("root".to_owned(), Value::from(-1));
        });
        assert_eq!(
            check(&both(), &empty, Some(&KEY)),
            (Some("Init inclusion".to_owned()), false)
        );
        let forged = edited(&sealed, |members| {
            members.insert("seal".to_owned(), Value::from("0".repeat(64)));
        });
        assert_eq!(check(&both(), &forged, Some(&KEY)), (None, false));
        // Another shape of seal is no seal; the obligations are checked.
        for seal in [Value::from(7), Value::from("0".repeat(63)), Value::Null] {
            let odd = edited(&sealed, |members| {
                members.insert("seal".to_owned(), seal);
            });
            assert_eq!(check(&both(), &odd, Some(&KEY)), (None, false));
        }
    });
}

#[test]
fn a_python_file_verifies_without_authorizing() {
    on_stack(|| {
        let python = PYTHON_PREDICATE.as_bytes();
        assert_eq!(verified(&both(), python, Some(&KEY)), Ok((None, false)));
        assert_eq!(
            verified(&control(None, &["TypeInvariant"], false), python, None),
            Ok((None, false))
        );
        // A state Bounded excludes: the full alphabet.
        let all = edited(python, |members| {
            members.insert("nodes".to_owned(), Value::Array(Vec::new()));
            members.insert("root".to_owned(), Value::from(1));
        });
        assert_eq!(
            verified(&both(), &all, None),
            Ok((Some("Bounded".to_owned()), false))
        );
        // Another document, or another layout, is the encoding obligation.
        for other in [
            b"[1, 2]".to_vec(),
            b"{}".to_vec(),
            edited(python, |members| {
                members.insert("layout".to_owned(), Value::from("0".repeat(64)));
            }),
        ] {
            assert_eq!(
                verified(&both(), &other, None),
                Ok((Some("whole-value encoding".to_owned()), false))
            );
        }
    });
}

#[test]
fn malformed_files_are_refused_by_name() {
    on_stack(|| {
        let python = PYTHON_PREDICATE.as_bytes();
        let refused = |file: &[u8]| match verified(&both(), file, None) {
            Err(Error::Refusal(reason)) => reason,
            other => panic!("{other:?}"),
        };
        let edge = edited(python, |members| {
            members.insert("root".to_owned(), Value::from(0));
        });
        assert_eq!(refused(&edge), predicate::INVALID_EDGE);
        let bit = edited(python, |members| {
            members.insert("nodes".to_owned(), serde_json::json!([[99, 1, -1]]));
            members.insert("root".to_owned(), Value::from(2));
        });
        assert_eq!(refused(&bit), predicate::UNKNOWN_BIT);
        let format = edited(python, |members| {
            members.insert(
                "format".to_owned(),
                Value::from("finite-state-predicate-v1"),
            );
        });
        assert_eq!(refused(&format), predicate::UNSUPPORTED);
        let mut large = python.to_vec();
        large.resize(predicate::MAX_BYTES + 1, b' ');
        assert_eq!(refused(&large), predicate::FILE_LIMIT);
        assert_eq!(whole_predicate::MAX_NODES, 750_000);
        assert_eq!(
            whole_predicate::FILE_LIMIT,
            "whole-value predicate exceeds the file limit"
        );
    });
}

#[test]
fn a_canceled_verification_stops() {
    on_stack(|| {
        let mut options = Options::default();
        options.verify_predicate = Some(PYTHON_PREDICATE.as_bytes().to_vec());
        let limits = Limits::default().with_cancel(Arc::new(|| true));
        let error = Session::new(limits)
            .step(&both(), &options, &mut Silent)
            .expect_err("a canceled check ran");
        assert!(matches!(error, Error::Stopped(_)), "{error:?}");
    });
}

/// `test_fragment.py`'s `Whole` module.
fn whole(init: &str, step: &str, safe: &str) -> String {
    format!(
        "---- MODULE Whole ----\nVARIABLES r,x,flag\nTypeInvariant == r \\in [i : {{0, 1}}] /\\ x \\in {{0,1}}\n\
         Init == /\\ flag = 0 /\\ ({init})\nNext == /\\ ({step}) /\\ UNCHANGED <<flag>>\nSafe == {safe}\nBad == x = 0\n====\n"
    )
}

const STEP: &str = r"\/ UNCHANGED <<r, x>> \/ /\ x' = 1 /\ UNCHANGED <<r>>";

/// One session over `revisions`: each row, or the refusal that ended it.
fn session(revisions: &[SymbolicInput]) -> Vec<Result<Step, Error>> {
    let mut options = Options::default();
    options.retain = revisions.len() > 1;
    let mut session = Session::new(Limits::default());
    let mut steps = Vec::new();
    for input in revisions {
        let step = session.step(input, &options, &mut Silent);
        let refused = step.is_err();
        steps.push(step);
        if refused {
            break;
        }
    }
    steps
}

fn reused(steps: &[Result<Step, Error>]) -> Vec<bool> {
    steps
        .iter()
        .map(|step| {
            let step = step.as_ref().expect("a row");
            step.row
                .get("reused")
                .and_then(Json::as_bool)
                .expect("reused")
        })
        .collect()
}

#[test]
fn six_revisions_reuse_the_closure_while_only_invariants_change() {
    on_stack(|| {
        let source = whole("TypeInvariant", STEP, "x = x");
        let cfg = document(&source, &["TypeInvariant", "Safe"], true);
        let reduced = document(&source, &["TypeInvariant"], true);
        let no_deadlock = document(&source, &["TypeInvariant"], false);
        let failing = document(&source, &["TypeInvariant", "Bad"], true);
        let steps = session(&[cfg.clone(), reduced, cfg.clone(), no_deadlock, failing, cfg]);
        assert_eq!(reused(&steps), [false, true, true, false, false, false]);
        let row = |at: usize| &steps[at].as_ref().expect("a row").row;
        let names = |names: &[&str]| {
            Some(Json::Array(
                names.iter().map(|name| Json::from(*name)).collect(),
            ))
        };
        assert_eq!(row(1).get("invariants").cloned(), names(&["TypeInvariant"]));
        assert_eq!(
            row(2).get("invariants").cloned(),
            names(&["TypeInvariant", "Safe"])
        );
        // A reused row is the first one with `reused` and the names
        // changed, in place.
        let mut first = row(0).clone();
        first.insert("reused", true);
        assert_eq!(row(2), &first);
        let finding = steps[4].as_ref().expect("a row");
        assert!(finding.finding.is_some());
        assert_eq!(
            row(4).get("ending"),
            Some(&Json::object([
                ("kind", Json::from("invariant")),
                ("name", Json::from("Bad")),
            ]))
        );
    });
}

#[test]
fn an_edited_relation_or_encoding_is_checked_afresh() {
    on_stack(|| {
        let source = whole("TypeInvariant", STEP, "x = x");
        let cfg = document(&source, &["TypeInvariant", "Safe"], true);
        let changed = document(
            &source.replace("Safe == x = x", "Safe == x = 0"),
            &["TypeInvariant", "Safe"],
            true,
        );
        let steps = session(&[cfg, changed]);
        assert_eq!(reused(&steps), [false, false]);
        assert!(steps[1].as_ref().expect("a row").finding.is_some());

        let reduced = document(&source, &["TypeInvariant"], true);
        let scalar = document(
            "---- MODULE Scalar ----\nVARIABLE x\nTypeInvariant == x \\in {0,1}\n\
             Init == x = 0\nNext == UNCHANGED x\n====\n",
            &["TypeInvariant"],
            true,
        );
        let steps = session(&[reduced.clone(), scalar, reduced]);
        assert_eq!(reused(&steps), [false, false, false]);
        let encoding = |at: usize| steps[at].as_ref().expect("a row").row.get("encoding");
        assert_eq!(encoding(0), Some(&Json::from("whole-values")));
        assert_eq!(encoding(1), None);
        assert_eq!(encoding(2), Some(&Json::from("whole-values")));
    });
}

#[test]
fn an_added_invariant_holds_on_exactly_the_reached_states() {
    on_stack(|| {
        // The alphabet admits x = 1, but this source reaches only x = 0.
        let source = whole(r"x = 0 /\ TypeInvariant", STEP, "x = x");
        let reduced = document(&source, &["TypeInvariant"], true);
        let failing = document(&source, &["TypeInvariant", "Bad"], true);
        let steps = session(&[reduced, failing.clone()]);
        // x' = 1 is reached, so Bad fails: a fresh search finds it.
        assert_eq!(reused(&steps), [false, false]);

        let stuck = whole(r"x = 0 /\ TypeInvariant", r"UNCHANGED <<r, x>>", "x = x");
        let reduced = document(&stuck, &["TypeInvariant"], true);
        let failing = document(&stuck, &["TypeInvariant", "Bad"], true);
        let steps = session(&[reduced, failing]);
        assert_eq!(reused(&steps), [false, true]);
        let row = &steps[1].as_ref().expect("a row").row;
        assert_eq!(
            row.get("invariants"),
            Some(&Json::Array(vec![
                Json::from("TypeInvariant"),
                Json::from("Bad")
            ]))
        );
        let moved = document(
            &stuck.replace("UNCHANGED <<r, x>>", r"x' = 1 /\ UNCHANGED <<r>>"),
            &["TypeInvariant", "Bad"],
            true,
        );
        let steps = session(&[document(&stuck, &["TypeInvariant", "Bad"], true), moved]);
        assert_eq!(reused(&steps), [false, false]);
        let row = &steps[1].as_ref().expect("a row").row;
        assert_eq!(row.get("depth"), Some(&Json::from(2_u64)));
    });
}

#[test]
fn a_recheck_refuses_an_invariant_named_like_an_obligation() {
    on_stack(|| {
        let source = format!(
            "{}deadlock == x = x\n====\n",
            whole("TypeInvariant", STEP, "x = x").trim_end_matches("====\n")
        );
        let first = document(&source, &["TypeInvariant"], true);
        let named = document(&source, &["TypeInvariant", "deadlock"], true);
        let steps = session(&[first, named]);
        assert_eq!(steps.len(), 2);
        match &steps[1] {
            Err(Error::Refusal(reason)) => assert_eq!(reason, "ambiguous invariant name"),
            other => panic!("{other:?}"),
        }
    });
}
