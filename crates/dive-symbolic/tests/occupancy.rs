//! The occupancy engine against the Python engine's own answers.
//!
//! `fixtures/make_occupancy.py` runs `scripts/symbolic/occupancy_source.py`,
//! `occupancy.py` and `occupancy_predicate.py` on the models it lists and
//! writes `fixtures/occupancy-crew.json`, `occupancy-models.json` and
//! `occupancy-support.json`; its header documents their fields. The tests
//! here lower the same modules, check that they arrive at the exporter's
//! document byte for byte, and compare every answer: refusals in check
//! order, move tables, violations, search rows, traces, closures, proof
//! obligations and the support file codec.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use dive_symbolic::input::{Ir, SymbolicInput};
use dive_symbolic::occupancy::predicate::{self, successors};
use dive_symbolic::occupancy::search::search;
use dive_symbolic::occupancy::source::{self, Move, Source};
use dive_symbolic::report::Ending;
use dive_symbolic::{Error, Json, Limits, StopReason, pyjson};
use num_bigint::BigInt;
use proptest::prelude::*;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

const CREW: &str = include_str!("fixtures/occupancy-crew.json");
const MODELS: &str = include_str!("fixtures/occupancy-models.json");
const SUPPORT: &str = include_str!("fixtures/occupancy-support.json");

fn list(value: &Value) -> &[Value] {
    value.as_array().expect("a list")
}

fn text(value: &Value) -> &str {
    value.as_str().expect("a string")
}

fn number(value: &Value) -> usize {
    usize::try_from(value.as_u64().expect("a number")).expect("a small number")
}

fn masks(value: &Value) -> Vec<u128> {
    list(value)
        .iter()
        .map(|mask| u128::from(mask.as_u64().expect("a mask")))
        .collect()
}

fn sha256(text: &str) -> String {
    Sha256::digest(text.as_bytes())
        .iter()
        .fold(String::new(), |mut hex, byte| {
            write!(hex, "{byte:02x}").expect("writing to a string");
            hex
        })
}

/// `{"owners": [prefix, first, count]}` written out as a set of model
/// values; anything else as it is.
fn owner_set(value: &Value) -> Value {
    let Some(compact) = value.get("owners") else {
        return value.clone();
    };
    let (prefix, first, count) = (text(&compact[0]), number(&compact[1]), number(&compact[2]));
    let members: Vec<Value> = (first..first + count)
        .map(|index| json!({"model": format!("{prefix}{index}")}))
        .collect();
    json!({ "set": members })
}

fn owner_names(value: &Value) -> Vec<String> {
    if value.is_object() {
        list(&owner_set(value)["set"])
            .iter()
            .map(|member| text(&member["model"]).to_owned())
            .collect()
    } else {
        list(value)
            .iter()
            .map(|name| text(name).to_owned())
            .collect()
    }
}

/// A lowered module and its JSON text with sorted keys, as a document
/// carries it.
struct Lowered {
    ir: Arc<Ir>,
    text: String,
}

fn lower(name: &str, module: &str) -> Lowered {
    let analysis = dive_sema::analyze_source(
        &format!("{name}.tla"),
        module,
        &dive_sema::Options::default(),
    );
    let ir = Arc::new(dive_ir::lower(&analysis).expect("a lowered module"));
    let text = serde_json::to_value(&*ir).expect("IR as JSON").to_string();
    Lowered { ir, text }
}

/// One fixture file with its modules lowered.
struct Fixture {
    document: Value,
    lowered: BTreeMap<String, Lowered>,
    /// An empty module: documents are read and written with it in place of
    /// the real one, which is large.
    stub: Lowered,
}

impl Fixture {
    fn new(source: &str) -> Self {
        let document: Value = serde_json::from_str(source).expect("fixture JSON");
        let mut lowered = BTreeMap::new();
        for (key, module) in document["modules"].as_object().expect("modules") {
            let name = module.get("name").map_or(key.as_str(), text);
            let module = match module.get("file") {
                Some(path) => {
                    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
                        .join("../..")
                        .join(text(path));
                    let file = std::fs::read_to_string(&path).expect("a workspace module");
                    match module.get("replace") {
                        Some(edit) => {
                            assert_eq!(file.matches(text(&edit[0])).count(), 1);
                            file.replace(text(&edit[0]), text(&edit[1]))
                        }
                        None => file,
                    }
                }
                None => text(module).to_owned(),
            };
            lowered.insert(key.clone(), lower(name, &module));
        }
        let stub = lower("Stub", "---- MODULE Stub ----\n====\n");
        Self {
            document,
            lowered,
            stub,
        }
    }

    fn cases(&self) -> &[Value] {
        list(&self.document["cases"])
    }

    fn case(&self, id: &str) -> &Value {
        self.cases()
            .iter()
            .find(|case| text(&case[0]) == id)
            .expect("a case with this id")
    }

    /// The exported document of `module` with the fields in `changed`.
    fn input(&self, module: &str, changed: &Value) -> SymbolicInput {
        let mut doc = self.document["defaults"][module].clone();
        let fields = doc.as_object_mut().expect("a document");
        for (key, value) in changed.as_object().expect("changed fields") {
            fields.insert(key.clone(), value.clone());
        }
        let constants: Vec<Value> = list(&fields["constants"]).iter().map(owner_set).collect();
        fields.insert("constants".to_owned(), Value::Array(constants));
        let stub: Value = serde_json::from_str(&self.stub.text).expect("IR as JSON");
        fields.insert("ir".to_owned(), stub);
        let mut input: SymbolicInput = serde_json::from_value(doc).expect("a document");
        input.ir = Arc::clone(&self.lowered[module].ir);
        input
    }

    /// The line the exporter writes for `input`.
    fn line(&self, module: &str, input: &SymbolicInput) -> String {
        let mut small = input.clone();
        small.ir = Arc::clone(&self.stub.ir);
        let line = serde_json::to_string(&small).expect("the document as JSON");
        let stub = format!("\"ir\":{}", self.stub.text);
        assert_eq!(line.matches(&stub).count(), 1);
        line.replace(&stub, &format!("\"ir\":{}", self.lowered[module].text))
    }

    fn admit(&self, id: &str) -> Source {
        let case = self.case(id);
        let input = self.input(text(&case[1]), &case[3]);
        source::admit(&input, text(&case[2])).expect("an admitted model")
    }
}

fn budget(reason: &str) -> Error {
    Error::Stopped(StopReason::Budget(reason.to_owned()))
}

fn table(moves: &[Move]) -> String {
    let digit = |status: Option<usize>| status.map_or("-".to_owned(), |status| status.to_string());
    moves
        .iter()
        .map(|step| format!("{}{}{}", digit(step.source), digit(step.target), step.count))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Compares everything the fixture records about an admitted model and
/// returns what differs.
fn differences(model: &Source, expect: &Value) -> Vec<String> {
    let mut wrong = Vec::new();
    let mut check = |what: &str, same: bool| {
        if !same {
            wrong.push(what.to_owned());
        }
    };
    let source = list(&expect["source"]);
    check("name", model.name() == text(&source[0]));
    check("owners", model.owners() == owner_names(&source[1]));
    let statuses: Vec<&str> = list(&source[2]).iter().map(text).collect();
    check("statuses", model.statuses() == statuses);
    let initial: Vec<usize> = list(&source[3]).iter().map(number).collect();
    check("initial", model.initial() == initial);
    let invariants: Vec<&str> = list(&source[4]).iter().map(text).collect();
    check("invariants", model.invariants() == invariants);
    let tables = list(&source[5]);
    check("supports", model.supports() == tables.len());
    for (mask, expected) in tables.iter().enumerate() {
        check(
            &format!("table {mask}: {}", table(model.moves(mask))),
            table(model.moves(mask)) == text(expected),
        );
        let expected = source[6].get(mask.to_string()).map(|name| match name {
            Value::Null => Ending::Deadlock,
            name => Ending::Invariant {
                name: text(name).to_owned(),
            },
        });
        check(
            &format!("violation {mask}"),
            model.violation(mask) == expected.as_ref(),
        );
    }

    for run in list(&expect["searches"]) {
        let limit = run[0].as_u64().expect("a limit");
        let found = search(model, limit, &Limits::default());
        let what = format!("search with limit {limit}: {found:?}");
        if let Some(stop) = run[3].as_array() {
            let reason = text(&stop[1]);
            let expected = match text(&stop[0]) {
                "stopped" => budget(reason),
                _ => Error::refusal(reason),
            };
            check(&what, found == Err(expected));
            continue;
        }
        let Ok((row, trace)) = found else {
            check(&what, false);
            continue;
        };
        check(&what, row.dumps().as_deref() == Ok(text(&run[1])));
        let trace = trace.map(|trace| pyjson::dumps(&trace.to_json()).expect("trace text"));
        let same = match (&run[2], &trace) {
            (Value::Null, None) => true,
            (Value::String(expected), Some(trace)) => expected == trace,
            (Value::Object(digest), Some(trace)) => {
                number(&digest["len"]) == trace.len() && text(&digest["sha256"]) == sha256(trace)
            }
            _ => false,
        };
        check(&format!("trace with limit {limit}: {trace:?}"), same);
    }

    let closure = predicate::closure(model).expect("a closure");
    check(
        &format!("closure {closure:?}"),
        closure == masks(&expect["closure"]),
    );
    for probe in list(&expect["verifies"]) {
        let failed = predicate::verify(model, &masks(&probe[0])).expect("a verdict");
        check(
            &format!("verify {}: {failed:?}", probe[0]),
            failed.as_deref() == probe[1].as_str(),
        );
    }
    let stored = predicate::store(model, &closure).expect("a support file");
    check(
        &format!("store {}", String::from_utf8_lossy(&stored)),
        stored == text(&expect["store"]).as_bytes(),
    );
    check(
        "load of the stored file",
        predicate::load(model, &stored) == Ok(closure),
    );
    wrong
}

/// Replays one fixture file and returns how many models it admitted.
fn replay(source: &str) -> usize {
    let fixture = Fixture::new(source);
    let mut wrong = Vec::new();
    let mut admitted = 0;
    for case in fixture.cases() {
        let (id, module, type_name) = (text(&case[0]), text(&case[1]), text(&case[2]));
        let input = fixture.input(module, &case[3]);
        if let Some(digest) = case[4].as_str()
            && sha256(&fixture.line(module, &input)) != digest
        {
            wrong.push(format!("{id}: not the document the exporter wrote"));
            continue;
        }
        let found = source::admit(&input, type_name);
        let expect = &case[5];
        if let Some(reason) = expect.get("refusal") {
            if found.as_ref().err() != Some(&Error::refusal(text(reason))) {
                wrong.push(format!("{id}: {:?}, not the refusal {reason}", found.err()));
            }
        } else if let Some(reason) = expect.get("stopped") {
            if found.as_ref().err() != Some(&budget(text(reason))) {
                wrong.push(format!("{id}: {:?}, not the stop {reason}", found.err()));
            }
        } else {
            match found {
                Ok(model) => {
                    admitted += 1;
                    wrong.extend(
                        differences(&model, expect)
                            .into_iter()
                            .map(|what| format!("{id}: {what}")),
                    );
                }
                Err(error) => wrong.push(format!("{id}: not admitted: {error}")),
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    admitted
}

/// Crew: every refusal of admission in check order, and the controls of
/// `check_occupancy.py` (multiplicities, several initial states, violations,
/// deadlock, the orbit limit).
#[test]
fn crew_models_and_refusals_agree_with_python() {
    assert_eq!(replay(CREW), 24);
}

/// Machines, Arm, an eight-status wheel, escaped labels, a deep definition
/// chain, `TCommit` from 0 to 8193 managers and the shortest path to a
/// commit of `check_transaction_commit.py`.
#[test]
fn machines_tcommit_and_wide_models_agree_with_python() {
    assert_eq!(replay(MODELS), 21);
}

/// The refusals are checked in the Python engine's order: a model that
/// fails several checks is refused for the first.
#[test]
fn the_fixtures_cover_every_refusal_of_admission() {
    let reasons: BTreeSet<String> = [CREW, MODELS]
        .iter()
        .flat_map(|source| {
            let document: Value = serde_json::from_str(source).expect("fixture JSON");
            list(&document["cases"])
                .iter()
                .filter_map(|case| case[5].get("refusal").map(|reason| text(reason).to_owned()))
                .collect::<Vec<_>>()
        })
        .collect();
    for reason in [
        "bound exporter format",
        "configured symmetry changes labeled count scope",
        "state constraint",
        "ASSUME",
        "operator override",
        "expected one anonymous state table",
        "expected a configured table type invariant named Safer",
        "expected table type membership",
        "expected the unprimed state table",
        "expected FcnSet, found SetEnum",
        "expected a finite configured owner set",
        "expected untyped model-value owners",
        "owner uniqueness",
        "expected one to eight distinct literal string statuses",
        "ambiguous specification",
        "expected Init and always Next",
        "specification Init",
        "specification Next",
        "stuttering subscript must contain the state table",
        "expected a uniform initial assignment",
        "expected an initial table assignment",
        "initial table constructor arity",
        "literal outside the declared status domain",
        "expected one group of owner binders",
        "binder must use the complete owner domain",
        "owner binder arity",
        "expected a single action owner",
        "multiple action owners",
        "every action branch must assign the complete table once",
        "UNCHANGED subscript",
        "UNCHANGED must name the status table",
        "expected a single owner update to its original table",
        "status update must affect the bound owner",
        "owner identity must be a currently bound table index",
        "disjunctive action guard can carry witnesses",
        "existential action guard can carry witnesses",
        "nested or unsupported quantifier",
        "non-status predicate Implies",
        "expected an unprimed status lookup",
        "standard or dynamic operator",
        "recursive, local, standard or instantiated operator R",
        "operator parameter signature",
        "non-value argument",
        "expected at most 256 owner action branches",
        "bound expression expansion limit",
    ] {
        assert!(reasons.contains(reason), "no case is refused for: {reason}");
    }
}

fn bytes_of(runs: &Value) -> Vec<u8> {
    let mut bytes = Vec::new();
    for run in list(runs) {
        let piece: Vec<u8> = if run.get(2).is_some() {
            let hex = text(&run[0]);
            (0..hex.len())
                .step_by(2)
                .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).expect("hex"))
                .collect()
        } else {
            text(&run[0])
                .chars()
                .map(|character| u8::try_from(u32::from(character)).expect("one byte"))
                .collect()
        };
        for _ in 0..number(&run[1]) {
            bytes.extend_from_slice(&piece);
        }
    }
    bytes
}

/// Every answer of `occupancy_predicate.load`: the masks of a readable
/// file, relabeled when it lists the statuses in another order, or the
/// text of the error for the file limit, each decoding and JSON syntax
/// error, the nesting limit, duplicate fields, the format, the labels and
/// the masks.
#[test]
fn support_files_load_as_python_loads_them() {
    let support: Value = serde_json::from_str(SUPPORT).expect("fixture JSON");
    let model = Fixture::new(MODELS).admit(text(&support["model"]));
    let mut wrong = Vec::new();
    let mut reasons = BTreeSet::new();
    for case in list(&support["cases"]) {
        let bytes = bytes_of(&case[0]);
        let found = predicate::load(&model, &bytes);
        let expected = match &case[1] {
            Value::String(reason) => {
                // The kind of error: its text up to the position.
                reasons.insert(reason.split(':').next().unwrap_or_default().to_owned());
                Err(Error::refusal(reason.as_str()))
            }
            answer => Ok(masks(answer)),
        };
        if found != expected {
            let shown: String = String::from_utf8_lossy(&bytes).chars().take(120).collect();
            wrong.push(format!("{shown:?}: {found:?}, not {expected:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    for reason in [
        "support predicate exceeds the file limit",
        "support predicate nesting limit",
        "duplicate support predicate field",
        "unsupported support predicate format",
        "support predicate status labels differ",
        "invalid or duplicate support mask",
        "Expecting value",
        "Extra data",
        "Expecting property name enclosed in double quotes",
        "Expecting ',' delimiter",
        "Expecting '",
        "Unterminated string starting at",
        "Invalid control character at",
        "Invalid \\escape",
        "Invalid \\uXXXX escape",
        "Exceeds the limit (8000 digits) for integer string conversion",
        "'utf-8' codec can't decode byte 0x",
        "'utf-8' codec can't decode bytes in position",
        "'utf-16-le' codec can't decode byte 0x",
        "'utf-16-be' codec can't decode byte 0x",
        "'utf-32-le' codec can't decode byte 0x",
        "'utf-32-le' codec can't decode bytes in position",
        "'utf-32-be' codec can't decode bytes in position",
    ] {
        assert!(
            reasons.iter().any(|found| found.starts_with(reason)),
            "no file fails with: {reason}"
        );
    }
}

fn tcommit(fixture: &Fixture, managers: usize) -> Source {
    let constants = json!({"constants": [{"owners": ["r", 1, managers]}]});
    source::admit(&fixture.input("TCommit", &constants), "TCTypeOK").expect("TCommit")
}

fn count(row: &dive_symbolic::Row, key: &str) -> BigInt {
    row.get(key)
        .and_then(Json::as_int)
        .cloned()
        .expect("a count")
}

/// `check_transaction_commit.expected`: no manager has committed and each is
/// working, prepared or aborted, or all are prepared or committed; the two
/// regions share the all-prepared state. Each manager can prepare, abort
/// from two statuses, and commit once every other has prepared.
#[test]
fn tcommit_counts_follow_the_closed_form() {
    let fixture = Fixture::new(MODELS);
    for managers in [0_usize, 1, 2, 3, 4, 5, 64, 300] {
        let model = tcommit(&fixture, managers);
        let (row, trace) = search(&model, 1_000_000, &Limits::default()).expect("a search");
        assert!(trace.is_none());
        let n = BigInt::from(managers);
        let power = u32::try_from(managers).expect("a small power");
        let (three, two) = (BigInt::from(3).pow(power), BigInt::from(2).pow(power));
        let (distinct, generated, depth) = if managers == 0 {
            (BigInt::from(1), BigInt::from(1), BigInt::from(1))
        } else {
            (&three + &two - 1, 1 + &n * (&three + &two / 2), 2 * &n + 1)
        };
        assert_eq!(count(&row, "distinct"), distinct, "{managers} managers");
        assert_eq!(count(&row, "generated"), generated, "{managers} managers");
        assert_eq!(count(&row, "depth"), depth, "{managers} managers");
        assert_eq!(
            count(&row, "occupancies"),
            (&n + 2) * (&n + 1) / 2 + &n,
            "{managers} managers"
        );
        assert_eq!(
            row.get("distinct_decimal").and_then(Json::as_str),
            Some(distinct.to_string().as_str())
        );
        assert_eq!(
            row.get("generated_decimal").and_then(Json::as_str),
            Some(generated.to_string().as_str())
        );
    }
    let model = tcommit(&fixture, 3);
    let (row, _) = search(&model, 1_000_000, &Limits::default()).expect("a search");
    assert_eq!(
        row.dumps().as_deref(),
        Ok(
            r#"{"verdict": "success", "distinct": 34, "generated": 94, "distinct_decimal": "34", "generated_decimal": "94", "depth": 7, "occupancies": 13, "invariants": ["TCTypeOK", "TCConsistent"]}"#
        )
    );
}

/// A support proof needs the bound owner set only for which supports are
/// feasible, so it has no owner limit; the exact search does.
#[test]
fn proofs_have_no_owner_limit() {
    let fixture = Fixture::new(MODELS);
    let proof = predicate::closure(&tcommit(&fixture, 3)).expect("a closure");
    for managers in [1, 2, 5, 8193, 100_000] {
        let model = tcommit(&fixture, managers);
        assert_eq!(predicate::verify(&model, &proof), Ok(None));
        let own = predicate::closure(&model).expect("a closure");
        assert_eq!(predicate::verify(&model, &own), Ok(None));
    }
    let empty = tcommit(&fixture, 0);
    assert_eq!(
        predicate::verify(&empty, &proof),
        Ok(Some("Init inclusion".to_owned()))
    );
    assert_eq!(predicate::closure(&empty), Ok(vec![0]));
    assert_eq!(
        search(&tcommit(&fixture, 8193), 1_000_000, &Limits::default()),
        Err(Error::refusal("exact search owner count exceeds 8192"))
    );
    let mut outside = proof.clone();
    outside.push(16);
    assert_eq!(
        predicate::verify(&tcommit(&fixture, 3), &outside),
        Err(Error::Bug(
            "support mask outside the status domain".to_owned()
        ))
    );
}

/// The cancel hook is polled once per layer and every few thousand
/// vectors.
#[test]
fn a_search_stops_when_cancelled() {
    let fixture = Fixture::new(MODELS);
    let model = tcommit(&fixture, 64);
    let cancelled = Limits::default().with_cancel(Arc::new(|| true));
    assert_eq!(
        search(&model, 1_000_000, &cancelled),
        Err(Error::Stopped(StopReason::Cancelled))
    );
    let polls = Arc::new(AtomicUsize::new(0));
    let counter = Arc::clone(&polls);
    let later = Limits::default().with_cancel(Arc::new(move || {
        counter.fetch_add(1, Ordering::Relaxed) == 40
    }));
    assert_eq!(
        search(&model, 1_000_000, &later),
        Err(Error::Stopped(StopReason::Cancelled))
    );
    assert_eq!(polls.load(Ordering::Relaxed), 41);
}

/// A support file over the limit is not written.
#[test]
fn a_support_file_over_the_limit_is_a_stop() {
    let label = "x".repeat(predicate::MAX_BYTES);
    let module = format!(
        "---- MODULE Long ----\nCONSTANT Ids\nVARIABLE st\n\
         Bounds == st \\in [Ids -> {{\"{label}\"}}]\n\
         Init == st = [i \\in Ids |-> \"{label}\"]\n\
         Next == UNCHANGED st\n====\n"
    );
    let analysis = dive_sema::analyze_source("Long.tla", &module, &dive_sema::Options::default());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("a lowered module"));
    let body = |name: &str| ir.def(ir.root_def(name).expect("a definition")).body;
    let doc = json!({
        "assumptions": [], "check_deadlock": false, "constants": [{"set": [{"model": "a"}]}],
        "constraints": [], "explicit_deadlock": false, "format": "dive-symbolic-input-v3",
        "init": body("Init"), "invariants": [["Bounds", body("Bounds")]], "next": body("Next"),
        "overrides": {}, "profile": "tlc", "specification": null, "symmetry": null,
        "ir": serde_json::to_value(&*ir).expect("IR as JSON"),
    });
    let input: SymbolicInput = serde_json::from_value(doc).expect("a document");
    let model = source::admit(&input, "Bounds").expect("an admitted model");
    let closure = predicate::closure(&model).expect("a closure");
    assert_eq!(closure, [1]);
    assert_eq!(
        predicate::store(&model, &closure),
        Err(budget("support predicate exceeds the file limit"))
    );
}

fn mask_of(counts: &[usize]) -> u128 {
    counts
        .iter()
        .enumerate()
        .filter(|(_, count)| **count != 0)
        .fold(0, |mask, (class, _)| mask | 1 << class)
}

/// Every way to hand `total` owners out to `classes` statuses.
fn populations(total: usize, classes: usize) -> Vec<Vec<usize>> {
    if classes == 1 {
        return vec![vec![total]];
    }
    (0..=total)
        .flat_map(|first| {
            populations(total - first, classes - 1)
                .into_iter()
                .map(move |mut rest| {
                    rest.insert(0, first);
                    rest
                })
        })
        .collect()
}

/// `check_occupancy_predicate.check_projection`: for every population of up
/// to eight owners over up to five statuses and every move, the supports the
/// explicit successors have are exactly the ones `successors` gives for
/// the population's support.
#[test]
fn successors_project_every_small_population() {
    for classes in 1..=5 {
        for size in 0..=8 {
            let mut concrete: BTreeMap<(u128, usize, usize), BTreeSet<u128>> = BTreeMap::new();
            for counts in populations(size, classes) {
                for old in (0..classes).filter(|old| counts[*old] != 0) {
                    for new in 0..classes {
                        let mut after = counts.clone();
                        after[old] -= 1;
                        after[new] += 1;
                        concrete
                            .entry((mask_of(&counts), old, new))
                            .or_default()
                            .insert(mask_of(&after));
                    }
                }
            }
            for ((before, old, new), expected) in concrete {
                let step = Move {
                    source: Some(old),
                    target: Some(new),
                    count: 1,
                };
                assert_eq!(
                    successors(size, before, &[step]),
                    expected,
                    "{size} owners, support {before:#b}, {old} to {new}"
                );
            }
        }
    }
}

proptest! {
    /// The same projection at any size. Which supports a move can lead to
    /// depends only on whether the owner leaves its status empty, so two
    /// explicit populations with the given support decide it: one with
    /// every spare owner in the source status, and one with every spare
    /// owner in another occupied status when there is one.
    #[test]
    fn successors_project_populations_of_any_size(
        occupied in proptest::collection::btree_set(0_usize..8, 1..=8),
        spare in prop_oneof![Just(0_usize), 1_usize..5, 5_usize..10_000],
        pick in any::<proptest::sample::Index>(),
        target in 0_usize..8,
        count in 1_u64..4,
    ) {
        let occupied: Vec<usize> = occupied.into_iter().collect();
        let source = occupied[pick.index(occupied.len())];
        let total = occupied.len() + spare;
        let before = occupied.iter().fold(0_u128, |mask, status| mask | 1 << status);
        let elsewhere = occupied.iter().copied().find(|status| *status != source);
        let mut expected = BTreeSet::new();
        for crowded in [Some(source), elsewhere].into_iter().flatten() {
            let mut counts = [0_usize; 8];
            for status in &occupied {
                counts[*status] = 1;
            }
            counts[crowded] += spare;
            prop_assert_eq!(mask_of(&counts), before);
            counts[source] -= 1;
            counts[target] += 1;
            expected.insert(mask_of(&counts));
        }
        let step = Move { source: Some(source), target: Some(target), count };
        prop_assert_eq!(successors(total, before, &[step]), expected);
        // A stutter keeps the support, with or without an owner.
        let stutter = [
            Move { source: Some(source), target: Some(source), count },
            Move { source: None, target: None, count },
        ];
        prop_assert_eq!(successors(total, before, &stutter), BTreeSet::from([before]));
    }
}
