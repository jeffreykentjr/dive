//! Predicate files (slice E5a) and direct induction (slice E5b):
//! `dive_symbolic::predicate` against the Python engine's `induction.py`.
//!
//! `fixtures/predicate.json` is what `induction.py` wrote and read on CUDD
//! (a frozen record; its generator was removed with the Python engine). Every file Python
//! wrote is written here byte for byte, every file Python read reads to the
//! same function (its re-encoding is Python's), every refusal Python words
//! on purpose has Python's text, and the limits hold at the limit, one
//! below and one above. The node lists of the Python preview under
//! `crates/dive-api/tests/fixtures/symbolic-formats/` read and re-encode
//! byte for byte too.
//!
//! The session tests at the end run `--prove-inductive`,
//! `--verify-predicate` and `--write-predicate` through
//! [`Session::step`] on small specifications: each failed obligation of
//! `induction.verify` in its order (`Init inclusion`, an invariant's name,
//! `deadlock`, `Next closure`), a written predicate verified again, a file
//! refused by name, and the 2048-bit limit of direct induction.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use dive_bdd::Var;
use dive_ir::Ir;
use dive_symbolic::bdd::{Bdd, Bit, Manager};
use dive_symbolic::induction::{INIT_INCLUSION, NEXT_CLOSURE};
use dive_symbolic::predicate::{
    self, FILE_LIMIT, INVALID_EDGE, MAX_BYTES, MAX_DEPTH, MAX_INT_DIGITS, MAX_NODES, NODE_LIMIT,
    UNKNOWN_BIT, UNSUPPORTED,
};
use dive_symbolic::{
    Constant, Error, Flow, InputFormat, Json, Limits, Mode, NamedExpr, Options, Session, Status,
    Step, SymbolicInput, formats,
};
use num_bigint::BigInt;
use serde_json::Value;
use sha2::{Digest as _, Sha256};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fixture() -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/predicate.json");
    serde_json::from_str(&std::fs::read_to_string(path).expect("the fixture")).expect("JSON")
}

fn number(value: &Value) -> usize {
    usize::try_from(value.as_u64().expect("a number")).expect("small")
}

fn width(case: &Value) -> u32 {
    u32::try_from(number(&case["width"])).expect("a width")
}

fn text<'a>(case: &'a Value, field: &str) -> &'a str {
    case[field].as_str().expect("text")
}

/// The fixture value as the engine's JSON. Every object in the fixture's
/// receipts lists its members in sorted order, which is the order
/// `serde_json` gives them.
fn json(value: &Value) -> Json {
    match value {
        Value::Null => Json::Null,
        Value::Bool(flag) => Json::Bool(*flag),
        Value::Number(number) => number.as_i64().map_or_else(
            || Json::Float(number.as_f64().expect("a float")),
            |int| Json::Int(BigInt::from(int)),
        ),
        Value::String(text) => Json::from(text.as_str()),
        Value::Array(items) => Json::Array(items.iter().map(json).collect()),
        Value::Object(members) => {
            Json::object(members.iter().map(|(key, item)| (key.clone(), json(item))))
        }
    }
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("hex"))
        .collect()
}

/// Runs the fixture's program (the `ops` of `cudd-counts.json`) in `m`: one
/// function per op, levels as the session numbers its variables.
fn build(m: &mut Manager, ops: &[Value]) -> Result<Vec<Bdd>, Error> {
    let mut built: Vec<Bdd> = Vec::with_capacity(ops.len());
    for op in ops {
        let op = op.as_array().expect("an op");
        let arg = |position: usize| -> &Bdd { &built[number(&op[position])] };
        let variable = |m: &mut Manager, level: usize| match Bit::of(Var::new(
            u32::try_from(level).expect("a level"),
        )) {
            (bit, false) => m.current(bit),
            (bit, true) => m.next(bit),
        };
        let f = match op[0].as_str().expect("an op name") {
            "T" => m.constant(true),
            "v" => variable(m, number(&op[1]))?,
            "!" => m.not(arg(1))?,
            "&" => m.and(arg(1), arg(2))?,
            "|" => m.or(arg(1), arg(2))?,
            "^" => m.xor(arg(1), arg(2))?,
            "=" => m.equiv(arg(1), arg(2))?,
            "?" => m.ite(arg(1), arg(2), arg(3))?,
            "P" => {
                let range = op[1].as_array().expect("a range");
                let (first, end, stride) =
                    (number(&range[0]), number(&range[1]), number(&range[2]));
                let mut parity = m.constant(false);
                for level in (first..end).step_by(stride).rev() {
                    let bit = variable(m, level)?;
                    parity = m.xor(&bit, &parity)?;
                }
                parity
            }
            other => panic!("unknown op {other}"),
        };
        built.push(f);
    }
    Ok(built)
}

fn session() -> (Value, Manager, Vec<Bdd>) {
    let fixture = fixture();
    assert_eq!(number(&fixture["max_bytes"]), MAX_BYTES);
    assert_eq!(number(&fixture["max_nodes"]), MAX_NODES);
    let mut m = Manager::new(&Limits::default()).expect("a manager");
    let functions = build(&mut m, fixture["ops"].as_array().expect("ops")).expect("functions");
    (fixture, m, functions)
}

fn refusal(case: &Value) -> Option<String> {
    case["error"]
        .as_array()
        .map(|error| error[1].as_str().expect("a message").to_owned())
}

#[test]
fn python_files_are_written_byte_for_byte() -> Result<(), Error> {
    let (fixture, m, functions) = session();
    let cases = fixture["written"].as_array().expect("cases");
    assert!(cases.len() >= 15);
    for case in cases {
        let f = &functions[number(&case["f"])];
        let receipt = (!case["receipt"].is_null()).then(|| json(&case["receipt"]));
        let written = predicate::file(&m, width(case), f, receipt.as_ref())?;
        assert_eq!(
            String::from_utf8_lossy(&written),
            text(case, "file"),
            "{}",
            case["name"]
        );
    }
    Ok(())
}

#[test]
fn each_engine_reads_the_others_file() -> Result<(), Error> {
    // Rust writes what Python writes (above), so Python reads each Rust
    // file as its own. Here Rust reads each Python file back to the very
    // function, with its receipt.
    let (fixture, mut m, functions) = session();
    for case in fixture["written"].as_array().expect("cases") {
        let name = &case["name"];
        let (states, receipt) =
            predicate::load_signed(&mut m, width(case), text(case, "file").as_bytes())?;
        assert_eq!(states, functions[number(&case["f"])], "{name}");
        let expected = Some(json(&case["receipt"])).filter(|receipt| *receipt != Json::Null);
        assert_eq!(receipt, expected, "{name}");
    }
    Ok(())
}

#[test]
fn python_node_limits_hold_on_encoding() {
    let (fixture, m, functions) = session();
    for case in fixture["encoded"].as_array().expect("cases") {
        let f = &functions[number(&case["f"])];
        let encoded = predicate::encode(&m, width(case), f, number(&case["max_nodes"]));
        match refusal(case) {
            None => assert!(encoded.is_ok(), "{}: {encoded:?}", case["name"]),
            Some(text) => assert_eq!(encoded, Err(Error::refusal(text)), "{}", case["name"]),
        }
    }
}

/// The refusals Python words on purpose; any other Python exception is an
/// accident of its runtime, and the Rust engine names it
/// (E5a in docs/developer/symbolic-port-differences.md).
const DELIBERATE: &[&str] = &[
    FILE_LIMIT,
    NODE_LIMIT,
    UNSUPPORTED,
    INVALID_EDGE,
    UNKNOWN_BIT,
];

/// The Rust refusal of each file Python refuses by accident.
const ACCIDENTAL: &[(&str, &str)] = &[
    (
        "nodes-string",
        "malformed predicate file: a node is not three entries",
    ),
    (
        "not-json",
        "unreadable predicate file: expecting a member name in double quotes at character 1",
    ),
    (
        "empty",
        "unreadable predicate file: expecting a value at character 0",
    ),
    (
        "trailing-data",
        "unreadable predicate file: extra data at character 64",
    ),
    (
        "trailing-comma",
        "unreadable predicate file: expecting a member name in double quotes at character 58",
    ),
    (
        "leading-zero",
        "unreadable predicate file: expecting ',' at character 57",
    ),
    (
        "control-character",
        "unreadable predicate file: invalid control character at character 36",
    ),
    (
        "bad-escape",
        "unreadable predicate file: invalid \\escape at character 36",
    ),
    (
        "bad-unicode",
        "unreadable predicate file: not UTF-8, UTF-16 or UTF-32 text",
    ),
    (
        "odd-utf16",
        "unreadable predicate file: not UTF-8, UTF-16 or UTF-32 text",
    ),
    (
        "long-integer",
        "unreadable predicate file: an integer of more than 4300 digits",
    ),
    (
        "deep-nesting",
        "unreadable predicate file: nesting deeper than 1000 levels",
    ),
    ("list-document", "malformed predicate file: not an object"),
    ("string-document", "malformed predicate file: not an object"),
    ("number-document", "malformed predicate file: not an object"),
    ("no-format", "malformed predicate file: no \"format\""),
    ("no-nodes", "malformed predicate file: no \"nodes\""),
    ("no-root", "malformed predicate file: no \"root\""),
    (
        "nodes-number",
        "malformed predicate file: \"nodes\" has no length",
    ),
    (
        "nodes-null",
        "malformed predicate file: \"nodes\" has no length",
    ),
    (
        "node-short",
        "malformed predicate file: a node is not three entries",
    ),
    (
        "node-long",
        "malformed predicate file: a node is not three entries",
    ),
    (
        "node-number",
        "malformed predicate file: a node is not three entries",
    ),
    (
        "node-null",
        "malformed predicate file: a node is not three entries",
    ),
    (
        "nodes-long-string",
        "malformed predicate file: a node is not three entries",
    ),
];

/// Python refuses these by its recursion limit; Rust reads them
/// (E5a deep-read in docs/developer/symbolic-port-differences.md).
const DEEPER: &[&str] = &["deeper-than-python"];

#[test]
fn python_files_read_as_python_reads_them() -> Result<(), Error> {
    let (fixture, mut m, _) = session();
    let cases = fixture["read"].as_array().expect("cases");
    let mut deliberate = std::collections::BTreeSet::new();
    let mut accidental = 0;
    for case in cases {
        let name = text(case, "name");
        let input = unhex(text(case, "input"));
        let width = width(case);
        let loaded = predicate::load_signed(&mut m, width, &input);
        match refusal(case) {
            None => {
                let (states, receipt) = loaded?;
                let written = predicate::file(&m, width, &states, None)?;
                assert_eq!(
                    String::from_utf8_lossy(&written),
                    text(case, "file"),
                    "{name}"
                );
                let expected = Some(json(&case["receipt"])).filter(|r| *r != Json::Null);
                assert_eq!(receipt, expected, "{name}");
            }
            Some(text) if DELIBERATE.contains(&text.as_str()) => {
                assert_eq!(loaded, Err(Error::refusal(text.clone())), "{name}");
                deliberate.insert(text);
            }
            Some(_) if DEEPER.contains(&name) => {
                let (states, _) = loaded?;
                assert!(m.is_true(&states), "{name}");
            }
            Some(python) => {
                let rust = ACCIDENTAL
                    .iter()
                    .find(|(case, _)| *case == name)
                    .unwrap_or_else(|| panic!("{name}: Python raised {python}, Rust has no entry"))
                    .1;
                assert_eq!(loaded, Err(Error::refusal(rust)), "{name}: Python {python}");
                accidental += 1;
            }
        }
    }
    assert_eq!(accidental, ACCIDENTAL.len());
    // Every deliberate read refusal is in the corpus (the node limit is
    // the writer's).
    assert_eq!(deliberate.len(), DELIBERATE.len() - 2);
    assert!(!deliberate.contains(NODE_LIMIT));
    Ok(())
}

fn digest(data: &[u8]) -> (usize, String) {
    let hash = Sha256::digest(data);
    (
        data.len(),
        format!("{:064x}", num_bigint::BigUint::from_bytes_be(&hash)),
    )
}

fn expected_digest(case: &Value) -> (usize, String) {
    (number(&case["length"]), text(case, "sha256").to_owned())
}

/// A document of `count` copies of the node `[0,-1,1]`, rooted at the first.
fn copies(count: usize) -> Vec<u8> {
    let mut doc = br#"{"format": "finite-state-predicate-v1", "nodes": ["#.to_vec();
    for index in 0..count {
        if index > 0 {
            doc.extend_from_slice(b", ");
        }
        doc.extend_from_slice(b"[0, -1, 1]");
    }
    doc.extend_from_slice(br#"], "root": 2}"#);
    doc
}

#[test]
fn limits_hold_one_below_at_and_one_above() -> Result<(), Error> {
    let (fixture, mut m, _) = session();
    let x = m.current(Bit(0))?;
    let small = br#"{"format": "finite-state-predicate-v1", "nodes": [], "root": 1}"#;
    let plain_receipt = |pad: &str| Json::object([("pad", Json::from(pad))]);
    let receipt_bytes = predicate::file(&m, 1, &x, Some(&plain_receipt("")))?.len();
    let mut kinds = std::collections::BTreeSet::new();
    for case in fixture["limits"].as_array().expect("cases") {
        let name = text(case, "name");
        let kind = text(case, "kind");
        kinds.insert(kind.to_owned());
        let expected = refusal(case).map(Error::refusal);
        match kind {
            "read" => {
                let size = number(&case["size"]);
                let mut data = small.to_vec();
                data.resize(size, b' ');
                let loaded = predicate::load_signed(&mut m, 1, &data).map(|_| ());
                assert_eq!(loaded, expected.map_or(Ok(()), Err), "{name}");
            }
            "decode" => {
                let doc = predicate::read(&copies(number(&case["count"])))?;
                let decoded = predicate::decode(
                    &mut m,
                    1,
                    &doc,
                    number(&case["max_nodes"]),
                    formats::PREDICATE,
                );
                assert_eq!(decoded.map(|_| ()), expected.map_or(Ok(()), Err), "{name}");
            }
            "nodes" => {
                let loaded = predicate::load_signed(&mut m, 1, &copies(number(&case["count"])))
                    .and_then(|(states, _)| predicate::file(&m, 1, &states, None));
                match expected {
                    None => assert_eq!(digest(&loaded?), expected_digest(case), "{name}"),
                    Some(error) => assert_eq!(loaded, Err(error), "{name}"),
                }
            }
            "receipt" => {
                let pad = "x".repeat(number(&case["size"]) - receipt_bytes);
                let written = predicate::file(&m, 1, &x, Some(&plain_receipt(&pad)))?;
                assert_eq!(digest(&written), expected_digest(case), "{name}");
            }
            "chain" => {
                let count = number(&case["count"]);
                let names = (0..count).map(|bit| format!("b{bit}"));
                let mut wide = Manager::with_bits(names, &Limits::default())?;
                let mut chain = wide.constant(true);
                for bit in (0..u32::try_from(count).expect("a width")).rev() {
                    let var = wide.current(Bit(bit))?;
                    chain = wide.and(&var, &chain)?;
                }
                let width = u32::try_from(count).expect("a width");
                let written = predicate::file(&wide, width, &chain, None);
                match expected {
                    None => assert_eq!(digest(&written?), expected_digest(case), "{name}"),
                    Some(error) => assert_eq!(written, Err(error), "{name}"),
                }
            }
            other => panic!("unknown limit kind {other}"),
        }
    }
    assert_eq!(kinds.len(), 5);
    Ok(())
}

#[test]
fn reader_limits_hold_one_below_at_and_one_above() -> Result<(), Error> {
    let mut m = Manager::new(&Limits::default())?;
    let nested = |depth: usize| {
        let mut doc =
            br#"{"format":"finite-state-predicate-v1","nodes":[],"root":1,"deep":"#.to_vec();
        doc.extend(std::iter::repeat_n(b'[', depth - 1));
        doc.extend(std::iter::repeat_n(b']', depth - 1));
        doc.push(b'}');
        doc
    };
    // The document object is the first level.
    for depth in [MAX_DEPTH - 1, MAX_DEPTH] {
        let (states, _) = predicate::load_signed(&mut m, 0, &nested(depth))?;
        assert!(m.is_true(&states), "{depth}");
    }
    assert_eq!(
        predicate::load_signed(&mut m, 0, &nested(MAX_DEPTH + 1)).map(|_| ()),
        Err(Error::refusal(format!(
            "unreadable predicate file: nesting deeper than {MAX_DEPTH} levels"
        )))
    );

    let digits = |count: usize| {
        format!(
            r#"{{"format":"finite-state-predicate-v1","nodes":[],"root":1,"n":-{}}}"#,
            "9".repeat(count)
        )
    };
    for count in [MAX_INT_DIGITS - 1, MAX_INT_DIGITS] {
        let doc = predicate::read(digits(count).as_bytes())?;
        let n = doc.get("n").and_then(Json::as_int).expect("an integer");
        assert_eq!(n.to_string().len(), count + 1);
    }
    assert_eq!(
        predicate::read(digits(MAX_INT_DIGITS + 1).as_bytes()),
        Err(Error::refusal(
            "unreadable predicate file: an integer of more than 4300 digits"
        ))
    );
    Ok(())
}

#[test]
fn the_reader_takes_python_numbers_and_names() -> Result<(), Error> {
    let doc = predicate::read(
        r#"{"a": [1E+400], "a": 3, "b": "😀\ud800x\u00e9\ud83d\ude00"}"#.as_bytes(),
    )?;
    // A repeated member keeps its first position and its last value.
    assert_eq!(doc.get("a"), Some(&Json::from(3_i64)));
    assert_eq!(
        doc.get("b").and_then(Json::as_str),
        Some("\u{1f600}\u{fffd}x\u{e9}\u{1f600}")
    );
    let Json::Object(members) = &doc else {
        panic!("an object")
    };
    assert_eq!(members.keys().collect::<Vec<_>>(), ["a", "b"]);
    let Json::Array(numbers) =
        predicate::read(br"[1E+400, -1e-400, -0.0, 0.5e1, -Infinity, 12, -0, NaN]")?
    else {
        panic!("an array")
    };
    assert_eq!(numbers[0], Json::Float(f64::INFINITY));
    assert!(matches!(numbers[1], Json::Float(zero) if zero == 0.0 && zero.is_sign_negative()));
    assert!(matches!(numbers[2], Json::Float(zero) if zero == 0.0 && zero.is_sign_negative()));
    assert_eq!(numbers[3], Json::Float(5.0));
    assert_eq!(numbers[4], Json::Float(f64::NEG_INFINITY));
    assert_eq!(numbers[5], Json::from(12_i64));
    assert_eq!(numbers[6], Json::from(0_i64));
    assert!(matches!(numbers[7], Json::Float(nan) if nan.is_nan()));
    Ok(())
}

fn preview(name: &str) -> Vec<u8> {
    std::fs::read(
        root()
            .join("crates/dive-api/tests/fixtures/symbolic-formats/python-preview")
            .join(name),
    )
    .expect("a preview file")
}

#[test]
fn preview_predicates_read_and_write_back_byte_for_byte() -> Result<(), Error> {
    // The source-tree preview's files are the previous version of this
    // format: a symbolic search's reach set over 3 bits, and a property
    // proof's predicate over its 6 support bits with a closure receipt.
    let mut m = Manager::new(&Limits::default())?;
    let raw = preview("predicate.json");
    let (states, receipt) = predicate::load_signed(&mut m, 3, &raw)?;
    assert_eq!(receipt, None);
    assert_eq!(predicate::file(&m, 3, &states, None)?, raw);

    let raw = preview("closure.json");
    let (states, receipt) = predicate::load_signed(&mut m, 6, &raw)?;
    let receipt = receipt.expect("a closure receipt");
    assert_eq!(predicate::file(&m, 6, &states, Some(&receipt))?, raw);
    // One bit fewer and the node list names a bit the model lacks.
    assert_eq!(
        predicate::load_signed(&mut m, 5, &raw).map(|_| ()),
        Err(Error::refusal(UNKNOWN_BIT))
    );
    Ok(())
}

// Direct induction through the session (slice E5b).

/// The lowered module of `source`, whose name is its third word.
fn lowered(source: &str) -> Arc<Ir> {
    let module = source.split_whitespace().nth(2).expect("a module name");
    let analysis = dive_sema::analyze_source(
        &format!("{module}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    Arc::new(dive_ir::lower(&analysis).expect("a lowered module"))
}

/// The document the exporter would write for `source` with these
/// constants, configured invariants and deadlock check; `Init` and `Next`
/// are the module's.
fn document(
    source: &str,
    constants: Vec<Constant>,
    invariants: &[&str],
    check_deadlock: bool,
) -> SymbolicInput {
    let ir = lowered(source);
    let body = |name: &str| {
        ir.def(ir.root_def(name).unwrap_or_else(|| panic!("no {name}")))
            .body
    };
    SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock,
        constants,
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body("Init"),
        invariants: invariants
            .iter()
            .map(|name| NamedExpr {
                name: (*name).to_owned(),
                expr: body(name),
            })
            .collect(),
        next: body("Next"),
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: None,
        ir: Arc::clone(&ir),
    }
}

/// One bit that alternates.
const FLIP: &str = r"---- MODULE Flip ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..1
Off == x = 0
Init == x = 0
Next == x' = 1 - x
====
";

/// One bit that is stuck once it is set.
const STUCK: &str = r"---- MODULE Stuck ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x = 0 /\ x' = 1
====
";

/// One revision in a fresh session.
fn step(doc: &SymbolicInput, options: &Options) -> Result<Step, Error> {
    Session::new(Limits::default()).step(doc, options)
}

fn inductive() -> Options {
    let mut options = Options::default();
    options.mode = Mode::ProveInductive;
    options
}

fn verifying(bytes: &[u8]) -> Options {
    let mut options = Options::default();
    options.verify_predicate = Some(bytes.to_vec());
    options
}

/// The `failed_obligation` of a proof row, checked against its `proof` and
/// the session's flow: an inconclusive proof stops with `unsupported`.
fn failed(step: &Step) -> Option<String> {
    let failed = match step.row.get("failed_obligation") {
        Some(Json::Str(name)) => Some(name.clone()),
        Some(Json::Null) => None,
        other => panic!("not a failed obligation: {other:?}"),
    };
    let (proof, flow) = if failed.is_some() {
        ("inconclusive", Flow::Stop(Status::Unsupported))
    } else {
        ("inductive-safety", Flow::Continue)
    };
    assert_eq!(step.row.get("proof"), Some(&Json::from(proof)));
    assert_eq!(step.flow, flow);
    assert!(step.finding.is_none() && step.predicate.is_none());
    failed
}

const TRUE_FILE: &[u8] = b"{\"format\":\"finite-state-predicate-v1\",\"nodes\":[],\"root\":1}\n";
const FALSE_FILE: &[u8] = b"{\"format\":\"finite-state-predicate-v1\",\"nodes\":[],\"root\":-1}\n";

#[test]
fn induction_reports_each_obligation_in_pythons_order() -> Result<(), Error> {
    // The invariants hold on every encoded state and are closed under Next.
    let doc = document(FLIP, Vec::new(), &["TypeInvariant"], false);
    assert_eq!(failed(&step(&doc, &inductive())?), None);
    // `Off` holds initially, but Next leaves it.
    let doc = document(FLIP, Vec::new(), &["TypeInvariant", "Off"], false);
    assert_eq!(
        failed(&step(&doc, &inductive())?),
        Some(NEXT_CLOSURE.to_owned())
    );
    // A supplied predicate is checked against the invariants first.
    assert_eq!(
        failed(&step(&doc, &verifying(TRUE_FILE))?),
        Some("Off".to_owned())
    );
    // And before both, it must contain Init.
    assert_eq!(
        failed(&step(&doc, &verifying(FALSE_FILE))?),
        Some(INIT_INCLUSION.to_owned())
    );
    // A state the predicate holds that has no successor is a deadlock.
    let doc = document(STUCK, Vec::new(), &["TypeInvariant"], true);
    assert_eq!(
        failed(&step(&doc, &inductive())?),
        Some("deadlock".to_owned())
    );
    let doc = document(STUCK, Vec::new(), &["TypeInvariant"], false);
    assert_eq!(failed(&step(&doc, &inductive())?), None);
    Ok(())
}

#[test]
fn the_row_of_a_proof_has_pythons_keys() -> Result<(), Error> {
    let doc = document(FLIP, Vec::new(), &["TypeInvariant", "Off"], false);
    let mut row = step(&doc, &inductive())?.row;
    row.envelope(formats::REPORT, "Flip.tla", "Flip.cfg")
        .seconds(0.5);
    assert_eq!(
        row.dumps()?,
        "{\"format\": \"dive-symbolic-report-v1\", \"module\": \"Flip.tla\", \"config\": \
         \"Flip.cfg\", \"proof\": \"inconclusive\", \"failed_obligation\": \"Next closure\", \
         \"seconds\": 0.5}"
    );
    Ok(())
}

#[test]
fn a_written_predicate_verifies_again() -> Result<(), Error> {
    let doc = document(FLIP, Vec::new(), &["TypeInvariant"], false);
    let mut options = Options::default();
    options.write_predicate = true;
    let written = step(&doc, &options)?
        .predicate
        .expect("the closed set of a successful search");
    // The reachable set is both states: closed, and it contains Init.
    assert_eq!(failed(&step(&doc, &verifying(&written))?), None);
    let doc = document(FLIP, Vec::new(), &["TypeInvariant", "Off"], false);
    assert_eq!(
        failed(&step(&doc, &verifying(&written))?),
        Some("Off".to_owned())
    );
    Ok(())
}

#[test]
fn a_predicate_file_is_refused_by_name() {
    let doc = document(FLIP, Vec::new(), &["TypeInvariant"], false);
    let oversized = vec![b' '; MAX_BYTES + 1];
    for (file, refusal) in [
        (
            &b"{\"format\":\"finite-state-predicate-v1\",\"nodes\":[],\"root\":2}"[..],
            INVALID_EDGE,
        ),
        (
            b"{\"format\":\"finite-state-predicate-v1\",\"nodes\":[[1,-1,1]],\"root\":2}",
            UNKNOWN_BIT,
        ),
        (
            b"{\"format\":\"other\",\"nodes\":[],\"root\":1}",
            UNSUPPORTED,
        ),
        (&oversized, FILE_LIMIT),
    ] {
        assert_eq!(
            step(&doc, &verifying(file)).map(|step| step.row),
            Err(Error::refusal(refusal))
        );
    }
}

/// `got \subseteq IDs` over `ids` model values: one state bit each.
fn receipts(ids: usize) -> SymbolicInput {
    let source = r"---- MODULE Receipts ----
CONSTANT IDs
VARIABLE got
TypeInvariant == got \subseteq IDs
Init == got = {}
Next == UNCHANGED got
====
";
    let members: Vec<Value> = (0..ids)
        .map(|id| serde_json::json!({ "model": format!("p{id}") }))
        .collect();
    document(
        source,
        vec![Constant::Value(serde_json::json!({ "set": members }))],
        &["TypeInvariant"],
        false,
    )
}

/// The refusal reason of a step that must be refused.
fn reason(refused: Result<Step, Error>) -> String {
    match refused {
        Err(Error::Refusal(reason)) => reason,
        other => panic!("not refused: {:?}", other.map(|step| step.row)),
    }
}

#[test]
fn direct_induction_proves_at_2048_bits_and_refuses_2049() -> Result<(), Error> {
    assert_eq!(failed(&step(&receipts(2048), &inductive())?), None);
    let refused = reason(step(&receipts(2049), &inductive()));
    assert!(
        refused.starts_with("finite layout exceeds 2048 state bits"),
        "{refused}"
    );
    Ok(())
}
