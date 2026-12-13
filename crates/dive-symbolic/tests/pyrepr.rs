//! `pyrepr` and `pyjson` against `CPython`'s own text.
//!
//! `fixtures/make_python_text.py` writes `fixtures/python-text.json` and
//! documents its fields. The same script answers generated inputs for
//! `live_python_agrees`, which is ignored by default and needs `python3` on
//! `PATH`:
//!
//! ```sh
//! cargo test -p dive-symbolic --test pyrepr -- --ignored
//! ```

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::cmp::Ordering;
use std::io::Write as _;
use std::process::{Command, Stdio};

use dive_symbolic::Error;
use dive_symbolic::pyjson::{self, Json, Style};
use dive_symbolic::pyrepr::{self, Interner, Key};
use num_bigint::BigInt;
use proptest::prelude::*;
use serde_json::{Value, json};

const VECTORS: &str = include_str!("fixtures/python-text.json");
const GENERATOR: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/make_python_text.py"
);

fn list(value: &Value) -> &[Value] {
    value.as_array().expect("a list")
}

fn text(value: &Value) -> &str {
    value.as_str().expect("a string")
}

fn positions(value: &Value) -> Vec<usize> {
    list(value)
        .iter()
        .map(|item| usize::try_from(item.as_u64().expect("a position")).expect("a position"))
        .collect()
}

fn keys(value: &Value) -> Vec<Key> {
    list(value).iter().map(key).collect()
}

/// A key in the generator's input form.
fn key(enc: &Value) -> Key {
    if let Some(name) = enc.as_str() {
        return Key::Model(name.to_owned());
    }
    let (tag, body) = enc
        .as_object()
        .and_then(|object| object.iter().next())
        .expect("a tagged key");
    match tag.as_str() {
        "s" => Key::Str(text(body).to_owned()),
        "i" => Key::Int(body.as_i64().expect("an i64")),
        "b" => Key::Bool(body.as_bool().expect("a bool")),
        "p" => Key::Padding(usize::try_from(body.as_u64().expect("an index")).expect("an index")),
        "r" => Key::Record(
            list(body)
                .iter()
                .map(|field| (text(&field[0]).to_owned(), key(&field[1])))
                .collect(),
        ),
        "t" => Key::Tuple(keys(body)),
        "u" => Key::Subset(keys(body)),
        other => panic!("unknown key tag {other}"),
    }
}

fn key_input(key: &Key) -> Value {
    let all = |items: &[Key]| items.iter().map(key_input).collect::<Vec<_>>();
    match key {
        Key::Model(name) => json!(name),
        Key::Str(text) => json!({"s": text}),
        Key::Int(number) => json!({"i": number}),
        Key::BigInt(_) => panic!("the generator draws 64-bit integers only"),
        Key::Bool(flag) => json!({"b": flag}),
        Key::Padding(index) => json!({"p": index}),
        Key::Record(fields) => {
            let fields: Vec<Value> = fields
                .iter()
                .map(|(name, item)| json!([name, key_input(item)]))
                .collect();
            json!({"r": fields})
        }
        Key::Tuple(items) => json!({"t": all(items)}),
        Key::Subset(items) => json!({"u": all(items)}),
    }
}

/// A JSON value in the generator's input form.
fn value(enc: &Value) -> Json {
    match enc {
        Value::Null => Json::Null,
        Value::Bool(flag) => Json::Bool(*flag),
        Value::String(text) => Json::Str(text.clone()),
        Value::Object(object) => {
            let (tag, body) = object.iter().next().expect("a tagged value");
            match tag.as_str() {
                "i" => Json::Int(text(body).parse::<BigInt>().expect("an integer")),
                "f" => Json::Float(float(body)),
                "a" => Json::Array(list(body).iter().map(value).collect()),
                "o" => Json::object(
                    list(body)
                        .iter()
                        .map(|member| (text(&member[0]), value(&member[1]))),
                ),
                other => panic!("unknown value tag {other}"),
            }
        }
        other => panic!("unexpected value {other}"),
    }
}

fn value_input(value: &Json) -> Value {
    match value {
        Json::Null => Value::Null,
        Json::Bool(flag) => json!(flag),
        Json::Str(text) => json!(text),
        Json::Int(number) => json!({"i": number.to_string()}),
        Json::Float(number) => json!({"f": float_input(*number)}),
        Json::Array(items) => json!({"a": items.iter().map(value_input).collect::<Vec<_>>()}),
        Json::Object(members) => {
            let members: Vec<Value> = members
                .iter()
                .map(|(name, member)| json!([name, value_input(member)]))
                .collect();
            json!({"o": members})
        }
    }
}

fn float(bits: &Value) -> f64 {
    f64::from_bits(u64::from_str_radix(text(bits), 16).expect("sixteen hex digits"))
}

fn float_input(number: f64) -> String {
    format!("{:016x}", number.to_bits())
}

/// The positions of `items` in `sorted(items, key=repr)` order.
fn order<T>(items: &[T], repr: impl Fn(&T) -> Result<String, Error>) -> Vec<usize> {
    pyrepr::sort_by_repr(items.iter().enumerate(), |(_, item)| repr(item))
        .expect("printable keys")
        .into_iter()
        .map(|(position, _)| position)
        .collect()
}

fn dumps(value: &Json, style: Style) -> String {
    pyjson::dumps_with(value, style).expect("text")
}

fn check_strings(case: &[Value]) {
    let subject = text(&case[0]);
    let model = pyrepr::repr(&Key::Model(subject.to_owned()));
    // A live Python with another Unicode version answers null for a text
    // above U+00FF; the committed vectors come from the pinned 3.11.
    if let Some(expected) = case[1].as_str() {
        assert_eq!(pyrepr::str_repr(subject).as_deref(), Ok(expected));
        assert_eq!(model.as_deref(), Ok(expected));
    }
    assert_eq!(pyjson::string(subject), text(&case[2]));
    let subject = Json::from(subject);
    assert_eq!(dumps(&subject, Style::ROW), text(&case[2]));
    assert_eq!(dumps(&subject, Style::UTF8), text(&case[3]));
}

fn check_keys(case: &[Value]) {
    let subject = key(&case[0]);
    assert_eq!(pyrepr::repr(&subject).as_deref(), Ok(text(&case[1])));
    assert_eq!(dumps(&subject.to_json(), Style::ROW), text(&case[2]));
}

fn check_orders(case: &[Value]) {
    let subjects = keys(&case[0]);
    let expected = positions(&case[1]);
    assert_eq!(order(&subjects, pyrepr::repr), expected, "{subjects:?}");
    let in_order: Vec<Key> = expected.iter().map(|at| subjects[*at].clone()).collect();
    assert_eq!(pyrepr::sorted(subjects.clone()).as_ref(), Ok(&in_order));
    for pair in in_order.windows(2) {
        let found = pyrepr::compare(&pair[0], &pair[1]);
        let equal = pair[0] == pair[1];
        assert_eq!(
            found,
            Ok(if equal {
                Ordering::Equal
            } else {
                Ordering::Less
            })
        );
    }
    let mut interner = Interner::new();
    let mut ids: Vec<_> = subjects
        .iter()
        .map(|subject| interner.intern(subject).expect("printable keys"))
        .collect();
    interner.sort(&mut ids);
    let by_id: Vec<Key> = ids
        .iter()
        .map(|id| interner.key(*id).expect("an interned key").clone())
        .collect();
    assert_eq!(by_id, in_order);
}

fn check_paths(case: &[Value]) {
    let paths: Vec<Vec<Key>> = list(&case[0]).iter().map(keys).collect();
    let mut found: Vec<usize> = (0..paths.len()).collect();
    let reprs: Vec<Vec<String>> = paths
        .iter()
        .map(|path| pyrepr::path_reprs(path).expect("printable keys"))
        .collect();
    found.sort_by(|left, right| reprs[*left].cmp(&reprs[*right]));
    assert_eq!(found, positions(&case[1]), "{paths:?}");
}

fn check_coords(case: &[Value]) {
    let coords: Vec<(Vec<Key>, Key)> = list(&case[0])
        .iter()
        .map(|coord| (keys(&coord[0]), key(&coord[1])))
        .collect();
    let repr = |(path, member): &(Vec<Key>, Key)| pyrepr::coord_repr(path, member);
    let reprs: Vec<String> = coords
        .iter()
        .map(|coord| repr(coord).expect("printable keys"))
        .collect();
    let expected: Vec<&str> = list(&case[1]).iter().map(text).collect();
    assert_eq!(reprs, expected);
    assert_eq!(order(&coords, repr), positions(&case[2]));
    let sorted = pyrepr::sort_by_repr(coords, repr).expect("printable keys");
    let payload = Json::Array(
        sorted
            .iter()
            .map(|(path, member)| pyrepr::coord_json(path, member))
            .collect(),
    );
    assert_eq!(dumps(&payload, Style::ROW), text(&case[3]));
}

fn check_floats(case: &[Value]) {
    let subject = float(&case[0]);
    assert_eq!(pyjson::float_repr(subject), text(&case[1]), "{}", case[0]);
    assert_eq!(dumps(&Json::Float(subject), Style::ROW), text(&case[2]));
}

fn check_json(case: &[Value]) {
    let subject = value(&case[0]);
    assert_eq!(pyjson::dumps(&subject).as_deref(), Ok(text(&case[1])));
    assert_eq!(dumps(&subject, Style::SORTED), text(&case[2]));
    assert_eq!(dumps(&subject, Style::COMPACT), text(&case[3]));
    assert_eq!(
        pyjson::pack(&subject).as_deref(),
        Ok(text(&case[4]).as_bytes())
    );
    assert_eq!(dumps(&subject, Style::UTF8), text(&case[5]));
    let canonical = pyjson::dumps_with(&subject, Style::CANONICAL);
    match case[6].as_str() {
        Some(expected) => assert_eq!(canonical.as_deref(), Ok(expected)),
        None => assert_eq!(
            canonical,
            Err(Error::refusal(
                "Out of range float values are not JSON compliant"
            ))
        ),
    }
}

type Check = fn(&[Value]);

/// The sections of the generator's answers and what checks a case of each.
const SECTIONS: [(&str, Check); 7] = [
    ("strings", check_strings),
    ("keys", check_keys),
    ("orders", check_orders),
    ("paths", check_paths),
    ("coords", check_coords),
    ("floats", check_floats),
    ("json", check_json),
];

/// Compares every answer of the generator with the port and returns how many
/// cases it compared.
fn check(answers: &Value) -> usize {
    let mut cases = 0;
    for (name, each) in SECTIONS {
        for case in list(&answers[name]) {
            each(list(case));
            cases += 1;
        }
    }
    cases
}

#[test]
fn the_cpython_vectors_are_reproduced() {
    let answers: Value = serde_json::from_str(VECTORS).expect("the vector file");
    assert_eq!(check(&answers), 906);
}

#[test]
fn repr_order_is_a_string_order() {
    let model = |name: &str| Key::Model(name.to_owned());
    let sorted = pyrepr::sorted([
        Key::Tuple(Vec::new()),
        Key::Int(2),
        model("p2"),
        Key::Bool(true),
        Key::Int(10),
        model("p10"),
        Key::Str("a".to_owned()),
        model("p1"),
    ]);
    let expected = [
        model("p1"),
        model("p10"),
        model("p2"),
        Key::Bool(true),
        Key::Int(10),
        Key::Int(2),
        Key::Str("a".to_owned()),
        Key::Tuple(Vec::new()),
    ];
    assert_eq!(sorted.as_deref(), Ok(expected.as_slice()));
}

#[test]
fn three_to_the_256_is_exact() {
    let number = BigInt::from(3).pow(256);
    let expected = "139008452377144732764939786789661303114218850808529137991604824430036072629766435941001769154109609521811665540548899435521";
    assert_eq!(pyjson::dumps(&Json::Int(number)).as_deref(), Ok(expected));
}

#[test]
fn names_above_latin_1_follow_python_3_11() {
    // repr() on CPython 3.11 (Unicode 14.0.0).
    for (text, expected) in [
        ("a\u{101}", "'a\u{101}'"),
        ("\u{20ac}", "'\u{20ac}'"),
        ("\u{4e2d}\u{6587}", "'\u{4e2d}\u{6587}'"),
        ("\u{ad}", r"'\xad'"),
        ("\u{200b}", r"'\u200b'"),
        ("\u{2028}\u{2029}", r"'\u2028\u2029'"),
        ("\u{3000}", r"'\u3000'"),
        ("\u{feff}", r"'\ufeff'"),
        ("\u{378}", r"'\u0378'"),
        ("\u{e000}", r"'\ue000'"),
        ("\u{ffff}", r"'\uffff'"),
        ("\u{1f600}", "'\u{1f600}'"),
        ("\u{10000}", "'\u{10000}'"),
        ("\u{e0001}", r"'\U000e0001'"),
        ("\u{10ffff}", r"'\U0010ffff'"),
        ("it's \u{200b}", r#""it's \u200b""#),
    ] {
        assert_eq!(pyrepr::str_repr(text).as_deref(), Ok(expected), "{text:?}");
    }
    let nested = Key::Record(vec![("f".to_owned(), Key::Model("\u{1f600}".to_owned()))]);
    assert_eq!(
        pyrepr::repr(&nested).as_deref(),
        Ok("('record', (('f', '\u{1f600}'),))")
    );
    // A printable character above U+00FF sorts by its code point, after
    // every Latin-1 character; an escaped one sorts by its backslash.
    let model = |name: &str| Key::Model(name.to_owned());
    let (above, escaped, latin, plain) = (
        model("\u{101}"),
        model("\u{200b}"),
        model("\u{ff}"),
        model("a"),
    );
    let keys = pyrepr::sorted([above.clone(), escaped.clone(), latin.clone(), plain.clone()]);
    assert_eq!(keys, Ok(vec![escaped, plain, latin, above]));
    let mut interner = Interner::new();
    let id = interner.intern(&model("\u{e0001}")).expect("a repr");
    assert_eq!(interner.repr(id), Some(r"'\U000e0001'"));
}

/// `src/pyrepr/printable.rs` is what `make_printable.py` writes on the
/// pinned Python 3.11.
#[test]
#[ignore = "needs CPython 3.11 as python3 on PATH"]
fn printable_table_is_current() {
    let generator = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/make_printable.py"
    );
    let status = Command::new("python3")
        .args(["-I", generator, "--check"])
        .status()
        .expect("python3 runs");
    assert!(status.success());
}

fn latin_1() -> impl Strategy<Value = String> {
    let character = prop_oneof![
        proptest::char::range('\0', '\u{ff}'),
        proptest::sample::select(vec!['\'', '"', '\\', 'a', '1'])
    ];
    proptest::collection::vec(character, 0..6).prop_map(String::from_iter)
}

fn any_key() -> impl Strategy<Value = Key> {
    let leaf = prop_oneof![
        latin_1().prop_map(Key::Model),
        latin_1().prop_map(Key::Str),
        any::<i64>().prop_map(Key::Int),
        (-20_i64..20).prop_map(Key::Int),
        any::<bool>().prop_map(Key::Bool),
        (0_usize..5000).prop_map(Key::Padding),
    ];
    leaf.prop_recursive(4, 24, 4, |inner| {
        prop_oneof![
            proptest::collection::vec((latin_1(), inner.clone()), 0..4).prop_map(Key::Record),
            proptest::collection::vec(inner.clone(), 0..4).prop_map(Key::Tuple),
            proptest::collection::vec(inner, 0..4).prop_map(Key::Subset),
        ]
    })
}

#[allow(
    clippy::cast_precision_loss,
    reason = "the rounded value is the float under test"
)]
fn any_float() -> impl Strategy<Value = f64> {
    prop_oneof![
        // Values midway between two shortest candidates.
        ((1_u64 << 50)..(1 << 53), 0_u32..4)
            .prop_map(|(whole, quarters)| whole as f64 + f64::from(quarters) / 4.0),
        (1_000_000_000_000_000_u64..10_000_000_000_000_000, 1_i32..8)
            .prop_map(|(digits, exponent)| (digits * 10 + 5) as f64 * 10_f64.powi(exponent)),
        any::<u64>().prop_map(f64::from_bits),
        any::<f64>(),
        (any::<u32>(), -330_i32..310)
            .prop_map(|(digits, exponent)| f64::from(digits) * 10_f64.powi(exponent)),
        (0_u32..10_000_000, 0_i32..7)
            .prop_map(|(digits, places)| f64::from(digits) / 10_f64.powi(places)),
    ]
}

fn any_value() -> impl Strategy<Value = Json> {
    let leaf = prop_oneof![
        Just(Json::Null),
        any::<bool>().prop_map(Json::Bool),
        any::<String>().prop_map(Json::Str),
        latin_1().prop_map(Json::Str),
        any::<i128>().prop_map(|number| Json::Int(number.into())),
        (any::<i128>(), 0_u32..400)
            .prop_map(|(number, shift)| Json::Int(BigInt::from(number) << shift)),
        any_float().prop_map(Json::Float),
    ];
    leaf.prop_recursive(4, 24, 4, |inner| {
        prop_oneof![
            proptest::collection::vec(inner.clone(), 0..4).prop_map(Json::Array),
            proptest::collection::vec((any::<String>(), inner.clone()), 0..4)
                .prop_map(Json::object),
            proptest::collection::vec((latin_1(), inner), 0..4).prop_map(Json::object),
        ]
    })
}

fn python_answers(inputs: &Value) -> Option<Value> {
    let mut child = Command::new("python3")
        .args(["-I", GENERATOR, "--answer"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .ok()?;
    let mut stdin = child.stdin.take().expect("a pipe");
    let request = inputs.to_string();
    let writer = std::thread::spawn(move || stdin.write_all(request.as_bytes()));
    let output = child.wait_with_output().expect("python3 ran");
    writer
        .join()
        .expect("the writer finished")
        .expect("python3 read its input");
    assert!(output.status.success(), "the generator failed");
    Some(serde_json::from_slice(&output.stdout).expect("the generator's answers"))
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 96,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    #[ignore = "differential against a live python3; run with --ignored"]
    fn live_python_agrees(
        strings in proptest::collection::vec(prop_oneof![any::<String>(), latin_1()], 0..12),
        subjects in proptest::collection::vec(any_key(), 0..12),
        paths in proptest::collection::vec(proptest::collection::vec(any_key(), 1..4), 0..8),
        floats in proptest::collection::vec(any_float(), 0..24),
        values in proptest::collection::vec(any_value(), 0..8),
    ) {
        let key_inputs: Vec<Value> = subjects.iter().map(key_input).collect();
        let path_inputs: Vec<Value> = paths
            .iter()
            .map(|path| json!(path.iter().map(key_input).collect::<Vec<_>>()))
            .collect();
        let coord_inputs: Vec<Value> = path_inputs
            .iter()
            .zip(key_inputs.iter().cycle())
            .map(|(path, member)| json!([path, member]))
            .collect();
        let inputs = json!({
            "strings": strings,
            "keys": key_inputs,
            "orders": [key_inputs],
            "paths": [path_inputs],
            "coords": if key_inputs.is_empty() { json!([]) } else { json!([coord_inputs]) },
            "floats": floats.iter().copied().map(float_input).collect::<Vec<_>>(),
            "json": values.iter().map(value_input).collect::<Vec<_>>(),
        });
        let Some(answers) = python_answers(&inputs) else {
            // No python3 on PATH: the committed vectors are the check.
            return Ok(());
        };
        check(&answers);
    }
}
