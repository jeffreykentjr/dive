//! The value model's helpers against the Python engine on CUDD.
//!
//! `fixtures/value-ops.json` (a frozen record; its generator was removed with the Python engine) holds
//! what `SourceModel`'s `same`, `subset`, `contains`, `select`, `key`,
//! `static_set`, `boolean`, `bound_value`, `boolean_atom`, `literal` and
//! `integer` return or refuse over a table of values of every kind. The test
//! rebuilds each argument and compares the probe encoding of the result, or
//! the refusal text. Every refusal the helpers word is in that table; the
//! tests after it cover what the table cannot: shapes of JSON the Python
//! engine meets by accident, the dialect hooks, and the probe event.

mod value_encoding;

use value_encoding as encode;

use std::any::Any;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use dive_symbolic::bdd::{Bdd, Bit, Manager};
use dive_symbolic::dialect::{self, Base, Dialect};
use dive_symbolic::input::{InputFormat, SymbolicInput};
use dive_symbolic::model::{Cx, Model};
use dive_symbolic::pyrepr::{self, Key};
use dive_symbolic::value::{Atom, Enumeration, Function, IntegerUpdate, Members, Value};
use dive_symbolic::{Error, Limits, ops, pyjson};
use num_bigint::BigInt;
use serde_json::{Value as J, json};

const TABLE: &str = include_str!("fixtures/value-ops.json");

type Outcome<T> = Result<T, String>;

fn document() -> Outcome<SymbolicInput> {
    let analysis = dive_sema::analyze_source(
        "Flag.tla",
        "---- MODULE Flag ----\n\
         VARIABLE on\n\
         Init == on = \"no\"\n\
         Next == on' = IF on = \"no\" THEN \"yes\" ELSE \"no\"\n\
         ====\n",
        &dive_sema::Options::default(),
    );
    let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
    let body = |name: &str| {
        ir.root_def(name)
            .map(|def| ir.def(def).body)
            .ok_or_else(|| format!("no {name}"))
    };
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body("Init")?,
        invariants: Vec::new(),
        next: body("Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: None,
        ir,
    })
}

/// Runs `body` with a context over three state bits, `b0 .. b2`, under
/// `dialect`.
fn with_cx<T>(dialect: &dyn Dialect, body: impl FnOnce(&mut Cx<'_>) -> Outcome<T>) -> Outcome<T> {
    let limits = Limits::default();
    let mut manager = Manager::with_bits(["b0", "b1", "b2"], &limits).map_err(text)?;
    let doc = document()?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut cx = Cx::new(&doc.ir, &mut manager, &mut model, dialect, &limits);
    body(&mut cx)
}

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

fn list(value: &J) -> Outcome<&[J]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| format!("expected a list: {value}"))
}

fn guard(cx: &mut Cx<'_>, spec: &J) -> Outcome<Bdd> {
    if let Some(name) = spec.as_str() {
        return match name {
            "T" => Ok(cx.manager.constant(true)),
            "F" => Ok(cx.manager.constant(false)),
            "b0" => cx.manager.current(Bit(0)).map_err(text),
            "b1" => cx.manager.current(Bit(1)).map_err(text),
            "b2" => cx.manager.current(Bit(2)).map_err(text),
            _ => Err(format!("unknown guard {name}")),
        };
    }
    let parts = list(spec)?;
    let argument = |cx: &mut Cx<'_>, position: usize| {
        let part = parts.get(position).ok_or("a short guard")?;
        guard(cx, part)
    };
    let left = argument(cx, 1)?;
    match parts.first().and_then(J::as_str) {
        Some("!") => cx.manager.not(&left),
        Some("&") => {
            let right = argument(cx, 2)?;
            cx.manager.and(&left, &right)
        }
        Some("|") => {
            let right = argument(cx, 2)?;
            cx.manager.or(&left, &right)
        }
        _ => return Err(format!("unknown guard {spec}")),
    }
    .map_err(text)
}

fn key(spec: &J) -> Outcome<Key> {
    if let Some(name) = spec.as_str() {
        return Ok(Key::Model(name.to_owned()));
    }
    let malformed = || format!("malformed key {spec}");
    let [tag, body] = list(spec)? else {
        return Err(malformed());
    };
    Ok(match tag.as_str().ok_or_else(malformed)? {
        "int" => Key::Int(body.as_i64().ok_or_else(malformed)?),
        "string" => Key::Str(body.as_str().ok_or_else(malformed)?.to_owned()),
        "boolean" => Key::Bool(body.as_bool().ok_or_else(malformed)?),
        "padding" => Key::Padding(
            body.as_u64()
                .and_then(|code| usize::try_from(code).ok())
                .ok_or_else(malformed)?,
        ),
        "record" => Key::Record(
            list(body)?
                .iter()
                .map(|field| {
                    let [name, member] = list(field)? else {
                        return Err(malformed());
                    };
                    Ok((
                        name.as_str().ok_or_else(malformed)?.to_owned(),
                        key(member)?,
                    ))
                })
                .collect::<Outcome<_>>()?,
        ),
        "tuple" => Key::Tuple(list(body)?.iter().map(key).collect::<Outcome<_>>()?),
        "subset" => Key::Subset(list(body)?.iter().map(key).collect::<Outcome<_>>()?),
        _ => return Err(malformed()),
    })
}

fn guarded(cx: &mut Cx<'_>, pairs: &J) -> Outcome<Vec<(Key, Bdd)>> {
    let mut items = Vec::new();
    for pair in list(pairs)? {
        let [member, when] = list(pair)? else {
            return Err(format!("malformed pair {pair}"));
        };
        items.push((key(member)?, guard(cx, when)?));
    }
    Ok(items)
}

fn value(cx: &mut Cx<'_>, spec: &J) -> Outcome<Value> {
    let field = |name: &str| spec.get(name);
    if let Some(function) = field("bdd") {
        return Ok(Value::Bool(guard(cx, function)?));
    }
    if let Some(pairs) = field("atom") {
        return Ok(guarded(cx, pairs)?.into_iter().collect::<Atom>().into());
    }
    if let Some(pairs) = field("members") {
        let enumeration = match field("enumeration").and_then(J::as_str) {
            Some("UNPROVED") => Enumeration::Unproved,
            Some("UNIQUE") => Enumeration::Unique,
            Some("REDUCIBLE") => Enumeration::Reducible,
            other => return Err(format!("unknown enumeration {other:?}")),
        };
        return Ok(Members::new(guarded(cx, pairs)?, enumeration).into());
    }
    if let Some(pairs) = field("function") {
        let mut items = Vec::new();
        for pair in list(pairs)? {
            let [index, member] = list(pair)? else {
                return Err(format!("malformed pair {pair}"));
            };
            items.push((key(index)?, value(cx, member)?));
        }
        return Ok(items.into_iter().collect::<Function>().into());
    }
    if let Some(parts) = field("function_space") {
        let [domain, codomain] = list(parts)? else {
            return Err(format!("malformed function space {spec}"));
        };
        let domain = value(cx, domain)?;
        return Ok(Value::function_space(domain, value(cx, codomain)?));
    }
    if let Some(domain) = field("powerset") {
        return Ok(Value::powerset(value(cx, domain)?));
    }
    if let Some([relative, amount]) = field("integer_update").map(list).transpose()? {
        return Ok(Value::IntegerUpdate(IntegerUpdate {
            relative: relative.as_bool().ok_or("a flag")?,
            value: BigInt::from(amount.as_i64().ok_or("an amount")?),
        }));
    }
    Err(format!("unknown value {spec}"))
}

/// An outcome as the table writes it: `!` and the refusal, or `=` and the
/// result, or `#` and a digest of that when it is long.
fn outcome(result: Result<String, Error>) -> Outcome<String> {
    let written = match result {
        Ok(shown) => format!("={shown}"),
        Err(Error::Refusal(reason)) => format!("!{reason}"),
        Err(other) => return Err(format!("{other:?}")),
    };
    Ok(if written.len() > 96 {
        format!(
            "#{}",
            &dive_symbolic::formats::digest(written.as_bytes())[..24]
        )
    } else {
        written
    })
}

fn encoded(cx: &mut Cx<'_>, result: Result<Value, Error>) -> Outcome<String> {
    outcome(result.and_then(|value| {
        let json = encode::value(cx.manager, &value)?;
        pyjson::dumps(&json)
    }))
}

fn function(cx: &mut Cx<'_>, result: Result<Bdd, Error>) -> Outcome<String> {
    encoded(cx, result.map(Value::Bool))
}

/// The `same` cases of a two-element tuple and a function on `1..1`.
const UNEQUAL_LENGTHS: [&str; 2] = [
    r#"{"atom":[[["tuple",[["string","s"],["int",1]]],"T"]]}, {"function":[[["int",1],{"atom":[[["int",1],"T"]]}]]}"#,
    r#"{"function":[[["int",1],{"atom":[[["int",1],"T"]]}]]}, {"atom":[[["tuple",[["string","s"],["int",1]]],"T"]]}"#,
];

/// A set of sets against a powerset, which Python refused: the operation, the
/// positions of the operands in the table, and the answer.
const POWERSET_MEMBERS: [(&str, usize, usize, &str); 10] = [
    ("subset", 24, 52, r#"={"bdd": "T"}"#),
    ("subset", 24, 53, r#"={"bdd": "T"}"#),
    ("subset", 24, 54, r#"={"bdd": "T"}"#),
    ("subset", 32, 52, r#"={"bdd": "T"}"#),
    ("subset", 32, 53, "!incomparable finite values"),
    ("subset", 33, 52, "!incomparable finite values"),
    ("subset", 33, 53, r#"={"bdd": "T"}"#),
    ("contains", 24, 54, r#"={"bdd": "T"}"#),
    ("contains", 32, 54, r#"={"bdd": "T"}"#),
    ("contains", 33, 54, "!incomparable finite values"),
];

/// The four configured typed values declared in FIX2069. Keep both
/// Python's exact refusal and the new complete value encoding under test.
const TYPED_LITERALS: [(&str, &str); 4] = [
    (r#"{"model": "a_1"}"#, r#"={"atom": [["'a_1'", "T"]]}"#),
    (r#"{"model": "__x"}"#, r#"={"atom": [["'__x'", "T"]]}"#),
    (
        r#"{"model": "\u00e9_1"}"#,
        r#"={"atom": [["'\u00e9_1'", "T"]]}"#,
    ),
    (
        r#"{"set": [{"model": "a_1"}]}"#,
        r#"={"members": [["'a_1'", "T"]], "enumeration": "REDUCIBLE"}"#,
    ),
];

/// The members of a value that is one stored set, such as the field of a
/// record that holds `{1, 2}`.
fn stored_set(cx: &mut Cx<'_>, spec: &J) -> Outcome<Option<Value>> {
    let Some([J::Array(alternative)]) = spec.get("atom").and_then(J::as_array).map(Vec::as_slice)
    else {
        return Ok(None);
    };
    let [stored, J::String(when)] = alternative.as_slice() else {
        return Ok(None);
    };
    if when != "T" || stored.get(0).and_then(J::as_str) != Some("subset") {
        return Ok(None);
    }
    ops::bound_value(cx, &key(stored)?)
        .map(Some)
        .map_err(|error| format!("{error:?}"))
}

type Binary<T> = fn(&mut Cx<'_>, &Value, &Value) -> Result<T, Error>;

struct Table {
    json: J,
    failures: Vec<String>,
    refusals: BTreeSet<String>,
    checked: usize,
}

impl Table {
    fn rows(&self, name: &str) -> Outcome<&[J]> {
        list(self.json.get(name).ok_or_else(|| format!("no {name}"))?)
    }

    /// Compares one outcome with entry `position` of the table of `name`.
    fn check(&mut self, name: &str, position: usize, case: &str, found: &str) -> Outcome<()> {
        self.check_sets(name, position, case, found, None)
    }

    /// As [`Self::check`], where `members` is the answer for the same operands
    /// with each stored set given by its members. Declared difference: a
    /// set read from a record is that set, where Python refused it.
    fn check_sets(
        &mut self,
        name: &str,
        position: usize,
        case: &str,
        found: &str,
        members: Option<&str>,
    ) -> Outcome<()> {
        let index = self
            .rows(name)?
            .get(position)
            .and_then(J::as_u64)
            .and_then(|index| usize::try_from(index).ok())
            .ok_or_else(|| format!("{name} has no entry {position}"))?;
        let expected = self
            .rows("results")?
            .get(index)
            .and_then(J::as_str)
            .ok_or_else(|| format!("no result {index}"))?
            .to_owned();
        if let Some(reason) = expected.strip_prefix('!') {
            self.refusals.insert(reason.to_owned());
        }
        self.checked += 1;
        if name == "literal" && expected == "!typed model values" {
            assert!(TYPED_LITERALS.contains(&(case, found)), "{case}: {found}");
            return Ok(());
        }
        // Declared difference: a tuple and a function on `1..n` of another
        // length are unequal whatever they hold, where Python refused.
        let declared = name == "same"
            && UNEQUAL_LENGTHS.contains(&case)
            && expected == "!incomparable finite values"
            && found == r#"={"bdd": "F"}"#;
        let values = self.rows("values")?.len();
        let declared = declared
            || (expected == "!subset of non-set"
                && POWERSET_MEMBERS.iter().any(|&(op, i, j, answer)| {
                    op == name && i * values + j == position && answer == found
                }));
        // The set's answer, or its refusal by the name the members have.
        let answered = !found.starts_with('!')
            || (expected == "!mixed-type equality" && found == "!incomparable finite values");
        let declared =
            declared || (expected.starts_with('!') && answered && members == Some(found));
        if expected != found && !declared {
            self.failures
                .push(format!("{name}({case}): Python {expected}, Rust {found}"));
        }
        Ok(())
    }
}

/// Every refusal the Python engine words in the ported range.
const REFUSALS: &[&str] = &[
    "configured value outside model-value or finite set fragment",
    "expected a Boolean expression",
    "expected a ground model value",
    "function-space element kind",
    "incomparable finite values",
    "integer outside the nominal TLC range",
    "membership kind",
    "mixed-type IF",
    "mixed-type equality",
    "nonconstant domain",
    "set membership requires a finite family of sets",
    "set-valued element with state-dependent members",
    "subset of non-set",
    "symbolic function index or binder element",
    "tuple components must have finite scalar values",
    "typed model values",
    "unsupported configuration value",
    "varying function domain",
];

#[test]
#[allow(
    clippy::too_many_lines,
    reason = "one pass over the tables of one fixture"
)]
fn the_helpers_return_and_refuse_what_the_python_engine_does() -> Outcome<()> {
    let mut table = Table {
        json: serde_json::from_str(TABLE).map_err(|error| error.to_string())?,
        failures: Vec::new(),
        refusals: BTreeSet::new(),
        checked: 0,
    };
    let json = table.json.clone();
    let specs = |name: &str| -> Outcome<Vec<J>> {
        Ok(list(json.get(name).ok_or_else(|| format!("no {name}"))?)?.to_vec())
    };
    with_cx(&Base, |cx| {
        let guard_specs = specs("guards")?;
        let value_specs = specs("values")?;
        let mut values = Vec::new();
        for spec in &value_specs {
            values.push(value(cx, spec)?);
        }
        let count = values.len();
        let mut sets = Vec::new();
        for spec in &value_specs {
            sets.push(stored_set(cx, spec)?);
        }
        // The operands with their stored sets given by members, if any is one.
        let by_members = |i: usize, j: usize| {
            (sets[i].is_some() || sets[j].is_some()).then(|| {
                (
                    sets[i].as_ref().unwrap_or(&values[i]),
                    sets[j].as_ref().unwrap_or(&values[j]),
                )
            })
        };
        let binary: [(&str, Binary<Bdd>); 3] = [
            ("same", ops::same),
            ("subset", ops::subset),
            ("contains", ops::contains),
        ];
        for (i, left) in values.iter().enumerate() {
            for (j, right) in values.iter().enumerate() {
                let case = format!("{}, {}", value_specs[i], value_specs[j]);
                let position = i * count + j;
                for (name, op) in binary {
                    let found = op(cx, left, right);
                    let found = function(cx, found)?;
                    let members = match by_members(i, j) {
                        Some((left, right)) => {
                            let found = op(cx, left, right);
                            Some(function(cx, found)?)
                        }
                        None => None,
                    };
                    table.check_sets(name, position, &case, &found, members.as_deref())?;
                }
            }
        }
        for (s, selector) in specs("selectors")?.iter().enumerate() {
            let selector = selector
                .as_u64()
                .and_then(|index| usize::try_from(index).ok())
                .and_then(|index| guard_specs.get(index))
                .ok_or("a selector")?;
            let cond = guard(cx, selector)?;
            for (i, left) in values.iter().enumerate() {
                for (j, right) in values.iter().enumerate() {
                    let case = format!("{selector}, {}, {}", value_specs[i], value_specs[j]);
                    let found = ops::select(cx, &cond, left, right);
                    let found = encoded(cx, found)?;
                    let members = match by_members(i, j) {
                        Some((left, right)) => {
                            let found = ops::select(cx, &cond, left, right);
                            Some(encoded(cx, found)?)
                        }
                        None => None,
                    };
                    let position = (s * count + i) * count + j;
                    table.check_sets("select", position, &case, &found, members.as_deref())?;
                }
            }
        }
        for (i, argument) in values.iter().enumerate() {
            let case = value_specs[i].to_string();
            let found = outcome(ops::key(cx, argument).and_then(|key| pyrepr::repr(&key)))?;
            table.check("key", i, &case, &found)?;
            let found = outcome(
                ops::static_set(cx, argument)
                    .and_then(|keys| encode::keys(&keys))
                    .and_then(|keys| pyjson::dumps(&keys)),
            )?;
            table.check("static_set", i, &case, &found)?;
            let found = ops::boolean(cx, argument);
            let found = function(cx, found)?;
            table.check("boolean", i, &case, &found)?;
        }
        for (i, spec) in specs("keys")?.iter().enumerate() {
            let found = ops::bound_value(cx, &key(spec)?);
            let found = encoded(cx, found)?;
            table.check("bound_value", i, &spec.to_string(), &found)?;
        }
        for (i, spec) in guard_specs.iter().enumerate() {
            let argument = guard(cx, spec)?;
            let found = ops::boolean_atom(cx, &argument);
            let found = encoded(cx, found)?;
            table.check("boolean_atom", i, &spec.to_string(), &found)?;
        }
        for (i, spec) in specs("literals")?.iter().enumerate() {
            let source = spec.as_str().ok_or("a literal")?;
            let configured: J = serde_json::from_str(source).map_err(|error| error.to_string())?;
            let found = ops::literal(cx, &configured);
            let found = encoded(cx, found)?;
            table.check("literal", i, source, &found)?;
        }
        for (i, spec) in specs("integers")?.iter().enumerate() {
            let source = spec.as_str().ok_or("an integer")?;
            let number: BigInt = source.parse().map_err(|_| "a decimal integer")?;
            let found = outcome(
                ops::integer(&number, cx.model.doc.profile).and_then(|key| pyrepr::repr(&key)),
            )?;
            table.check("integer", i, source, &found)?;
        }
        Ok(())
    })?;
    assert!(table.checked > 13_000, "only {} cases", table.checked);
    assert!(
        table.failures.is_empty(),
        "{} of {} cases differ:\n{}",
        table.failures.len(),
        table.checked,
        table.failures[..table.failures.len().min(12)].join("\n")
    );
    let covered: Vec<&str> = table.refusals.iter().map(String::as_str).collect();
    assert_eq!(covered, REFUSALS);
    Ok(())
}

fn refusal<T>(result: Result<T, Error>) -> Outcome<String> {
    match result {
        Err(Error::Refusal(reason)) => Ok(reason),
        Err(other) => Err(format!("{other:?}")),
        Ok(_) => Err("no refusal".to_owned()),
    }
}

/// The Python engine meets these by accident: `{"model": 5}` is an
/// `AttributeError`, `{"set": 5}` a `TypeError`, and a string or an object
/// in place of the list of members is read as its characters or keys. The
/// exporter writes none of them.
#[test]
fn a_malformed_configured_value_is_refused_by_name() -> Outcome<()> {
    with_cx(&Base, |cx| {
        for malformed in [
            json!({"model": 5}),
            json!({"model": null}),
            json!({"model": ["a"]}),
            json!({"set": 5}),
            json!({"set": "ab"}),
            json!({"set": {"a": 1}}),
            json!({"set": [1, {"model": 5}]}),
        ] {
            assert_eq!(
                refusal(ops::literal(cx, &malformed))?,
                "unsupported configuration value",
                "{malformed}"
            );
        }
        Ok(())
    })
}

/// TLC's typed model values are told by the second UTF-16 unit, as the
/// Python engine reads it; a character outside the basic plane is two.
#[test]
fn a_typed_model_value_is_told_by_its_second_utf16_unit() -> Outcome<()> {
    with_cx(&Base, |cx| {
        for (name, typed) in [
            ("a_\u{1F600}", true),
            ("\u{1F600}_", false),
            ("\u{1F600}_x", false),
            ("\u{4e2d}_x", true),
            ("\u{4e2d}_", false),
        ] {
            let read = ops::literal(cx, &json!({"model": name}));
            let read = read.map_err(text)?;
            let expected = ops::atom(cx, &Key::Model(name.to_owned())).map_err(text)?;
            assert_eq!(read, expected, "{name}");
            let other = ops::atom(cx, &Key::Int(7)).map_err(text)?;
            let equal = ops::same(cx, &read, &other);
            if typed {
                assert_eq!(
                    refusal(equal)?,
                    "typed model value compared outside its type",
                    "{name}"
                );
            } else {
                assert!(cx.manager.is_false(&equal.map_err(text)?), "{name}");
            }
        }
        Ok(())
    })
}

#[test]
fn a_literal_nested_past_the_depth_limit_is_refused() -> Outcome<()> {
    // The default limit needs the engine's stack.
    dive_symbolic::limits::on_engine_stack(|| {
        with_cx(&Base, |cx| {
            let mut nested = json!(1);
            for _ in 0..=cx.limits.depth_limit {
                nested = json!({"set": [nested]});
            }
            assert_eq!(
                refusal(ops::literal(cx, &nested))?,
                "expression nesting exceeds the depth limit"
            );
            Ok(())
        })
    })
    .map_err(text)?
}

#[test]
fn a_configured_set_is_reducible_and_a_chosen_set_is_unproved() -> Outcome<()> {
    with_cx(&Base, |cx| {
        let configured = ops::literal(cx, &json!({"set": [2, 1, 2]})).map_err(text)?;
        let Value::Members(set) = &configured else {
            return Err(format!("{configured:?}"));
        };
        assert_eq!(set.enumeration, Enumeration::Reducible);
        assert_eq!(
            set.items.keys().collect::<Vec<_>>(),
            [&Key::Int(2), &Key::Int(1)]
        );
        let cond = cx.manager.current(Bit(0)).map_err(text)?;
        let chosen = ops::select(cx, &cond, &configured, &configured).map_err(text)?;
        let Value::Members(chosen) = chosen else {
            return Err("a set".to_owned());
        };
        assert_eq!(chosen.enumeration, Enumeration::Unproved);
        assert_eq!(chosen.items, set.items);
        Ok(())
    })
}

/// A dialect whose hooks answer for scalars: every two scalars are equal,
/// and a powerset is the Boolean false.
struct Hooked;

impl Dialect for Hooked {
    fn kind(&self) -> &'static str {
        "source"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn same(&self, cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Option<Bdd>, Error> {
        Ok(match (left, right) {
            (Value::Atom(_), Value::Atom(_)) => Some(cx.manager.constant(true)),
            _ => None,
        })
    }

    fn boolean(&self, cx: &mut Cx<'_>, value: &Value) -> Result<Option<Bdd>, Error> {
        Ok(match value {
            Value::PowerSet(_) => Some(cx.manager.constant(false)),
            _ => None,
        })
    }
}

/// The Python methods call `self.same` and `self.boolean`, so a subclass's
/// override also sees the members of a compound value.
#[test]
fn compound_values_reach_the_dialect_hooks() -> Outcome<()> {
    with_cx(&Hooked, |cx| {
        let truth = cx.manager.constant(true);
        let scalar = |number| Value::from(Atom::from_iter([(Key::Int(number), truth.clone())]));
        let cells = |number| {
            Value::from(Function::from_iter([
                (Key::Int(1), scalar(number)),
                (Key::Int(2), scalar(number + 1)),
            ]))
        };
        let (left, right) = (cells(1), cells(5));
        assert_eq!(ops::same(cx, &left, &right).map_err(text)?, truth);
        let domain = Value::from(Members::new(
            [(Key::Int(1), truth.clone()), (Key::Int(2), truth.clone())],
            Enumeration::Reducible,
        ));
        // What is not a Boolean expression is read through `boolean`.
        let subsets = Value::powerset(domain);
        let equal = ops::same(cx, &subsets, &subsets).map_err(text)?;
        assert_eq!(equal, truth);
        let chosen = ops::select(cx, &truth, &subsets, &subsets).map_err(text)?;
        assert_eq!(chosen, Value::Bool(cx.manager.constant(false)));
        Ok(())
    })?;
    // Without the hooks the same comparisons differ and refuse.
    with_cx(&Base, |cx| {
        let truth = cx.manager.constant(true);
        let cell = |number| {
            let scalar = Value::from(Atom::from_iter([(Key::Int(number), truth.clone())]));
            Value::from(Function::from_iter([(Key::Int(1), scalar)]))
        };
        let equal = dialect::same(cx, &cell(1), &cell(5)).map_err(text)?;
        assert_eq!(equal, cx.manager.constant(false));
        Ok(())
    })
}
