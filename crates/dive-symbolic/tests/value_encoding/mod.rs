//! The text the frozen `fixtures/value-ops.json` record was written in: a
//! Boolean function by content hash, node count and support, and an engine
//! value over such functions.

use dive_bdd::Var;
use dive_symbolic::Error;
use dive_symbolic::bdd::{Bdd, Manager};
use dive_symbolic::count::Identities;
use dive_symbolic::ordered::OrderedMap;
use dive_symbolic::pyjson::Json;
use dive_symbolic::pyrepr::{self, Key};
use dive_symbolic::value::{Enumeration, ListedFunction, Value};

fn name(manager: &Manager, var: Var) -> Result<&str, Error> {
    manager
        .name(var)
        .ok_or_else(|| Error::Bug("a diagram reads an unnamed bit".to_owned()))
}

/// The identity of `f` without a probe's memo: `"T"`, `"F"`, or its content
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a handle of another manager.
pub fn identity(
    identities: &mut Identities,
    manager: &mut Manager,
    f: &Bdd,
) -> Result<Json, Error> {
    if manager.is_true(f) {
        return Ok(Json::from("T"));
    }
    if manager.is_false(f) {
        return Ok(Json::from("F"));
    }
    let hash = identities.hex(manager, f)?;
    let nodes = manager.dag_size(f)?;
    let mut support = Vec::new();
    for var in manager.support(f)? {
        support.push(Json::from(name(manager, var)?));
    }
    Ok(Json::object([
        ("hash", Json::from(hash)),
        ("nodes", Json::from(nodes)),
        ("support", Json::Array(support)),
    ]))
}

/// The Python `repr` of each key: a layout path, the alternatives of a
/// scalar, the keys of the permuted model values.
///
/// # Errors
///
/// None: every key has a `repr`. The `Result` is kept for callers that
/// propagate it.
pub fn keys<'a>(keys: impl IntoIterator<Item = &'a Key>) -> Result<Json, Error> {
    let reprs: Result<Vec<Json>, Error> = keys
        .into_iter()
        .map(|key| pyrepr::repr(key).map(Json::from))
        .collect();
    Ok(Json::Array(reprs?))
}

/// `[[repr(key), function], ...]` in the map's own order.
fn keyed(manager: &mut Manager, items: &OrderedMap<Key, Bdd>) -> Result<Json, Error> {
    let mut pairs = Vec::with_capacity(items.len());
    for (key, condition) in items.iter() {
        pairs.push(Json::Array(vec![
            Json::from(pyrepr::repr(key)?),
            function(manager, condition)?,
        ]));
    }
    Ok(Json::Array(pairs))
}

/// `[[function, condition], ...]` of a set of functions.
fn listed(manager: &mut Manager, functions: &[ListedFunction]) -> Result<Json, Error> {
    let mut entries = Vec::with_capacity(functions.len());
    for member in functions {
        entries.push(Json::Array(vec![
            value(manager, &member.value)?,
            function(manager, &member.when)?,
        ]));
    }
    Ok(Json::object([("functions", Json::Array(entries))]))
}

/// An engine value: the protocol's `{"bdd": ...}`, `{"members": ...,
/// "enumeration": ...}`, `{"atom": ...}`, `{"function": ...}`,
/// `{"function_space": ...}`, `{"powerset": ...}` or `{"integer_update":
/// ...}`.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a
/// handle of another manager.
pub fn value(manager: &mut Manager, value: &Value) -> Result<Json, Error> {
    Ok(match value {
        Value::Bool(f) => Json::object([("bdd", function(manager, f)?)]),
        Value::Members(members) => Json::object([
            ("members", keyed(manager, &members.items)?),
            (
                "enumeration",
                Json::from(match members.enumeration {
                    Enumeration::Unproved => "UNPROVED",
                    Enumeration::Unique => "UNIQUE",
                    Enumeration::Reducible => "REDUCIBLE",
                }),
            ),
        ]),
        Value::Atom(atom) => Json::object([("atom", keyed(manager, &atom.0)?)]),
        Value::Functions(functions) => listed(manager, functions)?,
        Value::SparseSpace(space) => {
            let mut entries = Vec::with_capacity(space.0.len());
            for (key, options) in &space.0 {
                entries.push(Json::Array(vec![
                    Json::from(pyrepr::repr(key)?),
                    keys(options)?,
                ]));
            }
            Json::object([("sparse_space", Json::Array(entries))])
        }
        Value::Sparse(map) => {
            let mut entries = Vec::with_capacity(map.0.len());
            for (key, (guard, item)) in &map.0 {
                entries.push(Json::Array(vec![
                    Json::from(pyrepr::repr(key)?),
                    function(manager, guard)?,
                    self::value(manager, item)?,
                ]));
            }
            Json::object([("sparse", Json::Array(entries))])
        }
        Value::Function(map) => {
            let mut pairs = Vec::with_capacity(map.0.len());
            for (key, item) in map.0.iter() {
                pairs.push(Json::Array(vec![
                    Json::from(pyrepr::repr(key)?),
                    self::value(manager, item)?,
                ]));
            }
            Json::object([("function", Json::Array(pairs))])
        }
        Value::FunctionSpace(space) => Json::object([(
            "function_space",
            Json::Array(vec![
                self::value(manager, &space.domain)?,
                self::value(manager, &space.codomain)?,
            ]),
        )]),
        Value::PowerSet(set) => Json::object([("powerset", self::value(manager, &set.domain)?)]),
        Value::Sequence(sequence) => {
            let mut slots = Vec::with_capacity(sequence.slots.len());
            for slot in &sequence.slots {
                slots.push(self::value(manager, slot)?);
            }
            Json::object([(
                "sequence",
                Json::Array(vec![
                    Json::object([("atom", keyed(manager, &sequence.len.0)?)]),
                    Json::Array(slots),
                ]),
            )])
        }
        Value::SeqSpace(space) => Json::object([(
            "seq_space",
            Json::Array(vec![
                Json::from(space.capacity as u64),
                self::value(manager, &space.element)?,
            ]),
        )]),
        Value::RecordSpace(space) => {
            let mut fields = Vec::with_capacity(space.0.len());
            for (key, field) in &space.0 {
                fields.push(Json::Array(vec![
                    Json::from(pyrepr::repr(key)?),
                    self::value(manager, field)?,
                ]));
            }
            Json::object([("record_space", Json::Array(fields))])
        }
        Value::IntegerUpdate(update) => Json::object([(
            "integer_update",
            Json::Array(vec![
                Json::from(update.relative),
                Json::from(update.value.clone()),
            ]),
        )]),
    })
}

/// The identity of a Boolean function under fresh receipt identities.
pub fn function(manager: &mut Manager, f: &Bdd) -> Result<Json, Error> {
    identity(&mut Identities::receipt(), manager, f)
}
