//! The encodings every stage shares: a Boolean function, an engine value and
//! a bit map, as the protocol's "Encodings" section defines them.
//!
//! An emitter builds its fields with these functions and writes no encoding
//! of its own, so every area reports the same identity for the same diagram:
//!
//! ```
//! use dive_symbolic::bdd::{Bit, Manager};
//! use dive_symbolic::probe::{Silent, encode};
//! use dive_symbolic::{Error, Limits, pyjson};
//!
//! # fn main() -> Result<(), Error> {
//! let mut m = Manager::new(&Limits::default())?;
//! let x = m.current(Bit(0))?;
//! let truth = m.constant(true);
//! let mut probe = Silent;
//! assert_eq!(pyjson::dumps(&encode::function(&mut m, &mut probe, &truth)?)?, r#""T""#);
//! let map = encode::bits(&mut m, &mut probe, [(Bit(0).next(), &x)])?;
//! assert!(pyjson::dumps(&map)?.starts_with(r#"[["b0_next", {"hash": ""#));
//! # Ok(())
//! # }
//! ```

use std::collections::HashMap;

use dive_bdd::{BddNode, Var};

use crate::bdd::{Bdd, Manager};
use crate::count::Identities;
use crate::error::Error;
use crate::model::Bits;
use crate::ordered::OrderedMap;
use crate::probe::Probe;
use crate::pyjson::Json;
use crate::pyrepr::{self, Key};
use crate::value::{Enumeration, Value};

fn name(manager: &Manager, var: Var) -> Result<&str, Error> {
    manager
        .name(var)
        .ok_or_else(|| Error::Bug("a diagram reads an unnamed bit".to_owned()))
}

/// The identity of `f` without a probe's memo: `"T"`, `"F"`, or its content
/// hash, node count and support by level. [`function`] is what an emitter
/// calls; this is what a [`Probe`] implements it with.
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

/// The reference numbers of the regular nodes of a dumped diagram.
struct Numbering {
    ids: HashMap<Bdd, i64>,
}

impl Numbering {
    fn regular(manager: &mut Manager, edge: &Bdd) -> Result<(Bdd, bool), Error> {
        if manager.is_complemented(edge)? {
            Ok((manager.not(edge)?, true))
        } else {
            Ok((edge.clone(), false))
        }
    }

    fn reference(&self, manager: &mut Manager, edge: &Bdd) -> Result<i64, Error> {
        let (node, complemented) = Self::regular(manager, edge)?;
        let id = *self
            .ids
            .get(&node)
            .ok_or_else(|| Error::Bug("a dumped diagram has an unnumbered node".to_owned()))?;
        Ok(if complemented { -id } else { id })
    }
}

/// The diagram of `f` as the node list a `--dump` writes: reference 1 is
/// TRUE, node `k` of the list is reference `k + 2`, and a negative reference
/// is a complemented edge.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a handle of another manager.
pub fn nodes(identities: &mut Identities, manager: &mut Manager, f: &Bdd) -> Result<Json, Error> {
    let mut numbers = Numbering {
        ids: HashMap::from([(manager.constant(true), 1)]),
    };
    let mut rows = Vec::new();
    let mut stack = vec![Numbering::regular(manager, f)?.0];
    while let Some(current) = stack.last().cloned() {
        if numbers.ids.contains_key(&current) {
            stack.pop();
            continue;
        }
        let BddNode::Inner { var, low, high } = manager.node(&current)? else {
            return Err(Error::Bug(
                "a dumped diagram has a second terminal".to_owned(),
            ));
        };
        let mut missing = Vec::new();
        for child in [&low, &high] {
            let (node, _) = Numbering::regular(manager, child)?;
            if !numbers.ids.contains_key(&node) && !missing.contains(&node) {
                missing.push(node);
            }
        }
        if !missing.is_empty() {
            manager.check()?;
            stack.extend(missing.into_iter().rev());
            continue;
        }
        rows.push(Json::Array(vec![
            Json::from(name(manager, var)?),
            Json::from(numbers.reference(manager, &low)?),
            Json::from(numbers.reference(manager, &high)?),
        ]));
        numbers
            .ids
            .insert(current, i64::try_from(rows.len()).unwrap_or(i64::MAX) + 1);
        stack.pop();
    }
    let root = numbers.reference(manager, f)?;
    Ok(Json::object([
        ("hash", Json::from(identities.hex(manager, f)?)),
        ("nodes", Json::Array(rows)),
        ("root", Json::from(root)),
    ]))
}

/// A Boolean function, as the probe in use identifies it.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a handle of another manager.
pub fn function(manager: &mut Manager, probe: &mut dyn Probe, f: &Bdd) -> Result<Json, Error> {
    probe.function(manager, f)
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
fn keyed(
    manager: &mut Manager,
    probe: &mut dyn Probe,
    items: &OrderedMap<Key, Bdd>,
) -> Result<Json, Error> {
    let mut pairs = Vec::with_capacity(items.len());
    for (key, condition) in items.iter() {
        pairs.push(Json::Array(vec![
            Json::from(pyrepr::repr(key)?),
            function(manager, probe, condition)?,
        ]));
    }
    Ok(Json::Array(pairs))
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
pub fn value(manager: &mut Manager, probe: &mut dyn Probe, value: &Value) -> Result<Json, Error> {
    Ok(match value {
        Value::Bool(f) => Json::object([("bdd", function(manager, probe, f)?)]),
        Value::Members(members) => Json::object([
            ("members", keyed(manager, probe, &members.items)?),
            (
                "enumeration",
                Json::from(match members.enumeration {
                    Enumeration::Unproved => "UNPROVED",
                    Enumeration::Unique => "UNIQUE",
                    Enumeration::Reducible => "REDUCIBLE",
                }),
            ),
        ]),
        Value::Atom(atom) => Json::object([("atom", keyed(manager, probe, &atom.0)?)]),
        Value::Function(map) => {
            let mut pairs = Vec::with_capacity(map.0.len());
            for (key, item) in map.0.iter() {
                pairs.push(Json::Array(vec![
                    Json::from(pyrepr::repr(key)?),
                    self::value(manager, probe, item)?,
                ]));
            }
            Json::object([("function", Json::Array(pairs))])
        }
        Value::FunctionSpace(space) => Json::object([(
            "function_space",
            Json::Array(vec![
                self::value(manager, probe, &space.domain)?,
                self::value(manager, probe, &space.codomain)?,
            ]),
        )]),
        Value::PowerSet(set) => {
            Json::object([("powerset", self::value(manager, probe, &set.domain)?)])
        }
        Value::Sequence(sequence) => {
            let mut slots = Vec::with_capacity(sequence.slots.len());
            for slot in &sequence.slots {
                slots.push(self::value(manager, probe, slot)?);
            }
            Json::object([(
                "sequence",
                Json::Array(vec![
                    Json::object([("atom", keyed(manager, probe, &sequence.len.0)?)]),
                    Json::Array(slots),
                ]),
            )])
        }
        Value::SeqSpace(space) => Json::object([(
            "seq_space",
            Json::Array(vec![
                Json::from(space.capacity as u64),
                self::value(manager, probe, &space.element)?,
            ]),
        )]),
        Value::RecordSpace(space) => {
            let mut fields = Vec::with_capacity(space.0.len());
            for (key, field) in &space.0 {
                fields.push(Json::Array(vec![
                    Json::from(pyrepr::repr(key)?),
                    self::value(manager, probe, field)?,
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

/// A bit map: `[[bit name, function], ...]` in the order of the bit names as
/// strings, which is how the Python engine sorts them (`b10` before `b2`).
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for an undeclared variable or a handle of
/// another manager.
pub fn bits<'a>(
    manager: &mut Manager,
    probe: &mut dyn Probe,
    map: impl IntoIterator<Item = (Var, &'a Bdd)>,
) -> Result<Json, Error> {
    let mut named = Vec::new();
    for (var, f) in map {
        named.push((name(manager, var)?.to_owned(), f));
    }
    named.sort_by(|left, right| left.0.cmp(&right.0));
    let mut pairs = Vec::with_capacity(named.len());
    for (bit, f) in named {
        pairs.push(Json::Array(vec![
            Json::from(bit),
            function(manager, probe, f)?,
        ]));
    }
    Ok(Json::Array(pairs))
}

/// [`bits`] of an update: each assigned bit, named as its current-state
/// variable, with its next-state function.
///
/// # Errors
///
/// As [`bits`].
pub fn update(manager: &mut Manager, probe: &mut dyn Probe, map: &Bits) -> Result<Json, Error> {
    bits(
        manager,
        probe,
        map.iter().map(|(bit, f)| (bit.current(), f)),
    )
}
