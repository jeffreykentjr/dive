//! `DOMAIN f` (`Builtin` `Domain`).
//!
//! A [`Function`](crate::value::Function) has a ground domain: its indices,
//! each a member under `TRUE`. A record or a tuple is a scalar whose
//! alternatives may have different domains, so each field name or index
//! `1..Len` is a member under the disjunction of the conditions of the
//! alternatives that have it: `DOMAIN` of a sequence is `1..Len(s)` in every
//! state. Padding and dead alternatives are skipped, as `r.f` skips them. A
//! sequence of a structural layout gives each index under the condition
//! that its length reaches it ([`structural::domain`]).
//!
//! Ported in step with `scripts/symbolic/engine.py` (`domain`).

use num_bigint::BigInt;

use crate::bdd::Bdd;
use crate::error::Error;
use crate::model::Cx;
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Enumeration, Members, Value};

use super::structural;

/// The refusal of `DOMAIN` of a value that is not a function.
pub const NOT_A_FUNCTION: &str = "DOMAIN of a value that is not a function";

/// `DOMAIN value`.
///
/// # Errors
///
/// A refusal of a value that is neither a function, a structural sequence
/// nor a scalar, and of a live alternative that is neither a record nor a
/// tuple; a stop.
pub fn domain(cx: &mut Cx<'_>, value: &Value) -> Result<Value, Error> {
    let atom = match value {
        Value::Function(function) => {
            let always = cx.manager.constant(true);
            let items = function.0.keys().map(|key| (key.clone(), always.clone()));
            return Ok(Members::new(items.collect::<Vec<_>>(), Enumeration::Unique).into());
        }
        Value::Sparse(map) => {
            let items = map
                .0
                .iter()
                .map(|(key, (present, _))| (key.clone(), present.clone()));
            return Ok(Members::new(items, Enumeration::Unique).into());
        }
        Value::Sequence(sequence) => return structural::domain(cx, sequence),
        Value::Atom(atom) => atom,
        _ => return Err(Error::refusal(NOT_A_FUNCTION)),
    };
    let profile = cx.model.doc.profile;
    let mut items: OrderedMap<Key, Bdd> = OrderedMap::new();
    for (key, guard) in atom.0.iter() {
        if key.is_padding() || cx.manager.is_false(guard) {
            continue;
        }
        let indices = match key {
            Key::Record(fields) => fields
                .iter()
                .map(|(name, _)| Key::Str(name.clone()))
                .collect::<Vec<_>>(),
            Key::Str(text) if text.is_empty() => {
                if profile == crate::input::Profile::Tlc {
                    ops::partial(cx, guard, NOT_A_FUNCTION)?;
                }
                continue;
            }
            Key::Tuple(elements) => (1..=elements.len())
                .map(|index| ops::integer(&BigInt::from(index), profile))
                .collect::<Result<_, _>>()?,
            _ => return Err(Error::refusal(NOT_A_FUNCTION)),
        };
        for index in indices {
            let joined = match items.get(&index) {
                Some(before) => cx.manager.or(before, guard)?,
                None => guard.clone(),
            };
            items.insert(index, joined);
        }
    }
    Ok(Members::new(items, Enumeration::Unique).into())
}
