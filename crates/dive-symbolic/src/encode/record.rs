//! A record or tuple chosen as one value, stored field by field.

use std::rc::Rc;

use crate::bdd::Bdd;
use crate::branches::legal_codes;
use crate::dialect;
use crate::error::Error;
use crate::model::{Cx, Path};
use crate::ordered::OrderedMap;
use crate::path::InferredPathDialect;
use crate::pyrepr::Key;
use crate::value::{Atom, Enumeration, Function, Members, Value};

/// Every layout key must select an entry of an alternative of the
/// same size. Distinct integer keys that all index a tuple of that size
/// are exactly 1..n, regardless of the order in the layout.
fn component<'a>(key: &'a Key, name: &Key, size: usize) -> Option<&'a Key> {
    match (key, name) {
        (Key::Tuple(items), Key::Int(index)) if items.len() == size => {
            items.get(usize::try_from(*index).ok()?.checked_sub(1)?)
        }
        (Key::Record(record), Key::Str(wanted)) if record.len() == size => record
            .iter()
            .find(|(field, _)| field == wanted)
            .map(|(_, item)| item),
        _ => None,
    }
}

/// Split a choice among records or tuples into the fields of a function
/// on exactly their keys. Keep the condition of each alternative on all
/// its fields. Return `None` when a choice has a different domain or kind.
pub(super) fn split(
    cx: &mut Cx<'_>,
    fields: &Function,
    value: &Value,
    path: &Path,
    guard: Option<&Bdd>,
) -> Result<Option<Value>, Error> {
    let Value::Atom(atom) = value else {
        return Ok(None);
    };
    // A layout with no fields has no bits. Splitting into zero fields
    // would otherwise erase *every* scalar, including a nonempty tuple.
    // Both an empty tuple and an empty record denote the empty function.
    if fields.0.is_empty() {
        let outside: OrderedMap<Key, Bdd> = atom
            .0
            .iter()
            .filter(|(key, _)| match key {
                Key::Tuple(items) => !items.is_empty(),
                Key::Record(items) => !items.is_empty(),
                _ => true,
            })
            .map(|(key, when)| (key.clone(), when.clone()))
            .collect();
        // Over an inferred layout a function can still get a wider layout: the
        // caller asks for one when it is told that this layout cannot hold
        // the value. Ask only for a value that an enabled step assigns.
        if let Some(guard) = guard
            && InferredPathDialect::can_retry(cx, path)
            && atom
                .0
                .keys()
                .all(|key| matches!(key, Key::Tuple(_) | Key::Record(_)))
        {
            let assigned = cx.manager.any(outside.values())?;
            let mut taken = cx.manager.and(guard, &assigned)?;
            if !cx.manager.is_false(&taken) {
                let legal = legal_codes(cx)?;
                taken = cx.manager.and(&taken, &legal)?;
            }
            if !cx.manager.is_false(&taken) {
                return Ok(None);
            }
        }
        // As for every other field, a value outside the layout matters
        // only where the action takes it.
        dialect::layout_escape(cx, path, &outside, guard, "function domain mismatch")?;
        let covered = cx.manager.any(atom.0.values())?;
        super::require_total(cx, &covered, path, guard)?;
        return Ok(Some(Function::default().into()));
    }
    let mut out = OrderedMap::new();
    for (name, schema) in fields.0.iter() {
        let set = matches!(schema, Value::Members(_));
        let mut choices: OrderedMap<Key, Bdd> = OrderedMap::new();
        for (key, condition) in atom.0.iter() {
            let Some(item) = component(key, name, fields.0.len()) else {
                return Ok(None);
            };
            let items: Vec<&Key> = match item {
                Key::Subset(members) if set => members.iter().collect(),
                _ if set => return Ok(None),
                _ => vec![item],
            };
            for item in items {
                let joined = match choices.get(item) {
                    Some(before) => cx.manager.or(before, condition)?,
                    None => condition.clone(),
                };
                choices.insert(item.clone(), joined);
            }
        }
        let item = if set {
            Value::Members(Rc::new(Members::new(
                choices
                    .iter()
                    .map(|(key, held)| (key.clone(), held.clone())),
                Enumeration::Unproved,
            )))
        } else {
            Value::Atom(Rc::new(Atom(choices)))
        };
        out.insert(name.clone(), item);
    }
    let covered = cx.manager.any(atom.0.values())?;
    super::require_total(cx, &covered, path, guard)?;
    Ok(Some(Value::Function(Rc::new(Function(out)))))
}
