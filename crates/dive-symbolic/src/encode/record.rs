//! A record chosen as one value, stored field by field.

use std::rc::Rc;

use crate::bdd::Bdd;
use crate::dialect;
use crate::error::Error;
use crate::model::{Cx, Path};
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Enumeration, Function, Members, Value};

/// A scalar choice among records, as the function on the fields that the
/// record layout `fields` expects. `None` when `value` is not such a choice:
/// another kind of value, or a record whose fields are not exactly those of
/// the layout.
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
        // As for every other field, a value outside the layout matters
        // only where the action takes it.
        dialect::layout_escape(cx, path, &outside, guard, "function domain mismatch")?;
        let covered = cx.manager.any(atom.0.values())?;
        super::require_total(cx, &covered, path, guard)?;
        return Ok(Some(Function::default().into()));
    }
    let mut out = OrderedMap::new();
    for (name, schema) in fields.0.iter() {
        let Key::Str(wanted) = name else {
            return Ok(None);
        };
        let set = matches!(schema, Value::Members(_));
        let mut choices: OrderedMap<Key, Bdd> = OrderedMap::new();
        for (key, condition) in atom.0.iter() {
            let Key::Record(record) = key else {
                return Ok(None);
            };
            if record.len() != fields.0.len() {
                return Ok(None);
            }
            let Some((_, item)) = record.iter().find(|(field, _)| field == wanted) else {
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
    Ok(Some(Value::Function(Rc::new(Function(out)))))
}
