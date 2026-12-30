//! The bits of a set field.

use std::rc::Rc;

use super::{first_bit, require_total};
use crate::bdd::Bdd;
use crate::branches::legal_codes;
use crate::dialect;
use crate::error::{Coord, Error};
use crate::model::{Bits, Cx, Path};
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Enumeration, Members, Value};

/// The refusal of a value that is not a set.
const NOT_A_SET: &str = "expected a finite set";

/// The members of `value`, assigned to the set field at `path`. A set read
/// from a record or chosen from a set of sets is a scalar with one
/// alternative for each set it can be (`unsat[c]' = m.rsrc`). These are
/// disjoint, so a member is present where one that holds it is.
///
/// # Errors
///
/// The refusal [`NOT_A_SET`] where a step can assign another value, or a
/// stop.
pub(super) fn assigned_members(
    cx: &mut Cx<'_>,
    value: &Value,
    path: &Path,
    guard: Option<&Bdd>,
) -> Result<Rc<Members>, Error> {
    let atom = match value {
        Value::Members(members) => return Ok(Rc::clone(members)),
        Value::Atom(atom) if atom.0.keys().any(|key| matches!(key, Key::Subset(_))) => atom,
        _ => return Err(Error::refusal(NOT_A_SET)),
    };
    let mut items: OrderedMap<Key, Bdd> = OrderedMap::new();
    let mut others = Vec::new();
    for (key, when) in atom.0.iter() {
        let Key::Subset(elements) = key else {
            if !key.is_padding() {
                others.push(when.clone());
            }
            continue;
        };
        for element in elements {
            let present = match items.get(element) {
                Some(before) => cx.manager.or(before, when)?,
                None => when.clone(),
            };
            items.insert(element.clone(), present);
        }
    }
    // Another message can hold a number in the field this step reads as a
    // set. That matters only where the step is taken.
    let mut other = cx.manager.any(&others)?;
    if let Some(guard) = guard.cloned().or_else(|| cx.model.unexpanded.guard.clone()) {
        other = cx.manager.and(&other, &guard)?;
    }
    if !cx.manager.is_false(&other) {
        let legal = legal_codes(cx)?;
        other = cx.manager.and(&other, &legal)?;
    }
    if !cx.manager.is_false(&other) {
        return Err(Error::refusal(NOT_A_SET));
    }
    let covered = cx.manager.any(atom.0.values())?;
    require_total(cx, &covered, path, guard)?;
    Ok(Rc::new(Members::new(items, Enumeration::Unproved)))
}

/// The membership bits of the set field at `path`. A member outside the
/// layout escapes it, or is a missing coordinate of a narrowed field.
pub(super) fn set_field(
    cx: &mut Cx<'_>,
    layout: &Members,
    members: &Members,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let mut outside = OrderedMap::new();
    for (key, condition) in members.items.iter() {
        if layout.items.contains_key(key) {
            continue;
        }
        let bit = match guard {
            Some(guard) if cx.model.refining => cx.manager.and(condition, guard)?,
            _ => condition.clone(),
        };
        if cx.manager.is_false(&bit) {
            continue;
        }
        let whole = match cx.model.whole_domains.get(path) {
            Some(Value::Members(domain)) => domain.items.contains_key(key),
            _ => false,
        };
        if !whole {
            outside.insert(key.clone(), bit);
            continue;
        }
        let coord = Coord {
            path: path.clone(),
            key: key.clone(),
        };
        if guard.is_none() {
            if !cx.model.initial_missing.contains(&coord) {
                cx.model.initial_missing.push(coord);
            }
        } else {
            let before = match cx.model.missing.get(&coord) {
                Some(known) => known.clone(),
                None => cx.manager.constant(false),
            };
            let joined = cx.manager.or(&before, &bit)?;
            cx.model.missing.insert(coord, joined);
        }
    }
    dialect::layout_escape(
        cx,
        path,
        &outside,
        guard,
        "set assignment outside finite layout",
    )?;
    for key in layout.items.keys() {
        let mut field = path.clone();
        field.push(key.clone());
        let bit = first_bit(cx, &field)?;
        let condition = match members.items.get(key) {
            Some(condition) => condition.clone(),
            None => cx.manager.constant(false),
        };
        out.insert(bit, condition);
    }
    Ok(())
}
