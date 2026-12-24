//! The bits of a set field.

use super::first_bit;
use crate::bdd::Bdd;
use crate::dialect;
use crate::error::{Coord, Error};
use crate::model::{Bits, Cx, Path};
use crate::ordered::OrderedMap;
use crate::value::{Members, Value};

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
