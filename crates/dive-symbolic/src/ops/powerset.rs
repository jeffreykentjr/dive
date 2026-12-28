//! Choosing among the subsets of a set.

use super::comparable;
use crate::error::{Error, require};
use crate::model::Cx;
use crate::ordered::OrderedMap;
use crate::pyrepr::{self, Key};
use crate::value::{Enumeration, Members, Value};

/// The most members of a powerset alphabet a binder ranges over: 4096
/// subsets.
pub const SUBSET_ALPHABET: usize = 12;

/// `self.subset_choices(members)`, the members of `SUBSET members` as a
/// binder walks them: every subset of the members whose condition can hold,
/// as a scalar, by size and then in `repr` order; each is present when all
/// its members are.
///
/// # Errors
///
/// The refusals `expected a finite powerset alphabet`, `powerset binder
/// exceeds 4096 subsets`, incomparable members, or a stop.
pub fn subset_choices(cx: &mut Cx<'_>, members: &Value) -> Result<Value, Error> {
    // The subsets of `SUBSET S`, whose members are the subsets of `S`.
    let inner;
    let members = match members {
        Value::PowerSet(power) => {
            inner = cx.nested(|cx| subset_choices(cx, &power.domain))?;
            &inner
        }
        other => other,
    };
    let Value::Members(members) = members else {
        return Err(Error::refusal("expected a finite powerset alphabet"));
    };
    comparable([members.items.keys()])?;
    let live = members
        .items
        .iter()
        .filter(|(_, when)| !cx.manager.is_false(when))
        .map(|(key, _)| key.clone());
    let keys = pyrepr::sorted(live)?;
    require(
        keys.len() <= SUBSET_ALPHABET,
        "powerset binder exceeds 4096 subsets",
    )?;
    let mut items = OrderedMap::new();
    for size in 0..=keys.len() {
        for subset in combinations(keys.len(), size) {
            let mut terms = Vec::with_capacity(size);
            let mut chosen = Vec::with_capacity(size);
            for index in subset {
                let key = &keys[index];
                chosen.push(key.clone());
                if let Some(when) = members.items.get(key) {
                    terms.push(when.clone());
                }
            }
            let present = cx.manager.conjunction(&terms)?;
            items.insert(Key::Subset(chosen), present);
        }
    }
    Ok(Members::new(items, Enumeration::Unique).into())
}

/// The `size`-element combinations of `0..count` in
/// `itertools.combinations` order.
pub(crate) fn combinations(count: usize, size: usize) -> Vec<Vec<usize>> {
    let mut all = Vec::new();
    if size > count {
        return all;
    }
    let mut chosen: Vec<usize> = (0..size).collect();
    loop {
        all.push(chosen.clone());
        // The rightmost position that can still move.
        let Some(position) = (0..size).rev().find(|&i| chosen[i] != i + count - size) else {
            return all;
        };
        chosen[position] += 1;
        for later in position + 1..size {
            chosen[later] = chosen[later - 1] + 1;
        }
    }
}
