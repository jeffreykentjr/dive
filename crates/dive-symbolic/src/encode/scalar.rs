//! The bits of a scalar field.

use crate::bdd::{Bdd, Bit};
use crate::branches::legal_codes;
use crate::dialect;
use crate::error::Error;
use crate::model::{Bits, Cx, Path};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Value};

/// The bits of the scalar field at `path`: bit `i` holds where the
/// alternative's code has bit `i` set.
pub(super) fn scalar_field(
    cx: &mut Cx<'_>,
    value: &Value,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let Some(leaf) = cx.model.layout.get(path) else {
        return Err(Error::Bug("a scalar field outside the layout".to_owned()));
    };
    let alphabet = leaf.choices.clone().unwrap_or_default();
    // A Boolean expression assigned to a field over `FALSE` and `TRUE`, or
    // a set assigned to a field over sets.
    let scalar;
    let value = match value {
        Value::Bool(function) => {
            scalar = ops::boolean_atom(cx, function)?;
            &scalar
        }
        Value::Members(_) if alphabet.iter().any(|key| matches!(key, Key::Subset(_))) => {
            scalar = ops::element(cx, value.clone())?;
            &scalar
        }
        other => other,
    };
    let Value::Atom(atom) = value else {
        return Err(Error::refusal("scalar assignment outside finite layout"));
    };
    let covered = cx.manager.any(atom.0.values())?;
    require_total(cx, &covered, path, guard)?;
    write_scalar(cx, atom, path, guard, out)
}

/// The bits of `atom` in the scalar field at `path`, once it is known total.
pub(super) fn write_scalar(
    cx: &mut Cx<'_>,
    atom: &Atom,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let Some(leaf) = cx.model.layout.get(path) else {
        return Err(Error::Bug("a scalar field outside the layout".to_owned()));
    };
    let bits = leaf.bits.clone();
    let alphabet = leaf.choices.clone().unwrap_or_default();
    let outside: OrderedMap<Key, Bdd> = atom
        .0
        .iter()
        .filter(|(key, _)| !alphabet.contains(key))
        .map(|(key, condition)| (key.clone(), condition.clone()))
        .collect();
    dialect::layout_escape(
        cx,
        path,
        &outside,
        guard,
        "scalar assignment outside finite layout",
    )?;
    for (position, bit) in bits.iter().enumerate() {
        let mut terms = Vec::new();
        for (code, key) in alphabet.iter().enumerate() {
            if code >> position & 1 == 1 {
                terms.push(match atom.0.get(key) {
                    Some(condition) => condition.clone(),
                    None => cx.manager.constant(false),
                });
            }
        }
        let function = cx.manager.any(&terms)?;
        out.insert(*bit, function);
    }
    Ok(())
}

/// Fails with a bug when the value of the field at `path`, whose
/// alternatives hold in `covered`, has none in a state of the layout where
/// `guard` holds (in every state for `Init`) and no partial operator of an
/// action is recorded.
pub(super) fn require_total(
    cx: &mut Cx<'_>,
    covered: &Bdd,
    path: &Path,
    guard: Option<&Bdd>,
) -> Result<(), Error> {
    if cx.manager.is_true(covered) {
        return Ok(());
    }
    let mut gap = cx.manager.not(covered)?;
    if let Some(guard) = guard {
        gap = cx.manager.and(&gap, guard)?;
    }
    if cx.manager.is_false(&gap) {
        return Ok(());
    }
    let legal = legal_codes(cx)?;
    gap = cx.manager.and(&gap, &legal)?;
    let partials: Vec<Bdd> = cx.model.action_partials.values().cloned().collect();
    for bad in &partials {
        let defined = cx.manager.not(bad)?;
        gap = cx.manager.and(&gap, &defined)?;
    }
    if cx.manager.is_false(&gap) {
        return Ok(());
    }
    Err(Error::Bug(format!(
        "a guarded value with no alternative for {path:?}"
    )))
}

/// The membership bit of the set field at `path`.
pub(super) fn first_bit(cx: &Cx<'_>, path: &Path) -> Result<Bit, Error> {
    cx.model
        .layout
        .get(path)
        .and_then(|leaf| leaf.bits.first().copied())
        .ok_or_else(|| Error::Bug("a set member outside the layout".to_owned()))
}
