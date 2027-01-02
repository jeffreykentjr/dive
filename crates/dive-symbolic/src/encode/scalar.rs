//! The bits of a scalar field.

use std::collections::HashSet;

use crate::bdd::{Bdd, Bit};
use crate::branches::legal_codes;
use crate::dialect;
use crate::error::Error;
use crate::eval::structural;
use crate::model::{Bits, Cx, Path};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::symmetry::permuted::Permuted;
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
    // a whole set assigned to a scalar field. An inferred layout can
    // first encounter the field holding an untyped model value.
    let scalar;
    let value = match value {
        Value::Bool(function) => {
            scalar = ops::boolean_atom(cx, function)?;
            &scalar
        }
        Value::Members(_)
            if !alphabet
                .iter()
                .any(|key| matches!(key,Key::Model(name) if ops::model_type(name).is_some()))
                && alphabet
                    .iter()
                    .any(|key| matches!(key, Key::Subset(_) | Key::Model(_))) =>
        {
            scalar = set_alternatives(cx, value, &alphabet, guard)?;
            &scalar
        }
        // A record or function where the layout has seen other values only,
        // such as a marker for an entry not made yet.
        Value::Function(_) | Value::Sequence(_) if cx.model.doc.symmetry.is_none() => {
            let whole = structural::whole(cx, value)?;
            scalar = Value::Atom(structural::component(cx, &whole)?);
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

/// Encode a set in a scalar field whose alternatives are whole sets.
/// A state-dependent set has one possible code per matching alternative.
/// Never let an unmatched set alias the first code.
fn set_alternatives(
    cx: &mut Cx<'_>,
    value: &Value,
    alphabet: &[Key],
    guard: Option<&Bdd>,
) -> Result<Value, Error> {
    if let Value::Members(set) = value
        && set
            .items
            .values()
            .all(|when| cx.manager.is_false(when) || cx.manager.is_true(when))
    {
        return ops::element(cx, value.clone());
    }
    let mut alternatives = Atom::default();
    for key in alphabet {
        if matches!(key, Key::Subset(_)) {
            let set = ops::atom(cx, key)?;
            let equal = dialect::same(cx, value, &set)?;
            alternatives.0.insert(key.clone(), equal);
        }
    }
    let covered = cx.manager.any(alternatives.0.values())?;
    if !total(cx, &covered, guard)? {
        // A legal source can leave the declared family. Give the ordinary
        // escape handler the exact missing sets and where they occur, so
        // an inferred layout can grow or expose a violated invariant.
        let Value::Members(choices) = ops::subset_choices(cx, value)? else {
            return Err(Error::Bug("a powerset without choices".to_owned()));
        };
        for key in choices.items.keys().filter(|k| !alphabet.contains(k)) {
            let set = ops::atom(cx, key)?;
            let equal = dialect::same(cx, value, &set)?;
            if !cx.manager.is_false(&equal) {
                alternatives.0.insert(key.clone(), equal);
            }
        }
    }
    Ok(alternatives.into())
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
    // The codes the value can take. An alphabet can be far larger.
    let codes: Vec<(usize, &Key, &Bdd)> = alphabet
        .iter()
        .enumerate()
        .filter_map(|(code, key)| Some((code, key, atom.0.get(key)?)))
        .collect();
    let inside: HashSet<&Key> = codes.iter().map(|(_, key, _)| *key).collect();
    let outside: OrderedMap<Key, Bdd> = atom
        .0
        .iter()
        .filter(|(key, _)| !inside.contains(key))
        .map(|(key, condition)| (key.clone(), condition.clone()))
        .collect();
    dialect::layout_escape(
        cx,
        path,
        &outside,
        guard,
        "scalar assignment outside finite layout",
    )?;
    // Where the value has no code, the first one would stand in for it. A
    // permutation of values maps that code to another, but not the current
    // value of one field to that of another field.
    let keeps = guard.is_some() && Permuted::permutes(cx.dialect);
    let gap = if keeps {
        let covered = cx.manager.any(codes.iter().map(|(_, _, when)| *when))?;
        Some(cx.manager.not(&covered)?).filter(|gap| !cx.manager.is_false(gap))
    } else {
        None
    };
    for (position, bit) in bits.iter().enumerate() {
        let mut terms: Vec<Bdd> = codes
            .iter()
            .filter(|(code, _, _)| code >> position & 1 == 1)
            .map(|(_, _, condition)| (*condition).clone())
            .collect();
        if let Some(gap) = &gap {
            let current = cx.manager.current(*bit)?;
            terms.push(cx.manager.and(gap, &current)?);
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
    if total(cx, covered, guard)? {
        return Ok(());
    }
    Err(Error::Bug(format!(
        "a guarded value with no alternative for {path:?}"
    )))
}

/// Whether each legal source satisfying the guard has an alternative
/// wherever the assignment is defined.
fn total(cx: &mut Cx<'_>, covered: &Bdd, guard: Option<&Bdd>) -> Result<bool, Error> {
    if cx.manager.is_true(covered) {
        return Ok(true);
    }
    let mut gap = cx.manager.not(covered)?;
    // An `Init` witness that stands for a set of values has a guard too.
    if let Some(guard) = guard.cloned().or_else(|| cx.model.unexpanded.guard.clone()) {
        gap = cx.manager.and(&gap, &guard)?;
    }
    if cx.manager.is_false(&gap) {
        return Ok(true);
    }
    let legal = legal_codes(cx)?;
    gap = cx.manager.and(&gap, &legal)?;
    let partials: Vec<Bdd> = cx.model.action_partials.values().cloned().collect();
    for bad in &partials {
        let defined = cx.manager.not(bad)?;
        gap = cx.manager.and(&gap, &defined)?;
    }
    Ok(cx.manager.is_false(&gap))
}

/// The membership bit of the set field at `path`.
pub(super) fn first_bit(cx: &Cx<'_>, path: &Path) -> Result<Bit, Error> {
    cx.model
        .layout
        .get(path)
        .and_then(|leaf| leaf.bits.first().copied())
        .ok_or_else(|| Error::Bug("a set member outside the layout".to_owned()))
}
