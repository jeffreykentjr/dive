//! Lowering assignments to bits.
//!
//! A witness assigns engine values to state variables; the layout says which
//! bits hold each field. [`encode`] turns a complete assignment into the
//! function each bit takes: the value of a membership bit is the member's
//! condition, and bit `i` of a scalar field is true where the alternative's
//! code has bit `i` set. An action keeps only what it changes: a field
//! assigned the very value the layout holds for it is skipped.
//!
//! An assignment that leaves the layout is refused, except while wide set
//! fields are narrowed or the checker defers escapes: then the sources
//! that emit it are recorded, as `invalid_sources` or, for a member of the
//! field's full domain, as a missing coordinate.
//!
//! A scalar value must also be total: where the guard holds in a state of
//! the layout, one of its alternatives holds, unless a recorded partial
//! operator fails there. A value with no alternative would otherwise be
//! written silently as code 0, the first alternative.
//!
//! Ported from `scripts/symbolic/engine.py` (`encode`, `layout_escape`,
//! `build_initial`, `record_initial`).

mod initial;
mod record;
mod scalar;
mod sequence;
mod set;
mod sparse;
pub use initial::Choice;
pub(crate) use initial::Counter;
pub use initial::INIT_LIMIT;
pub(crate) use initial::TOO_MANY_INITIAL;
pub use initial::build_initial;
pub use initial::initial_predicate;
pub use initial::large_product;
pub use initial::record_initial;
pub(crate) use initial::witnesses;
use scalar::first_bit;
use scalar::require_total;
use scalar::scalar_field;
use scalar::write_scalar;
use sequence::sequence_field;
use set::{assigned_members, set_field};

use dive_ir::VarId;

use crate::bdd::Bdd;
use crate::branches::legal_codes;
use crate::error::{Error, require};
use crate::eval::structural;
use crate::model::{Assigned, Bits, Cx, Path};
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::Value;

/// The refusal of a state that leaves a variable without a value.
pub(crate) const INCOMPLETE: &str = "incomplete state assignment";

/// The bits of a complete assignment. Base body of the
/// [`encode`](crate::dialect::Dialect::encode) hook.
///
/// `guard` is the action's guard, or none for `Init`. Under a guard, a
/// field assigned the value the layout holds for it is left out, also for a
/// shared subtree of a functional `EXCEPT`.
///
/// # Errors
///
/// The refusals `incomplete state assignment`, `function domain mismatch`,
/// `expected a finite set`, `scalar assignment outside finite layout`, the
/// [`layout_escape`](crate::dialect::layout_escape) hook's refusal, or a
/// stop.
pub fn encode(cx: &mut Cx<'_>, assigned: &Assigned, guard: Option<&Bdd>) -> Result<Bits, Error> {
    require(
        assigned.len() == cx.model.names.len()
            && assigned
                .keys()
                .all(|var| var.index() < cx.model.names.len()),
        INCOMPLETE,
    )?;
    let mut out = Bits::new();
    for (var, value) in assigned.iter() {
        let name = cx.model.names.get(var.index()).cloned().unwrap_or_default();
        let schema = cx
            .model
            .state
            .get(var)
            .cloned()
            .ok_or_else(|| Error::Bug(format!("state variable {name} has no layout value")))?;
        visit(cx, &schema, value, &vec![Key::Model(name)], guard, &mut out)?;
    }
    Ok(out)
}

/// The bits of one field, or of every field below a function.
fn visit(
    cx: &mut Cx<'_>,
    schema: &Value,
    value: &Value,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    // Next's caller keeps changed bits only. Reusing the exact current-state
    // value at this path is an identity assignment, even for a shared
    // subtree of a functional EXCEPT update.
    if guard.is_some() && value.is(schema) {
        return Ok(());
    }
    match schema {
        Value::Sparse(layout) => sparse::sparse_field(cx, layout, value, path, guard, out),
        Value::Function(fields) => {
            let split = record::split(cx, fields, value, path, guard)?;
            let value = split.as_ref().unwrap_or(value);
            let Value::Function(values) = value else {
                let tuple = match value {
                    Value::Sequence(_) | Value::Sparse(_) => true,
                    Value::Atom(choices) => {
                        !choices.0.is_empty()
                            && choices.0.keys().all(|key| matches!(key, Key::Tuple(_)))
                    }
                    _ => false,
                };
                let record = matches!(value, Value::Atom(choices)
                    if choices.0.keys().all(|key| matches!(key, Key::Tuple(_) | Key::Record(_))));
                if guard.is_some() && !tuple && record {
                    crate::path::InferredPathDialect::sparse_assignment(cx, path);
                }
                if guard.is_some() && tuple {
                    if crate::eval::records::indices(fields.0.keys()).is_some() {
                        crate::path::InferredPathDialect::tuple_assignment(cx, path);
                    } else {
                        crate::path::InferredPathDialect::sparse_assignment(cx, path);
                    }
                }
                return Err(Error::refusal("function domain mismatch"));
            };
            if fields.0.len() != values.0.len()
                || !fields.0.keys().all(|key| values.0.contains_key(key))
            {
                if guard.is_some()
                    && crate::eval::records::indices(fields.0.keys()).is_some()
                    && crate::eval::records::indices(values.0.keys()).is_some()
                {
                    crate::path::InferredPathDialect::tuple_assignment(cx, path);
                } else if guard.is_some() {
                    crate::path::InferredPathDialect::sparse_assignment(cx, path);
                }
                return Err(Error::refusal("function domain mismatch"));
            }
            for (key, field) in fields.0.iter() {
                let Some(item) = values.0.get(key) else {
                    return Err(Error::refusal("function domain mismatch"));
                };
                let mut inner = path.clone();
                inner.push(key.clone());
                visit(cx, field, item, &inner, guard, out)?;
            }
            Ok(())
        }
        Value::Members(layout) => {
            let members = assigned_members(cx, value, path, guard)?;
            set_field(cx, layout, &members, path, guard, out)
        }
        Value::Sequence(layout) => {
            let value = crate::eval::records::tuple_of(cx, value.clone())?;
            let within = guard.cloned().or_else(|| cx.model.unexpanded.guard.clone());
            let attempt = structural::as_sequence_where(cx, &value, within.as_ref());
            if guard.is_some()
                && !matches!(&attempt, Ok(Some(_)))
                && matches!(value, Value::Function(_) | Value::Sparse(_))
            {
                crate::path::InferredPathDialect::sparse_assignment(cx, path);
            }
            let Some(sequence) = attempt? else {
                return Err(Error::refusal("scalar assignment outside finite layout"));
            };
            sequence_field(cx, layout, &sequence, path, guard, out)
        }
        _ => scalar_field(cx, value, path, guard, out),
    }
}

/// Refuses an assignment that leaves the layout, or records its sources
/// while refining or deferring escapes. Base body of the
/// [`layout_escape`](crate::dialect::Dialect::layout_escape) hook.
///
/// # Errors
///
/// The refusal `reason` when an alternative outside the layout can hold (in
/// an action, where its guard holds in a state that is no padding code; in
/// `Init`, where the witness's guard holds), or a stop.
pub fn layout_escape(
    cx: &mut Cx<'_>,
    path: &Path,
    outside: &OrderedMap<Key, Bdd>,
    guard: Option<&Bdd>,
    reason: &'static str,
) -> Result<(), Error> {
    let _ = path;
    if outside.is_empty() {
        return Ok(());
    }
    let invalid = cx.manager.any(outside.values())?;
    match guard {
        // Recorded, the sources are refused only once one is reached.
        Some(guard) if cx.model.refining || cx.model.defer_escapes => {
            let emitted = cx.manager.and(guard, &invalid)?;
            cx.model.add_invalid(cx.manager, &emitted)?;
            Ok(())
        }
        // In an action, an alternative outside the layout matters only
        // where the witness's guard holds: elsewhere TLC and Core never
        // take the step, as in `count < 2 /\ count' = count + 1` at the
        // bound.
        Some(guard) => {
            let mut emitted = cx.manager.and(guard, &invalid)?;
            // A padding code is no state: a value read from one, such as
            // `y` in `x \cup {y}`, need not be in any layout.
            if !cx.manager.is_false(&emitted) {
                let legal = legal_codes(cx)?;
                emitted = cx.manager.and(&emitted, &legal)?;
            }
            require(cx.manager.is_false(&emitted), reason)
        }
        None => {
            let invalid = match cx.model.unexpanded.guard.clone() {
                Some(guard) => cx.manager.and(&guard, &invalid)?,
                None => invalid,
            };
            require(cx.manager.is_false(&invalid), reason)
        }
    }
}

/// One conjunct of a [`large_product`]: its variable, its choice and the
/// scalars it offers.
pub type Conjunct = (VarId, Choice, Vec<Key>);
