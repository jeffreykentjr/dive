//! The operators of the `TLC` module: `:>`, `@@`, `SortSeq`, `Assert`, `Print` and
//! `PrintT`.
//!
//! The symbolic strategies print nothing. A printed or asserted message is
//! still evaluated, component by component for a tuple, so that what TLC
//! would stop on is not passed over.

use dive_ir::{Arg, Expr, ExprId, OpRef, StdOp};

use super::Taken;
use crate::bdd::Bdd;
use crate::dialect;
use crate::error::{Error, require};
use crate::eval::{self, sparse, structural};
use crate::input::Profile;
use crate::limits::Held;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::{self, Key};
use crate::value::{Atom, Function, Value};

/// The reason a reached state with a failing `Assert` is refused with.
const ASSERT_FAILED: &str = "Assert evaluated to FALSE";

/// The reason `@@` is refused with when its domain depends on the state.
const VARYING_DOMAIN: &str = "@@ of functions whose domain depends on the state";

/// The TLC setting that enables action composition.
const COMPOSITION: &str = "-Dtlc2.tool.impl.Tool.cdot";

/// `TLCGet` of [`COMPOSITION`], as Core answers it: `"true"` where `\cdot` is
/// supported, and otherwise the key itself. No other key is read.
fn composes(cx: &mut Cx<'_>, key: ExprId) -> Taken {
    let Expr::Str(text) = cx.ir.expr(key) else {
        return None;
    };
    if text.as_ref() != COMPOSITION {
        return None;
    }
    let value = match cx.model.doc.profile {
        Profile::Tlc => COMPOSITION,
        Profile::Default => "true",
    };
    Some(ops::atom(cx, &Key::Str(value.to_owned())))
}

/// The value of an application of `op`, if it is one of this family's.
pub(super) fn std_op(
    cx: &mut Cx<'_>,
    op: StdOp,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    if op == StdOp::TlcSortSeq
        && let [Arg::Expr { expr, .. }, Arg::Op { op, .. }] = args
    {
        return Some(sort(cx, *expr, op, env, assigned));
    }
    let exprs: Option<Vec<ExprId>> = args
        .iter()
        .map(|arg| match arg {
            Arg::Expr { expr, .. } => Some(*expr),
            Arg::Op { .. } => None,
        })
        .collect();
    match (op, exprs?.as_slice()) {
        (StdOp::TlcMakeFcn, &[key, value]) => Some(make(cx, key, value, env, assigned)),
        (StdOp::TlcCombineFcn, &[left, right]) => Some(combine(cx, left, right, env, assigned)),
        (StdOp::TlcTLCGet, &[key]) => composes(cx, key),
        (StdOp::TlcAssert, &[condition, message]) => {
            Some(assert(cx, condition, message, env, assigned))
        }
        (StdOp::TlcPrint, &[message, value]) => Some(
            read(cx, message, env, assigned).and_then(|()| eval::eval(cx, value, env, assigned)),
        ),
        (StdOp::TlcPrintT, &[message]) => {
            Some(read(cx, message, env, assigned).map(|()| Value::Bool(cx.manager.constant(true))))
        }
        _ => None,
    }
}

/// Evaluates a message that is not printed.
fn read(cx: &mut Cx<'_>, message: ExprId, env: &Env, assigned: &Assigned) -> Result<(), Error> {
    if let Expr::Tuple(items) = &eval::node(cx.ir, message)?.expr {
        return cx.nested(|cx| {
            items
                .iter()
                .try_for_each(|&item| read(cx, item, env, assigned))
        });
    }
    eval::eval(cx, message, env, assigned).map(drop)
}

/// `Assert(condition, message)`: the condition, with the states where it is
/// false recorded as those of a partial operator, where TLC stops.
fn assert(
    cx: &mut Cx<'_>,
    condition: ExprId,
    message: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let value = eval::eval(cx, condition, env, assigned)?;
    read(cx, message, env, assigned)?;
    let holds = dialect::boolean(cx, &value)?;
    let fails = cx.manager.not(&holds)?;
    ops::partial(cx, &fails, ASSERT_FAILED)?;
    Ok(Value::Bool(holds))
}

/// `key :> value`: the function on `{key}`.
fn make(
    cx: &mut Cx<'_>,
    key: ExprId,
    value: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let mut key = eval::eval(cx, key, env, assigned)?;
    if let Value::Bool(truth) = &key {
        key = ops::boolean_atom(cx, truth)?;
    }
    let key = eval::records::index(cx, key)?;
    if let Some(keys) = ops::live_alternatives(cx, &key, eval::core::SPARE_INDEX)? {
        let value = eval::eval(cx, value, env, assigned)?;
        return Ok(sparse::singleton(keys, &value));
    }
    let key = ops::key(cx, &key)?;
    let value = eval::eval(cx, value, env, assigned)?;
    let mut function = OrderedMap::new();
    function.insert(key, value);
    Ok(Function(function).into())
}

/// `left @@ right`: the function on both domains, `left` first where they
/// meet. When an operand is a record held as one scalar and the result can
/// be, the result is too, so that it can be a member of a set of records.
fn combine(
    cx: &mut Cx<'_>,
    left: ExprId,
    right: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let left = eval::eval(cx, left, env, assigned)?;
    let right = eval::eval(cx, right, env, assigned)?;
    if sparse::varies(&left) || sparse::varies(&right) {
        return sparse::combine(cx, &left, &right);
    }
    let scalar = matches!(left, Value::Atom(_)) || matches!(right, Value::Atom(_));
    let mut entries = entries(cx, &left)?;
    for (key, value) in self::entries(cx, &right)? {
        if !entries.iter().any(|(seen, _)| *seen == key) {
            entries.push((key, value));
        }
    }
    let mut function: OrderedMap<Key, Value> = entries.into_iter().collect();
    ops::comparable([function.keys()])?;
    let order = pyrepr::sorted(function.keys().cloned())?;
    function = order
        .into_iter()
        .filter_map(|key| {
            let value = function.get(&key).cloned()?;
            Some((key, value))
        })
        .collect();
    if scalar
        && cx.model.doc.symmetry.is_none()
        && let Some(record) = record(cx, &function)?
    {
        return Ok(record);
    }
    Ok(Function(function).into())
}

/// The arguments and values of a function held as a function, a record or
/// a tuple.
fn entries(cx: &mut Cx<'_>, value: &Value) -> Result<Vec<(Key, Value)>, Error> {
    let not_function = || Error::refusal("@@ of a value that is not a function");
    if let Value::Function(function) = value {
        return Ok(function
            .0
            .iter()
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect());
    }
    let whole = structural::whole(cx, value)?;
    let Value::Atom(atom) = &whole else {
        return Err(not_function());
    };
    let mut domain: Option<Vec<Key>> = None;
    let mut values: Vec<Atom> = Vec::new();
    for (alternative, when) in atom.0.iter() {
        if cx.manager.is_false(when) || alternative.is_padding() {
            continue;
        }
        let (keys, items): (Vec<Key>, Vec<&Key>) = match alternative {
            Key::Record(fields) => fields
                .iter()
                .map(|(name, item)| (Key::Str(name.clone()), item))
                .unzip(),
            Key::Tuple(items) => (1_i64..).map(Key::Int).zip(items).unzip(),
            _ => return Err(not_function()),
        };
        match &domain {
            None => {
                values = vec![Atom::default(); keys.len()];
                domain = Some(keys);
            }
            Some(domain) => require(*domain == keys, VARYING_DOMAIN)?,
        }
        for (value, item) in values.iter_mut().zip(items) {
            add(cx, value, item, when)?;
        }
    }
    let domain = domain.ok_or_else(not_function)?;
    let mut out = Vec::with_capacity(domain.len());
    for (key, atom) in domain.into_iter().zip(values) {
        let only = match atom.0.len() {
            1 => atom.0.keys().next().cloned(),
            _ => None,
        };
        let value = if let Some(only) = only {
            ops::atom(cx, &only)?
        } else {
            require(
                !atom.0.keys().any(|key| matches!(key, Key::Subset(_))),
                "@@ of a record whose set field depends on the state",
            )?;
            atom.into()
        };
        out.push((key, value));
    }
    Ok(out)
}

/// Adds the alternative `item` under `when` to `atom`.
fn add(cx: &mut Cx<'_>, atom: &mut Atom, item: &Key, when: &Bdd) -> Result<(), Error> {
    let merged = match atom.0.get(item) {
        Some(before) => cx.manager.or(before, when)?,
        None => when.clone(),
    };
    atom.0.insert(item.clone(), merged);
    Ok(())
}

/// A function on strings with scalar values as the scalar of its records,
/// one alternative per combination of the values'; `None` for another.
fn record(cx: &mut Cx<'_>, function: &OrderedMap<Key, Value>) -> Result<Option<Value>, Error> {
    let mut records: Vec<(Vec<(String, Key)>, Bdd)> = vec![(Vec::new(), cx.manager.constant(true))];
    for (key, value) in function.iter() {
        let Key::Str(name) = key else {
            return Ok(None);
        };
        let value = match value {
            Value::Bool(truth) => ops::boolean_atom(cx, truth)?,
            other => other.clone(),
        };
        let Value::Atom(atom) = value else {
            return Ok(None);
        };
        let mut longer = Vec::new();
        let mut held = Held::default();
        cx.limits
            .combinations(records.len(), atom.0.len(), eval::records::RECORD_SIZE)?;
        for (fields, when) in &records {
            let size = Key::whole(fields.iter().map(|(_, key)| key));
            for (item, also) in atom.0.iter() {
                let both = cx.manager.and(when, also)?;
                if cx.manager.is_false(&both) {
                    continue;
                }
                let size = size.saturating_add(item.components());
                cx.limits
                    .keep(&mut held, size, eval::records::RECORD_SIZE)?;
                let mut fields = fields.clone();
                fields.push((name.clone(), item.clone()));
                longer.push((fields, both));
            }
        }
        records = longer;
    }
    let items = records
        .into_iter()
        .map(|(fields, when)| (Key::Record(fields), when));
    Ok(Some(items.collect::<Atom>().into()))
}

/// Insert each element into the sorted prefix. A comparison is demanded
/// only where its position exists and the element has moved past all
/// later positions in that prefix. Equal elements keep their input order
/// when the predicate is a strict ordering.
fn sort(
    cx: &mut Cx<'_>,
    expr: ExprId,
    less: &OpRef,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let input = eval::eval(cx, expr, env, assigned)?;
    let input = eval::records::tuple_of(cx, input)?;
    let Some(sequence) = structural::as_sequence(cx, &input)? else {
        return Err(Error::refusal("sequence operand for SortSeq"));
    };
    let Value::Members(positions) = structural::domain(cx, &sequence)? else {
        return Err(Error::Bug("a sequence domain is not a set".to_owned()));
    };
    let mut sorted = (*sequence).clone();
    require(
        positions.items.len() <= sorted.slots.len(),
        "SortSeq length exceeds its sequence",
    )?;
    for (end, present) in positions.items.values().enumerate().skip(1) {
        let mut active = present.clone();
        for index in (1..=end).rev() {
            if cx.manager.is_false(&active) {
                break;
            }
            let left = sorted.slots[index - 1].clone();
            let right = sorted.slots[index].clone();
            let earlier = ops::narrowed(cx, &active, |cx| {
                let args = vec![right.clone(), left.clone()];
                let answer = match less {
                    OpRef::Std(op) => eval::numeric::numeric(cx, *op, &args)?,
                    _ => eval::core::apply_values(cx, less, args, env, assigned)?,
                };
                dialect::boolean(cx, &answer)
            })?;
            active = cx.manager.and(&active, &earlier)?;
            if cx.manager.is_false(&active) {
                break;
            }
            sorted.slots[index - 1] = ops::select(cx, &active, &right, &left)?;
            sorted.slots[index] = ops::select(cx, &active, &left, &right)?;
        }
    }
    if matches!(input, Value::Sequence(_)) {
        Ok(sorted.into())
    } else {
        Ok(structural::to_atom(cx, &sorted)?.into())
    }
}
