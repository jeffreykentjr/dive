//! Folds over sets, functions and sequences, `IsInjective`, `Quantify` and
//! sequence searches.
//!
//! A set or a function is folded in ascending order of its members or
//! arguments, as TLC folds it. Where they are not all integers the engine
//! does not know TLC's order, so it folds only an operator whose result
//! does not depend on one ([`unordered`]).

use std::collections::HashSet;

use dive_ir::{Arg, BuiltinOp, Expr, ExprId, LocalRef, OpRef, Slot, StdOp};

use super::Taken;
use crate::bdd::Bdd;
use crate::error::{Error, require};
use crate::eval::{self, numeric, sequences, structural};
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::pyrepr::Key;
use crate::value::{Atom, Members, Value};

/// The reason a fold whose order TLC's rule decides is refused with.
const ORDER: &str = "fold in an order over members that are not integers";

/// The value of an application of `op`, if it is one of this family's.
pub(super) fn std_op(
    cx: &mut Cx<'_>,
    op: StdOp,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    use Arg::{Expr as E, Op as O};
    let mut fold = Fold { env, assigned };
    Some(match (op, args) {
        (
            StdOp::FiniteSetsExtFoldSet,
            [O { op, .. }, E { expr: base, .. }, E { expr: set, .. }],
        ) => fold.set(cx, op, *base, *set),
        (
            StdOp::FunctionsFoldFunction | StdOp::SequencesExtFoldSeq,
            [O { op, .. }, E { expr: base, .. }, E { expr: function, .. }],
        ) => fold.function(cx, op, *base, *function, None),
        (
            StdOp::FunctionsFoldFunctionOnSet,
            [
                O { op, .. },
                E { expr: base, .. },
                E { expr: function, .. },
                E { expr: indices, .. },
            ],
        ) => fold.function(cx, op, *base, *function, Some(*indices)),
        (
            StdOp::SequencesExtFoldLeft,
            [O { op, .. }, E { expr: base, .. }, E { expr: sequence, .. }],
        ) => fold.sequence(cx, op, *base, *sequence, true),
        (
            StdOp::SequencesExtFoldRight,
            [O { op, .. }, E { expr: sequence, .. }, E { expr: base, .. }],
        ) => fold.sequence(cx, op, *base, *sequence, false),
        (
            search @ (StdOp::SequencesExtSelectInSeq | StdOp::SequencesExtSelectLastInSeq),
            [E { expr, .. }, O { op, .. }],
        ) => fold.position(cx, *expr, op, search == StdOp::SequencesExtSelectLastInSeq),
        (StdOp::FunctionsIsInjective, [E { expr, .. }]) => {
            let function = match fold.eval(cx, *expr) {
                Ok(function) => function,
                Err(error) => return Some(Err(error)),
            };
            injective(cx, &function).map(Value::Bool)
        }
        (StdOp::FiniteSetsExtQuantify, [E { expr: set, .. }, O { op, .. }]) => {
            fold.quantify(cx, *set, op)
        }
        _ => return None,
    })
}

/// How a sequence is folded.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Along {
    /// `FoldFunction`: `op(s[i], acc)` from the first element.
    Function,
    /// `FoldLeft`: `op(acc, s[i])` from the first element.
    Left,
    /// `FoldRight`: `op(s[i], acc)` from the last element.
    Right,
}

/// Where a fold is read.
struct Fold<'a> {
    env: &'a Env,
    assigned: &'a Assigned,
}

impl Fold<'_> {
    fn eval(&mut self, cx: &mut Cx<'_>, expr: ExprId) -> Result<Value, Error> {
        eval::eval(cx, expr, self.env, self.assigned)
    }

    /// The operator argument `op` applied to `values`.
    fn apply(&mut self, cx: &mut Cx<'_>, op: &OpRef, values: Vec<Value>) -> Result<Value, Error> {
        if let Some(op) = standard(cx, op) {
            return numeric::numeric(cx, op, &values);
        }
        eval::core::apply_values(cx, op, values, self.env, self.assigned)
    }

    /// `acc` with `item` folded in where `present` holds, the operator read
    /// only there.
    fn step(
        &mut self,
        cx: &mut Cx<'_>,
        op: &OpRef,
        values: Vec<Value>,
        present: &Bdd,
        acc: &Value,
    ) -> Result<Value, Error> {
        let next = ops::narrowed(cx, present, |cx| self.apply(cx, op, values))?;
        if cx.manager.is_true(present) {
            Ok(next)
        } else {
            ops::select(cx, present, &next, acc)
        }
    }

    /// `FoldSet(op, base, set)`: `op(member, acc)` for each member.
    fn set(
        &mut self,
        cx: &mut Cx<'_>,
        op: &OpRef,
        base: ExprId,
        set: ExprId,
    ) -> Result<Value, Error> {
        let mut acc = self.eval(cx, base)?;
        let set = self.eval(cx, set)?;
        for (key, present) in ordered(cx, op, &members(cx, &set)?)? {
            let item = ops::bound_value(cx, &key)?;
            acc = self.step(cx, op, vec![item, acc.clone()], &present, &acc)?;
        }
        Ok(acc)
    }

    /// `FoldFunction(op, base, f)` and, over `indices`,
    /// `FoldFunctionOnSet`: `op(f[x], acc)` for each argument `x`.
    fn function(
        &mut self,
        cx: &mut Cx<'_>,
        op: &OpRef,
        base: ExprId,
        function: ExprId,
        indices: Option<ExprId>,
    ) -> Result<Value, Error> {
        let mut acc = self.eval(cx, base)?;
        let function = self.eval(cx, function)?;
        let Value::Function(function) = function else {
            // A tuple's elements from the first, each the first operand.
            let Some(indices) = indices else {
                return self.along(cx, op, &acc, &function, Along::Function);
            };
            let indices = self.eval(cx, indices)?;
            let indices = members(cx, &indices)?;
            return self.tuple_on(cx, op, &acc, &function, &indices);
        };
        let arguments = if let Some(indices) = indices {
            let indices = self.eval(cx, indices)?;
            members(cx, &indices)?
        } else {
            let truth = cx.manager.constant(true);
            function
                .0
                .keys()
                .map(|key| (key.clone(), truth.clone()))
                .collect()
        };
        for (key, present) in ordered(cx, op, &arguments)? {
            let Some(item) = function.0.get(&key) else {
                ops::partial(cx, &present, "function applied outside its domain")?;
                continue;
            };
            acc = self.step(cx, op, vec![item.clone(), acc.clone()], &present, &acc)?;
        }
        Ok(acc)
    }

    /// `FoldFunctionOnSet` over each tuple `value` can be, a function on
    /// `1..n`: `op(s[i], acc)` for each `i` of `indices`.
    fn tuple_on(
        &mut self,
        cx: &mut Cx<'_>,
        op: &OpRef,
        base: &Value,
        value: &Value,
        indices: &[(Key, Bdd)],
    ) -> Result<Value, Error> {
        let value = structural::whole(cx, value)?;
        let alternatives: Vec<(Vec<Key>, Bdd)> = sequences::sequences(cx, &value, "a fold")?
            .into_iter()
            .map(|(items, guard)| (items.to_vec(), guard.clone()))
            .collect();
        let arguments = ordered(cx, op, indices)?;
        let total = alternatives.len();
        let mut result: Option<Value> = None;
        for (items, guard) in alternatives {
            let folded = ops::narrowed(cx, &guard, |cx| {
                let mut acc = base.clone();
                for (index, present) in &arguments {
                    let item = index
                        .as_integer()
                        .and_then(|index| usize::try_from(index).ok())
                        .and_then(|index| index.checked_sub(1))
                        .and_then(|at| items.get(at));
                    let Some(item) = item else {
                        ops::partial(cx, present, "function applied outside its domain")?;
                        continue;
                    };
                    let item = ops::bound_value(cx, item)?;
                    acc = self.step(cx, op, vec![item, acc.clone()], present, &acc)?;
                }
                Ok(acc)
            })?;
            result = Some(match result {
                Some(earlier) => ops::select_among(cx, total, &guard, &folded, &earlier)?,
                None => folded,
            });
        }
        result.ok_or_else(|| Error::refusal("fold over a value that is not a sequence"))
    }

    /// `FoldLeft(op, base, s)`, `op(acc, s[i])` from the first element, and
    /// `FoldRight(op, s, base)`, `op(s[i], acc)` from the last.
    fn sequence(
        &mut self,
        cx: &mut Cx<'_>,
        op: &OpRef,
        base: ExprId,
        sequence: ExprId,
        left: bool,
    ) -> Result<Value, Error> {
        let acc = self.eval(cx, base)?;
        let sequence = self.eval(cx, sequence)?;
        let along = if left { Along::Left } else { Along::Right };
        self.along(cx, op, &acc, &sequence, along)
    }

    /// The fold of each sequence `value` can be, chosen by its condition.
    fn along(
        &mut self,
        cx: &mut Cx<'_>,
        op: &OpRef,
        base: &Value,
        value: &Value,
        along: Along,
    ) -> Result<Value, Error> {
        let value = match value {
            Value::Function(function) => match eval::records::function_tuple(cx, function)? {
                Some(tuples) => tuples.into(),
                None => return Err(Error::refusal("fold over a value that is not a sequence")),
            },
            other => structural::whole(cx, other)?,
        };
        let alternatives: Vec<(Vec<Key>, Bdd)> = sequences::sequences(cx, &value, "a fold")?
            .into_iter()
            .map(|(items, guard)| (items.to_vec(), guard.clone()))
            .collect();
        let total = alternatives.len();
        let mut result: Option<Value> = None;
        for (mut items, guard) in alternatives {
            if along == Along::Right {
                items.reverse();
            }
            let folded = ops::narrowed(cx, &guard, |cx| {
                let mut acc = base.clone();
                for item in &items {
                    let item = ops::bound_value(cx, item)?;
                    let operands = if along == Along::Left {
                        vec![acc, item]
                    } else {
                        vec![item, acc]
                    };
                    acc = self.apply(cx, op, operands)?;
                }
                Ok(acc)
            })?;
            result = Some(match result {
                Some(earlier) => ops::select_among(cx, total, &guard, &folded, &earlier)?,
                None => folded,
            });
        }
        result.ok_or_else(|| Error::refusal("fold over a value that is not a sequence"))
    }

    /// A sequence search tests each position only while it is in the
    /// domain and no earlier position in the requested order has matched.
    /// Zero is the result for an empty sequence or an unsuccessful search.
    fn position(
        &mut self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        op: &OpRef,
        last: bool,
    ) -> Result<Value, Error> {
        let value = self.eval(cx, expr)?;
        let value = eval::records::tuple_of(cx, value)?;
        let Some(sequence) = structural::as_sequence(cx, &value)? else {
            let name = if last {
                "SelectLastInSeq"
            } else {
                "SelectInSeq"
            };
            return Err(Error::refusal(format!("sequence operand for {name}")));
        };
        let Value::Members(positions) = structural::domain(cx, &sequence)? else {
            return Err(Error::Bug("a sequence domain is not a set".to_owned()));
        };
        require(
            positions.items.len() <= sequences::SEQUENCE_LIMIT,
            "sequence search exceeds 16384 positions",
        )?;
        let mut remaining = cx.manager.constant(true);
        let mut out = Atom::default();
        let mut order = positions.items.iter().enumerate();
        while let Some((index, (key, present))) = if last {
            order.next_back()
        } else {
            order.next()
        } {
            let active = cx.manager.and(&remaining, present)?;
            if cx.manager.is_false(&active) {
                continue;
            }
            let Some(slot) = sequence.slots.get(index) else {
                return Err(Error::Bug(
                    "a sequence position outside its slots".to_owned(),
                ));
            };
            let matched = ops::narrowed(cx, &active, |cx| {
                let answer = self.apply(cx, op, vec![slot.clone()])?;
                crate::dialect::boolean(cx, &answer)
            })?;
            let selected = cx.manager.and(&active, &matched)?;
            if !cx.manager.is_false(&selected) {
                let rest = cx.manager.not(&selected)?;
                remaining = cx.manager.and(&remaining, &rest)?;
                out.0.insert(key.clone(), selected);
                if cx.manager.is_false(&remaining) {
                    break;
                }
            }
        }
        if !cx.manager.is_false(&remaining) {
            out.0.insert(Key::Int(0), remaining);
        }
        Ok(out.into())
    }

    /// `Quantify(S, P)`: how many members pass the test.
    fn quantify(&mut self, cx: &mut Cx<'_>, set: ExprId, test: &OpRef) -> Result<Value, Error> {
        let set = self.eval(cx, set)?;
        let mut passing = Members::default();
        for (key, present) in members(cx, &set)? {
            let item = ops::bound_value(cx, &key)?;
            let held = ops::narrowed(cx, &present, |cx| self.apply(cx, test, vec![item]))?;
            let held = crate::dialect::boolean(cx, &held)?;
            let both = cx.manager.and(&present, &held)?;
            passing.items.insert(key, both);
        }
        numeric::numeric(cx, StdOp::FiniteSetsCardinality, &[passing.into()])
    }
}

/// Whether no two arguments of `function` have equal results. As in TLC,
/// every pair of results must be comparable.
fn injective(cx: &mut Cx<'_>, function: &Value) -> Result<Bdd, Error> {
    if let Value::Function(function) = function {
        let values: Vec<&Value> = function.0.values().collect();
        let mut distinct = cx.manager.constant(true);
        for (index, left) in values.iter().enumerate() {
            for right in &values[index + 1..] {
                let equal = eval::core::equal(cx, (*left).clone(), (*right).clone())?;
                let differ = cx.manager.not(&equal)?;
                distinct = cx.manager.and(&distinct, &differ)?;
            }
        }
        return Ok(distinct);
    }
    let whole = structural::whole(cx, function)?;
    let mut distinct = cx.manager.constant(false);
    for (items, guard) in sequences::sequences(cx, &whole, "IsInjective")? {
        if let Err(error) = ops::comparable([items.iter()]) {
            let Error::Refusal(reason) = &error else {
                return Err(error);
            };
            ops::partial(cx, guard, reason)?;
            continue;
        }
        let seen: HashSet<&Key> = items.iter().collect();
        if seen.len() == items.len() {
            distinct = cx.manager.or(&distinct, guard)?;
        }
    }
    Ok(distinct)
}

/// The candidates of a set with their conditions.
fn members(cx: &Cx<'_>, set: &Value) -> Result<Vec<(Key, Bdd)>, Error> {
    let Value::Members(set) = set else {
        return Err(Error::refusal("fold over a value that is not a finite set"));
    };
    Ok(set
        .items
        .iter()
        .filter(|(key, when)| !key.is_padding() && !cx.manager.is_false(when))
        .map(|(key, when)| (key.clone(), when.clone()))
        .collect())
}

/// The candidates in the order `op` folds them.
fn ordered(cx: &Cx<'_>, op: &OpRef, candidates: &[(Key, Bdd)]) -> Result<Vec<(Key, Bdd)>, Error> {
    let mut out = candidates.to_vec();
    if out.iter().all(|(key, _)| key.as_integer().is_some()) {
        out.sort_by_cached_key(|(key, _)| key.as_integer());
    } else {
        require(out.len() < 2 || unordered(cx, op)?, ORDER)?;
    }
    Ok(out)
}

/// The standard operator `op` names, directly or as its definition.
fn standard(cx: &Cx<'_>, op: &OpRef) -> Option<StdOp> {
    match op {
        OpRef::Std(op) => Some(*op),
        OpRef::Def(def) => cx.ir.def(*def).std,
        _ => None,
    }
}

/// Whether folding `op(member, acc)` gives one result in every order: `op`
/// is `+`, `*`, `\cup` or `\cap`, or a `LAMBDA` or definition that applies
/// one of them to its second parameter and to an expression that does not
/// read it.
fn unordered(cx: &Cx<'_>, op: &OpRef) -> Result<bool, Error> {
    let commutes = |op: StdOp| {
        matches!(
            op,
            StdOp::IntegersPlus | StdOp::NaturalsPlus | StdOp::IntegersTimes | StdOp::NaturalsTimes
        )
    };
    if let Some(op) = standard(cx, op) {
        return Ok(commutes(op));
    }
    if matches!(op, OpRef::Builtin(BuiltinOp::Cup | BuiltinOp::Cap)) {
        return Ok(true);
    }
    let OpRef::Def(def) = op else {
        return Ok(false);
    };
    let body = cx.ir.def(*def).body;
    let operands: Vec<ExprId> = match &eval::node(cx.ir, body)?.expr {
        Expr::Apply {
            callee: OpRef::Std(op),
            args,
        } if commutes(*op) => args
            .iter()
            .filter_map(|arg| match arg {
                Arg::Expr { expr, .. } => Some(*expr),
                Arg::Op { .. } => None,
            })
            .collect(),
        Expr::Builtin {
            op: BuiltinOp::Cup | BuiltinOp::Cap,
            args,
        } => args.to_vec(),
        _ => return Ok(false),
    };
    let [left, right] = operands.as_slice() else {
        return Ok(false);
    };
    let accumulator = LocalRef {
        up: 0,
        slot: Slot(1),
    };
    let is_accumulator = |expr: ExprId| {
        eval::node(cx.ir, expr)
            .map(|node| matches!(node.expr, Expr::Local(local) if local == accumulator))
    };
    Ok((is_accumulator(*left)? && !reads_second(cx, *right)?)
        || (is_accumulator(*right)? && !reads_second(cx, *left)?))
}

/// Whether `expr` may read slot 1, the second parameter.
fn reads_second(cx: &Cx<'_>, expr: ExprId) -> Result<bool, Error> {
    let node = &eval::node(cx.ir, expr)?.expr;
    match node {
        Expr::Local(local) => return Ok(local.slot == Slot(1)),
        // Bodies that are not children of the expression.
        Expr::Let { .. } => return Ok(true),
        Expr::Apply { args, .. } if args.iter().any(|arg| matches!(arg, Arg::Op { .. })) => {
            return Ok(true);
        }
        _ => {}
    }
    for child in node.children() {
        if reads_second(cx, child)? {
            return Ok(true);
        }
    }
    Ok(false)
}
