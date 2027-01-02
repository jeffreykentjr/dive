//! The evaluator: one arm per expression tag.
//!
//! [`eval`] is Python's `self.eval`: it asks the dialect, then dispatches in
//! [`base`], which is `SourceModel.eval`. The arms keep the Python order
//! where two tests can both match: a standard-operator application comes
//! before a user call, and a definition the configuration overrides is read
//! as a value inside [`core::def`].
//!
//! This file is complete. Each arm calls a function in the file of the slice
//! that ports that tag, and a tag, builtin or standard operator that dialect
//! support adds goes to its file in `families`, so neither edits the
//! dispatch:
//!
//! | File | Tags |
//! |---|---|
//! | [`core`] | `Bool` `Num` `Str` `Var` `Local` `Const` `Def` `Apply` `FcnSet` `FcnCons` `FcnApply` `SetEnum` `Except` `ExceptAt` `Junction` `Not` `Implies` `If` `Builtin` `Quant` |
//! | [`numeric`] | `Apply` of a standard operator |
//! | [`sequences`] | `Apply` of a `Sequences` operator, through [`numeric`] |
//! | [`records`] | `Record` `RecordSet` `RecordSelect` `Tuple` `Cartesian` |
//! | [`comprehension`] | `Let` `SetFilter` `SetMap` |
//! | [`pair_exclusion`] | the pair-exclusion shortcut of `Quant` |
//! | [`domain`] | `Builtin` `Domain`, through [`core`] |
//! | [`queries`] | which bindings `ENABLED` reads again, for [`core`] and [`comprehension`] |
//! | [`structural`] | sequences of a structural layout, through [`sequences`] and [`core`] |
//! | [`choose`] | `Quant` of kind `Choose`, through [`core`] |
//! | `functions` | the members of a set of functions, for the binders of [`core`] |
//!
//! Any other tag is refused as `IR expression <tag>`, as in Python.

use dive_ir::{Expr, ExprId, Ir, Node, OpRef};

use crate::error::Error;
use crate::model::{Assigned, Cx, Env};
use crate::value::Value;

pub mod choose;
pub mod comprehension;
pub mod core;
pub mod domain;
pub(crate) mod families;
pub(crate) mod functions;
pub mod named_sets;
pub mod numeric;
pub mod pair_exclusion;
pub mod queries;
pub mod records;
pub mod sequences;
pub(crate) mod sparse;
pub mod structural;

/// The node of `expr`.
///
/// # Errors
///
/// [`Error::Bug`] when the document names an expression its specification
/// does not have.
pub fn node(ir: &Ir, expr: ExprId) -> Result<&Node, Error> {
    ir.nodes().get(expr.index()).ok_or_else(|| {
        Error::Bug(format!(
            "expression {} is outside the specification",
            expr.0
        ))
    })
}

/// The value of `expr` under `env`, with `assigned` holding the state
/// variables assigned so far on this branch.
///
/// # Errors
///
/// A refusal of the expression, a stop, or a nesting deeper than the
/// session's depth limit.
pub fn eval(cx: &mut Cx<'_>, expr: ExprId, env: &Env, assigned: &Assigned) -> Result<Value, Error> {
    cx.reading(expr, |cx| {
        cx.nested(|cx| {
            let dialect = cx.dialect;
            match dialect.eval(cx, expr, env, assigned)? {
                Some(value) => Ok(value),
                None => base(cx, expr, env, assigned),
            }
        })
    })
}

/// The base evaluator, without the dialect's override of this expression:
/// Python's `super().eval`. Subexpressions still go through [`eval`].
///
/// # Errors
///
/// A refusal of the expression or a stop.
pub fn base(cx: &mut Cx<'_>, expr: ExprId, env: &Env, assigned: &Assigned) -> Result<Value, Error> {
    let ir = cx.ir;
    match &node(ir, expr)?.expr {
        Expr::Let { defs, body } => comprehension::let_in(cx, defs, *body, env, assigned),
        Expr::SetFilter { bound, pred } => {
            comprehension::set_filter(cx, bound, *pred, env, assigned)
        }
        Expr::SetMap {
            expr: element,
            bounds,
        } => comprehension::set_map(cx, *element, bounds, env, assigned),
        Expr::Num(text) => core::num(cx, text),
        Expr::Apply {
            callee: OpRef::Std(op),
            args,
        } => families::std_op(cx, *op, args, env, assigned)
            .unwrap_or_else(|| numeric::apply_std(cx, *op, args, env, assigned)),
        Expr::Str(text) => core::string(cx, text),
        Expr::Bool(flag) => core::boolean(cx, *flag),
        Expr::Var { var, primed } => core::var(cx, *var, *primed, assigned),
        Expr::Local(local) => core::local(cx, *local, env, assigned),
        Expr::Const(constant) => core::constant(cx, *constant),
        Expr::Def(def) => core::def(cx, *def, env, assigned),
        Expr::Apply { callee, args } => core::apply(cx, callee, args, env, assigned),
        Expr::Record(fields) => records::record(cx, fields, env, assigned),
        Expr::RecordSet(fields) => records::record_set(cx, fields, env, assigned),
        Expr::RecordSelect { record, field } => {
            records::record_select(cx, *record, field, env, assigned)
        }
        Expr::Tuple(items) => records::tuple(cx, items, env, assigned),
        Expr::Cartesian(items) => records::cartesian(cx, items, env, assigned),
        Expr::FcnSet { domain, range } => core::fcn_set(cx, *domain, *range, env, assigned),
        Expr::FcnCons { bounds, body } => core::fcn_cons(cx, bounds, *body, env, assigned),
        Expr::Quant { kind, bounds, body } => {
            if !cx.model.reading_init
                && cx.dialect.pair_exclusion()
                && let Some(excluded) =
                    pair_exclusion::pair_exclusion(cx, *kind, bounds, *body, env, assigned)?
            {
                return Ok(excluded);
            }
            core::quant(cx, *kind, bounds, *body, env, assigned)
        }
        Expr::FcnApply { fcn, arg } => core::fcn_apply(cx, *fcn, *arg, env, assigned),
        Expr::SetEnum(items) => core::set_enum(cx, items, env, assigned),
        Expr::ExceptAt => core::except_at(cx, env),
        Expr::Except { base, updates } => core::except(cx, *base, updates, env, assigned),
        Expr::Junction { kind, items, .. } => core::junction(cx, *kind, items, env, assigned),
        Expr::Not(operand) => core::not(cx, *operand, env, assigned),
        Expr::Implies(premise, conclusion) => {
            core::implies(cx, *premise, *conclusion, env, assigned)
        }
        Expr::Equiv(left, right) => core::equiv(cx, *left, *right, env, assigned),
        Expr::If { cond, then, other } => {
            core::if_then_else(cx, *cond, *then, *other, env, assigned)
        }
        Expr::Builtin { op, args } => families::builtin(cx, *op, args, env, assigned)
            .unwrap_or_else(|| core::builtin(cx, *op, args, env, assigned)),
        Expr::Prime(operand) => core::prime(cx, *operand, env, assigned),
        Expr::Unchanged(operand) => {
            crate::step_box::unchanged(cx, *operand, env, assigned).map(Value::Bool)
        }
        Expr::RecFcn { .. } => families::recursion::whole(cx, expr, env, assigned),
        other => families::expr(cx, other, env, assigned)
            .unwrap_or_else(|| Err(Error::Refusal(format!("IR expression {}", other.tag())))),
    }
}
