//! The shape rule for a subscript `v` of `ENABLED <<A>>_v` whose primed
//! variables `A` may leave free (D-060). Both of dive's evaluators walk a
//! subscript with [`step`] and stop at [`MAX_DEPTH`], so they follow the
//! same constructs to the same depth; each resolves references (definitions,
//! arguments, `LET` values, substitutions) in its own environment.

use crate::{DefId, Expr, ExprId, Ir, SubstBinding, VarId};

/// How deep a subscript is followed: a step past this depth is not followed.
pub const MAX_DEPTH: u32 = 64;

/// One step of the walk over a subscript.
#[derive(Debug, Clone, Copy)]
pub enum Step<'a> {
    /// An unprimed state variable: a component of the subscript.
    Var(VarId),
    /// A tuple: each item is followed.
    Tuple(&'a [ExprId]),
    /// A label or a selector: its body is followed.
    Body(ExprId),
    /// `LET defs IN body`: the body is followed with the definitions bound.
    Let(&'a [DefId], ExprId),
    /// An `INSTANCE` substitution: the body is followed with the bindings
    /// bound.
    Subst(&'a [SubstBinding], ExprId),
    /// A reference to resolve in the evaluator's environment: a definition,
    /// an operator applied to arguments, a `LET` value, an argument, a
    /// constant or a substituted declaration. Its target is followed.
    Reference,
    /// Anything else: the subscript computes a value from its operands, so
    /// it may not change when a free variable does, and it is not followed.
    Opaque,
}

/// The step at `e`.
#[must_use]
pub fn step(ir: &Ir, e: ExprId) -> Step<'_> {
    match &ir.node(e).expr {
        Expr::Var { var, primed: false } => Step::Var(*var),
        Expr::Tuple(items) => Step::Tuple(items),
        Expr::Label { body, .. } | Expr::Selected(body) => Step::Body(*body),
        Expr::Let { defs, body } => Step::Let(defs, *body),
        Expr::Subst { bindings, body } => Step::Subst(bindings, *body),
        Expr::Def(_)
        | Expr::Apply { .. }
        | Expr::Local(_)
        | Expr::Const(_)
        | Expr::SubstRef { primed: false, .. } => Step::Reference,
        _ => Step::Opaque,
    }
}
