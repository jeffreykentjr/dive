//! Which action conjuncts are one Boolean guard.

use crate::error::{Error, require};
use crate::eval::{self};
use dive_ir::{BuiltinOp, Expr, ExprId, JunctionKind, Level, OpRef, QuantKind, StdOp};

/// The builtins a guard may apply: `=`, `/=`, `\in`, `\notin` and
/// `\subseteq`.
pub(super) fn guard_builtin(op: BuiltinOp) -> bool {
    matches!(
        op,
        BuiltinOp::Eq | BuiltinOp::Neq | BuiltinOp::In | BuiltinOp::NotIn | BuiltinOp::Subseteq
    )
}

/// `node` without the labels around it.
fn unlabeled<'a>(
    ir: &'a dive_ir::Ir,
    mut node: &'a dive_ir::Node,
) -> Result<&'a dive_ir::Node, Error> {
    while let Expr::Label { body, .. } = &node.expr {
        node = eval::node(ir, *body)?;
    }
    Ok(node)
}

/// Refuses `node` unless it is an action conjunct read as one Boolean
/// guard. Kept out of line so that the witness walk's frame stays small on
/// long conjunctions.
///
/// # Errors
///
/// The refusal `unsupported action guard: <tag>`.
#[inline(never)]
pub(super) fn admit_guard(ir: &dive_ir::Ir, node: &dive_ir::Node) -> Result<(), Error> {
    let node = unlabeled(ir, node)?;
    let admitted = match &node.expr {
        // The witness walk already expanded LETs and arguments in action
        // position. A remaining local is a value such as a bound Boolean.
        Expr::Local(_)
        | Expr::Bool(_)
        | Expr::Not(_)
        | Expr::Equiv(..)
        | Expr::Const(_)
        | Expr::Enabled(_)
        | Expr::Var { primed: false, .. } => true,
        // TLC walks the conclusion of `A => B` as an action where A holds,
        // so B could count several witnesses; a single test counts one.
        Expr::Implies(_, conclusion) => one_test(ir, eval::node(ir, *conclusion)?)?,
        Expr::Quant {
            kind: QuantKind::Forall,
            body,
            ..
        } => {
            matches!(node.level, Level::Constant | Level::State)
                && one_path(ir, eval::node(ir, *body)?, 0)?
        }
        Expr::Builtin { op, .. } => guard_builtin(*op),
        _ => one_path(ir, node, 0)?,
    };
    require(
        admitted,
        &format!("unsupported action guard: {}", node.expr.tag()),
    )
}

/// Field selections on a literal record or local read an already
/// evaluated value. Indexing a function stored in such a field can
/// instead walk the function body as an action.
fn evaluated_field(ir: &dive_ir::Ir, node: &dive_ir::Node, depth: usize) -> Result<bool, Error> {
    let mut receiver = node;
    for _ in depth..=ONE_PATH_DEPTH {
        let Expr::RecordSelect { record, .. } = &receiver.expr else {
            return Ok(false);
        };
        receiver = eval::node(ir, *record)?;
        if matches!(receiver.expr, Expr::Record(_) | Expr::Local(_)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the conclusion `node` of an implication is read as one test.
pub(super) fn one_test(ir: &dive_ir::Ir, node: &dive_ir::Node) -> Result<bool, Error> {
    let node = unlabeled(ir, node)?;
    Ok(match &node.expr {
        Expr::Bool(_) | Expr::Const(_) | Expr::Var { .. } | Expr::Not(_) | Expr::Equiv(..) => true,
        Expr::Builtin { op, .. } => guard_builtin(*op),
        _ => one_path(ir, node, 0)?,
    })
}

/// Whether `node` is a formula over the current state that TLC's successor
/// walk, and Core's, follows along one path, so that one witness guarded
/// by its value is exact. Its leaves are `TRUE`, constants, unprimed
/// variables, function applications and field selections rooted at a state
/// variable, a field of a literal record or local, `~`, `<=>` and
/// the tests of [`guard_builtin`], joined by `/\`, by `=>` (TLC walks the
/// conclusion where the premise holds) and by bounded `\A` (walked as the
/// conjunction of its instances). A
/// disjunction, `\E`, `IF`, `CASE` or an operator call may branch and is
/// not one path; nor is a formula nested deeper than [`ONE_PATH_DEPTH`].
pub(super) fn one_path(
    ir: &dive_ir::Ir,
    node: &dive_ir::Node,
    depth: usize,
) -> Result<bool, Error> {
    let node = unlabeled(ir, node)?;
    if depth > ONE_PATH_DEPTH || !matches!(node.level, Level::Constant | Level::State) {
        return Ok(false);
    }
    Ok(match &node.expr {
        Expr::Bool(_)
        | Expr::Const(_)
        | Expr::Not(_)
        | Expr::Equiv(..)
        | Expr::Var { primed: false, .. } => true,
        Expr::RecordSelect { .. } if evaluated_field(ir, node, depth)? => true,
        // A stored value can be read through any chain of fields and indices.
        // A constructed function can branch when TLC walks its body as an action.
        Expr::FcnApply { fcn: receiver, .. }
        | Expr::RecordSelect {
            record: receiver, ..
        } => {
            let receiver = eval::node(ir, *receiver)?;
            matches!(
                receiver.expr,
                Expr::Var { .. } | Expr::FcnApply { .. } | Expr::RecordSelect { .. }
            ) && !evaluated_field(ir, receiver, depth)?
                && one_path(ir, receiver, depth + 1)?
        }
        Expr::Builtin { op, .. } => guard_builtin(*op),
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for &item in items {
                if !one_path(ir, eval::node(ir, item)?, depth + 1)? {
                    return Ok(false);
                }
            }
            true
        }
        Expr::Implies(_, conclusion) => one_path(ir, eval::node(ir, *conclusion)?, depth + 1)?,
        Expr::Quant {
            kind: QuantKind::Forall,
            bounds,
            body,
        } => {
            bounds.iter().all(|bound| bound.domain.is_some())
                && one_path(ir, eval::node(ir, *body)?, depth + 1)?
        }
        _ => false,
    })
}

/// The deepest nesting [`one_path`] reads.
pub(super) const ONE_PATH_DEPTH: usize = 64;

/// Whether TLC reads `expr` as one Boolean wherever it stands: a constant,
/// a negation, a comparison, or a conjunction of such guards. A disjunct of
/// this shape gives one witness where it holds.
pub(super) fn plain_guard(ir: &dive_ir::Ir, expr: ExprId) -> Result<bool, Error> {
    Ok(match &unlabeled(ir, eval::node(ir, expr)?)?.expr {
        Expr::Const(_) | Expr::Bool(_) | Expr::Not(_) => true,
        Expr::Builtin { op, .. } => guard_builtin(*op),
        Expr::Apply {
            callee: OpRef::Std(op),
            ..
        } => matches!(
            op,
            StdOp::NaturalsLeq
                | StdOp::NaturalsGeq
                | StdOp::NaturalsLt
                | StdOp::NaturalsGt
                | StdOp::IntegersLeq
                | StdOp::IntegersGeq
                | StdOp::IntegersLt
                | StdOp::IntegersGt
        ),
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for &item in items {
                if !plain_guard(ir, item)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    })
}
