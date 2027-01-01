//! Effects that replay performs without a trace: `Print` and `PrintT` write
//! nothing, and a register that `TLCSet` writes is never read
//! ([`crate::validate`]). Their arguments are evaluated as in the search.

use dive_ir::{Effects, Expr, ExprId, Ir, OpRef, StdOp};
use dive_model::Model;

/// Whether `expr` can have an effect that replay does not leave out
/// ([`only_silent`]), such as a random draw or I/O.
pub(crate) fn acts(model: &Model, expr: ExprId) -> bool {
    model.ir.node(expr).effects.intersects(Effects::IMPURE) && !only_silent(&model.ir, expr)
}

/// Whether every effect `root` can have, through the definitions it uses, is
/// `Print`, `PrintT` or `TLCSet`. The host refuses a `TLCSet` of a string,
/// which can act on the run, when it is evaluated.
pub(crate) fn only_silent(ir: &Ir, root: ExprId) -> bool {
    only(ir, root, |op| {
        matches!(op, StdOp::TlcPrint | StdOp::TlcPrintT | StdOp::TlcTLCSet)
    })
}

/// Whether every impure operator `root` can apply, through the definitions
/// it uses, is one of `allowed`.
pub(crate) fn only(ir: &Ir, root: ExprId, allowed: impl Fn(StdOp) -> bool) -> bool {
    let mut seen = vec![false; ir.nodes().len()];
    let mut pending = vec![root];
    while let Some(at) = pending.pop() {
        let Some(slot) = seen.get_mut(at.index()) else {
            return false;
        };
        if std::mem::replace(slot, true) {
            continue;
        }
        let node = ir.node(at);
        if !node.effects.intersects(Effects::IMPURE) {
            continue;
        }
        match &node.expr {
            Expr::Def(def) => pending.push(ir.def(*def).body),
            Expr::Let { defs, .. } => pending.extend(defs.iter().map(|d| ir.def(*d).body)),
            _ => {}
        }
        for op in node.expr.op_refs() {
            let std = match op {
                OpRef::Std(op) => Some(*op),
                OpRef::Def(def) => {
                    pending.push(ir.def(*def).body);
                    ir.def(*def).std
                }
                OpRef::Builtin(_) | OpRef::Unbound(_) => None,
                OpRef::Param(_) | OpRef::Const(_) | OpRef::Subst(_) => return false,
            };
            if std.is_some_and(|op| op.impure() && !allowed(op)) {
                return false;
            }
        }
        node.expr.for_each_child(|child| pending.push(child));
    }
    true
}
