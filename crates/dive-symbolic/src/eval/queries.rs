//! Bindings read again inside `ENABLED`.
//!
//! An operator argument or a `LET` value stands for its expression. In
//! `Op(p) == ENABLED (x' = 1 /\ p = 5)` the `x'` of `Op(x')` is therefore
//! the successor `ENABLED` looks for, not the one the enclosing action has
//! assigned, and TLC reads it so. A value read when the binding was made
//! holds outside the query only. A binding that reads the successor keeps
//! its expression beside that value ([`Env::bind_source`]), and a use at a
//! deeper [`Model::query`](crate::model::Model::query) reads it again.
//!
//! A bound variable of a quantifier, a set or a function is a value, the
//! same inside the query as outside.

use std::collections::{HashMap, HashSet};

use dive_ir::{DefId, DefScope, Expr, ExprId, Ir, Level, OpRef};

use crate::model::{Cx, Env};

/// Whether a binding to the value of `expr` keeps its expression: it reads
/// the successor, or it is `stale`, a value of the current state, and the
/// specification reads bindings in another one: by a `\cdot`, whose second
/// action starts there, or by the prime of an argument or `LET` value.
#[must_use]
pub fn keeps_source(cx: &Cx<'_>, expr: ExprId, env: &Env, stale: bool) -> bool {
    stale && (cx.model.has_compositions || cx.model.primes_bindings)
        || reads_successor(cx, expr, env)
}

/// Whether the specification has an `e'` other than a primed variable, or an
/// `UNCHANGED` that names a parameter or `LET` value.
#[must_use]
pub fn names_successor(ir: &Ir) -> bool {
    ir.nodes().iter().any(|node| match &node.expr {
        Expr::Prime(_) => true,
        Expr::Unchanged(operand) => {
            let mut pending = vec![*operand];
            while let Some(expr) = pending.pop() {
                match ir.expr(expr) {
                    Expr::Local(_) => return true,
                    Expr::Tuple(items) => pending.extend(items),
                    _ => {}
                }
            }
            false
        }
        _ => false,
    })
}

/// Whether the value of `expr`, read in `env`, can depend on the successor:
/// it names a primed variable, itself or through the operators, arguments
/// and `LET` values it uses. `ENABLED` inside `expr` has a successor of its
/// own. Always false for a specification without `ENABLED`, where nothing
/// asks.
#[must_use]
pub fn reads_successor(cx: &Cx<'_>, expr: ExprId, env: &Env) -> bool {
    cx.model.has_queries && depends_on_successor(cx, expr, env)
}

/// As [`reads_successor`], for any specification. One without `ENABLED` is
/// read by its levels alone.
#[must_use]
pub fn depends_on_successor(cx: &Cx<'_>, expr: ExprId, env: &Env) -> bool {
    let ir = cx.ir;
    let mut seen: HashSet<(ExprId, *const Env)> = HashSet::new();
    // Each expression with the depth of the frame it stands in and the
    // innermost frame bound outside it. The IR levels a parameter as
    // constant, so a level below action does not settle an expression that
    // names one.
    let mut pending: Vec<(ExprId, u32, &Env)> = vec![(expr, env.depth(), env)];
    while let Some((expr, depth, env)) = pending.pop() {
        if !seen.insert((expr, std::ptr::from_ref(env))) {
            continue;
        }
        let node = ir.node(expr);
        if matches!(node.expr, Expr::Enabled(_)) {
            continue;
        }
        let successor = |def: DefId| {
            ir.def(def).level >= Level::Action || cx.model.successor_definitions.contains(&def)
        };
        if node.level >= Level::Action || ir.walked(expr).is_some_and(successor) {
            return true;
        }
        // The frame `up` frames out, when it was bound outside `expr`.
        let bound = |up: u32| {
            let outer = depth.checked_sub(up)?;
            env.frame(env.depth().checked_sub(outer)?)
        };
        let mut defs: Vec<DefId> = Vec::new();
        match &node.expr {
            Expr::Local(local) => {
                if let Some(frame) = bound(local.up) {
                    if frame.has_source(local.slot) {
                        return true;
                    }
                    if let Some(lazy) = frame.unread(local.slot) {
                        pending.push((lazy.body, lazy.env.depth(), &lazy.env));
                    }
                }
            }
            Expr::Def(def) => defs.push(*def),
            Expr::Let { defs: local, .. } => defs.extend(local.iter().copied()),
            _ => {}
        }
        for op in node.expr.op_refs() {
            match op {
                OpRef::Def(def) => defs.push(*def),
                OpRef::Param(local) => {
                    let Some(closure) =
                        bound(local.up).and_then(|frame| frame.operator(local.slot))
                    else {
                        continue;
                    };
                    let definition = ir.def(closure.def);
                    if successor(closure.def) {
                        return true;
                    }
                    if let Some(parent) = closure.parent.as_deref() {
                        pending.push((definition.body, definition.depth, parent));
                    }
                }
                _ => {}
            }
        }
        for def in defs {
            let definition = ir.def(def);
            if successor(def) {
                return true;
            }
            // A top-level body names nothing of this frame; its arguments
            // are children of the application.
            match definition.scope {
                DefScope::LetValue { .. } => pending.push((definition.body, depth, env)),
                DefScope::Local { .. } | DefScope::Inline { .. } => {
                    pending.push((definition.body, definition.depth, env));
                }
                DefScope::TopLevel => {}
            }
        }
        node.expr
            .for_each_child(|child| pending.push((child, depth, env)));
    }
    false
}

/// The definitions of `ir` whose bodies name a primed variable outside
/// `ENABLED`, themselves or through the definitions they use. SANY's level
/// misses those that do so only as an operand of `*`, which its module
/// defines without using them.
#[must_use]
pub fn successor_definitions(ir: &Ir) -> HashSet<DefId> {
    let ids = || (0..ir.defs().len()).filter_map(|id| u32::try_from(id).ok().map(DefId));
    let mut found = HashSet::new();
    let mut users: HashMap<DefId, Vec<DefId>> = HashMap::new();
    let mut changed = Vec::new();
    for id in ids().filter(|&id| ir.def(id).std.is_none()) {
        let mut seen = HashSet::new();
        let mut pending = vec![ir.def(id).body];
        let mut direct = ir.def(id).level >= Level::Action;
        while let Some(expr) = pending.pop() {
            let node = ir.node(expr);
            if matches!(node.expr, Expr::Enabled(_)) || !seen.insert(expr) {
                continue;
            }
            direct |= node.level >= Level::Action;
            if let Expr::Def(def) = &node.expr {
                users.entry(*def).or_default().push(id);
            }
            if let Expr::Let { defs, .. } = &node.expr {
                for def in defs {
                    users.entry(*def).or_default().push(id);
                }
            }
            for op in node.expr.op_refs() {
                if let OpRef::Def(def) = op {
                    users.entry(*def).or_default().push(id);
                }
            }
            node.expr.for_each_child(|child| pending.push(child));
        }
        if direct && found.insert(id) {
            changed.push(id);
        }
    }
    while let Some(id) = changed.pop() {
        for &user in users.get(&id).into_iter().flatten() {
            if found.insert(user) {
                changed.push(user);
            }
        }
    }
    found
}
