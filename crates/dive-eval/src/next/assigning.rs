//! Whether a test in an action can assign through a name it reads.
use std::collections::HashSet;
use std::sync::Arc;

use dive_ir::{Arg, DefId, DefScope, Expr, ExprId, Level, OpRef};

use crate::core::Core;
use crate::env::{Dyn, Env, Frame, OpVal, Sv};

/// An expression to visit, in the context it is evaluated in.
#[derive(Clone)]
struct Item {
    expr: ExprId,
    /// The frame depth of the definition `expr` belongs to. It exceeds the
    /// depth of `frame` in a `LET` operator that `frame` has not entered.
    depth: u32,
    frame: Option<Arc<Frame>>,
    dynamic: Dyn,
}

struct Walk<'a> {
    core: &'a Core,
    level: Level,
    todo: Vec<Item>,
    /// Expressions met, by owner depth, frame and substitutions. The walked
    /// environment keeps every frame and link alive.
    seen: HashSet<(ExprId, u32, usize, usize)>,
}

impl Core {
    /// Whether `e`, evaluated in `env`, reads a parameter, `LET` value or
    /// instance substitution bound to an expression above `level`: in the
    /// body of `Is(p) == p = 1`, `p = 1` has constant level, and it assigns
    /// where `p` is bound to an unassigned variable.
    pub(super) fn reads_above(&self, e: ExprId, env: &Env, level: Level) -> bool {
        let mut walk = Walk {
            core: self,
            level,
            todo: Vec::new(),
            seen: HashSet::new(),
        };
        walk.push(Item {
            expr: e,
            depth: env.frame.depth,
            frame: Some(env.frame.clone()),
            dynamic: env.dynamic.clone(),
        });
        while let Some(item) = walk.todo.pop() {
            if walk.visit(&item) {
                return true;
            }
        }
        false
    }
}

impl Walk<'_> {
    fn push(&mut self, item: Item) {
        let frame = item.frame.as_ref().map_or(0, |f| Arc::as_ptr(f) as usize);
        let subst = item
            .dynamic
            .subst
            .as_ref()
            .map_or(0, |link| Arc::as_ptr(link) as usize);
        if self.seen.insert((item.expr, item.depth, frame, subst)) {
            self.todo.push(item);
        }
    }

    fn visit(&mut self, item: &Item) -> bool {
        let ir = &self.core.ir;
        let expr = &ir.node(item.expr).expr;
        let above = match expr {
            Expr::Local(local) => self.slot(item, local.up, local.slot.index()),
            Expr::SubstRef { decl, .. } => {
                let bound = item.dynamic.lookup(*decl).cloned();
                bound.is_some_and(|bound| self.bound(&bound))
            }
            Expr::Def(def) => self.definition(item, *def),
            Expr::Apply { callee, args } => {
                self.operator(item, callee)
                    || args.iter().any(|arg| match arg {
                        Arg::Op { op, .. } => self.operator(item, op),
                        Arg::Expr { .. } => false,
                    })
            }
            Expr::Let { defs, .. } => defs.iter().any(|&def| self.definition(item, def)),
            _ => false,
        };
        expr.for_each_child(|child| {
            self.push(Item {
                expr: child,
                ..item.clone()
            });
        });
        above
    }

    fn operator(&mut self, item: &Item, op: &OpRef) -> bool {
        match op {
            OpRef::Def(def) => self.definition(item, *def),
            OpRef::Param(local) => self.slot(item, local.up, local.slot.index()),
            OpRef::Subst(decl) => {
                let bound = item.dynamic.lookup(*decl).cloned();
                bound.is_some_and(|bound| self.bound(&bound))
            }
            _ => false,
        }
    }

    /// A slot of a frame around `item`; one of a frame that `item` itself
    /// creates is bound to expressions the walk visits anyway.
    fn slot(&mut self, item: &Item, up: u32, slot: usize) -> bool {
        let Some(depth) = item.depth.checked_sub(up) else {
            return false;
        };
        let mut frame = item.frame.as_ref();
        while let Some(f) = frame
            && f.depth > depth
        {
            frame = f.parent.as_ref();
        }
        let bound = frame
            .filter(|f| f.depth == depth)
            .and_then(|f| f.slots.get(slot))
            .cloned();
        bound.is_some_and(|bound| self.bound(&bound))
    }

    /// A definition nested in the walked expression reads the names around
    /// it; one at top level reads only its arguments.
    fn definition(&mut self, item: &Item, def: DefId) -> bool {
        let def = self.core.redirect(def);
        let info = self.core.ir.def(def);
        if info.std.is_some() {
            return false;
        }
        if info.level > self.level {
            return true;
        }
        if info.scope != DefScope::TopLevel {
            self.push(Item {
                expr: info.body,
                depth: info.depth,
                ..item.clone()
            });
        }
        false
    }

    fn bound(&mut self, bound: &Sv) -> bool {
        match bound {
            Sv::Thunk(thunk) => {
                if self.core.ir.node(thunk.expr).level > self.level {
                    return true;
                }
                self.push(Item {
                    expr: thunk.expr,
                    depth: thunk.env.frame.depth,
                    frame: Some(thunk.env.frame.clone()),
                    dynamic: thunk.env.dynamic.clone(),
                });
                false
            }
            Sv::Op(op) => match &**op {
                OpVal::Def {
                    def,
                    parent,
                    dynamic,
                } => {
                    let info = self.core.ir.def(*def);
                    if info.std.is_some() {
                        return false;
                    }
                    if info.level > self.level {
                        return true;
                    }
                    self.push(Item {
                        expr: info.body,
                        depth: info.depth,
                        frame: parent.clone(),
                        dynamic: dynamic.clone().unwrap_or_default(),
                    });
                    false
                }
                _ => false,
            },
            _ => false,
        }
    }
}
