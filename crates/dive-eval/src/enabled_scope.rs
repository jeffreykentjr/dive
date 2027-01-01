//! Whose variable a primed name inside `ENABLED` is.
//!
//! `ENABLED A` binds the primed variables of `A`. In a module instantiated
//! with `v <- x`, those are the module's own: the instance's `ENABLED
//! (v' = 0)` asks for a value of `v'`, and the substitution reaches only the
//! unprimed `v`. The same holds for an expression the module passes to an
//! operator of its own that applies `ENABLED` to its parameter.
//!
//! Such an argument is evaluated in the environment it was written in, which
//! was made before the `ENABLED` and still substitutes `x` for `v`. TLC
//! follows it, so there `v'` and the argument's `v'` are two unknowns.
//! `--compat=tlc` does the same. The default profile brings such an
//! environment inside the `ENABLED` first ([`EnabledScope::enter`]), which
//! hides the instance's substitutions from primed names (D-081).
//!
//! An argument written outside the instance is different: its primed
//! variables are not the instance's. With `v <- x`, whether the instance's
//! `v'` and the argument's `x'` are one unknown or two is not settled. The
//! search takes them as two. An `ENABLED` that is false so is false either
//! way. One that is true is true either way if the step found gives them one
//! value, and is refused by name otherwise ([`EnabledScope::settled`]).

use std::borrow::Cow;
use std::sync::{Arc, Mutex, PoisonError};

use dive_ir::{Arg, DeclId, Expr, ExprId, Ir, Level, OpRef};
use dive_value::Value;

use crate::env::{Dyn, Env, SubstLink, Sv, Thunk};

/// One `ENABLED` being decided.
#[derive(Debug)]
pub(crate) struct EnabledScope {
    ir: Arc<Ir>,
    /// The substitutions around it.
    subst: Option<Arc<SubstLink>>,
    primed: Mutex<Primed>,
}

/// The primed variables an `ENABLED` has met.
#[derive(Debug, Default)]
struct Primed {
    names: Vec<Met>,
    /// Whether they are of more than one level.
    mixed: bool,
}

#[derive(Debug)]
struct Met {
    name: String,
    /// The substitutions around it, which tell its module level.
    level: Option<Arc<SubstLink>>,
    /// The variable of the root module that the substitutions make of it, if
    /// they make one.
    root: Option<DeclId>,
}

/// Whether `a` and `b` are the same `ENABLED`, or both none.
pub(crate) fn same(a: Option<&Arc<EnabledScope>>, b: Option<&Arc<EnabledScope>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => Arc::ptr_eq(a, b),
        _ => false,
    }
}

/// Whether substituting `value` for `decl` leaves primed names as they are:
/// `decl` is a constant, or `value` is a variable of the same name.
pub(crate) fn keeps_name(ir: &Ir, decl: DeclId, value: ExprId) -> bool {
    let decl = ir.decl(decl);
    if !decl.variable {
        return true;
    }
    match &ir.node(named(ir, value)).expr {
        Expr::Var { var, primed: false } => ir.decl(ir.vars()[var.index()]).name == decl.name,
        Expr::SubstRef {
            decl: target,
            primed: false,
        } => {
            let target = ir.decl(*target);
            target.variable && target.name == decl.name
        }
        _ => false,
    }
}

/// The expression that `value` stands for in its own module: the body of a
/// definition, whatever its arguments.
fn named(ir: &Ir, mut value: ExprId) -> ExprId {
    for _ in 0..64 {
        value = match &ir.node(value).expr {
            Expr::Def(def)
            | Expr::Apply {
                callee: OpRef::Def(def),
                ..
            } => ir.def(*def).body,
            Expr::Let { body, .. } | Expr::Label { body, .. } | Expr::Selected(body) => *body,
            _ => return value,
        };
    }
    value
}

/// Whether some instance of the specification renames a variable.
pub(crate) fn renames_variables(ir: &Ir) -> bool {
    ir.nodes().iter().any(|node| match &node.expr {
        Expr::Subst { bindings, .. } => bindings.iter().any(|b| match &b.value {
            Arg::Expr { expr, .. } => !keeps_name(ir, b.decl, *expr),
            Arg::Op { .. } => ir.decl(b.decl).variable,
        }),
        _ => false,
    })
}

/// Whether evaluation keeps an instance's own variables apart from what it
/// renames: the default profile, on a specification that renames one.
pub(crate) fn isolates(ir: &Ir, opts: &crate::Options) -> bool {
    opts.free_primes == crate::FreePrimes::Decide && renames_variables(ir)
}

/// Whether a substitution from `link` outwards, up to `end`, renames a
/// variable.
pub(crate) fn renamed_until(
    ir: &Ir,
    mut link: Option<&Arc<SubstLink>>,
    end: Option<&Arc<SubstLink>>,
) -> bool {
    while let Some(l) = link {
        if end.is_some_and(|end| Arc::ptr_eq(l, end)) {
            return false;
        }
        let keeps = match &l.val {
            Sv::Thunk(t) => keeps_captured_name(ir, l.decl, t),
            _ => !ir.decl(l.decl).variable,
        };
        if !keeps {
            return true;
        }
        link = l.next.as_ref();
    }
    false
}

/// [`keeps_name`] for a substitution made during evaluation. In `N(a) ==
/// INSTANCE M WITH v <- a`, the value is a parameter; `N(v)` keeps the name
/// if the argument was written at the level `N` is used in.
fn keeps_captured_name(ir: &Ir, decl: DeclId, value: &Arc<Thunk>) -> bool {
    let mut at = value;
    for _ in 0..64 {
        let Expr::Local(local) = &ir.node(at.expr).expr else {
            return keeps_name(ir, decl, at.expr)
                && !differ(
                    ir,
                    at.env.dynamic.subst.as_ref(),
                    value.env.dynamic.subst.as_ref(),
                );
        };
        let slot = at
            .env
            .frame_up(local.up)
            .and_then(|frame| frame.slots.get(local.slot.index()));
        match slot {
            Some(Sv::Thunk(next)) => at = next,
            // A value read before this query names no variable.
            _ => return !ir.decl(decl).variable,
        }
    }
    false
}

/// Whether contexts with the substitutions `a` and `b` belong to module
/// levels that name their variables differently.
fn differ(ir: &Ir, a: Option<&Arc<SubstLink>>, b: Option<&Arc<SubstLink>>) -> bool {
    let end = shared(a, b);
    renamed_until(ir, a, end) || renamed_until(ir, b, end)
}

/// The innermost link `a` and `b` share.
fn shared<'a>(
    mut a: Option<&'a Arc<SubstLink>>,
    mut b: Option<&'a Arc<SubstLink>>,
) -> Option<&'a Arc<SubstLink>> {
    while let (Some(x), Some(y)) = (a, b) {
        if Arc::ptr_eq(x, y) {
            return Some(x);
        }
        if x.depth >= y.depth {
            a = x.next.as_ref();
        }
        if y.depth >= x.depth {
            b = y.next.as_ref();
        }
    }
    None
}

impl EnabledScope {
    /// Enters an `ENABLED` in `dynamic`, which must be branched already.
    pub(crate) fn open(ir: &Arc<Ir>, dynamic: &mut Dyn) -> Arc<Self> {
        let scope = Arc::new(Self {
            ir: ir.clone(),
            subst: dynamic.subst.clone(),
            primed: Mutex::default(),
        });
        dynamic.enabled = Some(scope.clone());
        dynamic.foreign = false;
        scope
    }

    /// Whether the `ENABLED` is in an instance that renames a variable.
    pub(crate) fn renamed(&self) -> bool {
        renamed_until(&self.ir, self.subst.as_ref(), None)
    }

    /// Meets the primed variable `name` in `dynamic`, a context inside this
    /// `ENABLED`. False if a variable of another module level has that name:
    /// the search knows a primed variable by its name only.
    pub(crate) fn admit(
        &self,
        name: &str,
        dynamic: &Dyn,
        root: impl FnOnce() -> Option<DeclId>,
    ) -> bool {
        let level = if dynamic.foreign {
            &dynamic.subst
        } else {
            &self.subst
        };
        let other = |known: &Met| differ(&self.ir, known.level.as_ref(), level.as_ref());
        let mut primed = self.primed.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(known) = primed.names.iter().find(|known| known.name == name) {
            return !other(known);
        }
        if primed.names.first().is_some_and(other) {
            primed.mixed = true;
        }
        primed.names.push(Met {
            name: name.to_owned(),
            level: level.clone(),
            root: root(),
        });
        true
    }

    /// Whether this `ENABLED` has met primed variables of two module levels.
    pub(crate) fn is_mixed(&self) -> bool {
        let primed = self.primed.lock().unwrap_or_else(PoisonError::into_inner);
        primed.mixed
    }

    /// Whether each primed variable this `ENABLED` has met and `of` selects
    /// stands for a variable of the root module, and no two for the same one.
    /// TLC gives any other the value its instance puts for it.
    pub(crate) fn stands_for_root(&self, of: impl Fn(&str) -> bool) -> bool {
        let primed = self.primed.lock().unwrap_or_else(PoisonError::into_inner);
        let met: Vec<_> = primed.names.iter().filter(|met| of(&met.name)).collect();
        met.iter().enumerate().all(|(at, name)| {
            name.root.is_some() && met[..at].iter().all(|other| other.root != name.root)
        })
    }

    /// Whether a step that gives each primed variable the value `value` has
    /// for it is still one when those that stand for the same root variable
    /// are one. A variable without a value is free in the step, so another
    /// that stands for the same one must be free too, which is not looked
    /// into.
    pub(crate) fn settled<'v>(
        &self,
        value: impl Fn(&str) -> Option<&'v Value>,
        same: impl Fn(&Value, &Value) -> bool,
    ) -> bool {
        let primed = self.primed.lock().unwrap_or_else(PoisonError::into_inner);
        primed.names.iter().enumerate().all(|(at, met)| {
            met.root.is_some()
                && primed.names[..at]
                    .iter()
                    .filter(|other| other.root == met.root)
                    .all(|other| {
                        value(&met.name)
                            .zip(value(&other.name))
                            .is_some_and(|(a, b)| same(a, b))
                    })
        })
    }

    /// Brings a context made before this `ENABLED` inside it. Primed names
    /// then no longer see the substitutions made so far. If the context
    /// belongs to a module level whose variables have other names than the
    /// `ENABLED`'s, it is marked foreign.
    pub(crate) fn enter(self: &Arc<Self>, dynamic: &mut Dyn) {
        if dynamic
            .enabled
            .as_ref()
            .is_some_and(|scope| Arc::ptr_eq(scope, self))
        {
            return;
        }
        dynamic.foreign = differ(&self.ir, dynamic.subst.as_ref(), self.subst.as_ref());
        dynamic.branch();
        dynamic.enabled = Some(self.clone());
    }

    /// `env`, inside the `ENABLED` `scope` if there is one.
    pub(crate) fn inside<'e>(scope: Option<&Arc<Self>>, env: &'e Env) -> Cow<'e, Env> {
        match scope {
            Some(scope) if !same(Some(scope), env.dynamic.enabled.as_ref()) => {
                let mut env = env.clone();
                scope.enter(&mut env.dynamic);
                Cow::Owned(env)
            }
            _ => Cow::Borrowed(env),
        }
    }
}

/// Whether an operator with this level can read a variable, so that the
/// context it was passed in matters inside an `ENABLED`.
pub(crate) fn reads_state(level: Level) -> bool {
    level != Level::Constant
}
