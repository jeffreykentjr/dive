//! The check of a filter's condition on the elements that its lazy domain may
//! hold, with a cost in proportion to those elements.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use dive_ir::{Arg, Bound, BuiltinOp, DefId, Effects, Expr, ExprId, OpRef, StdOp, StdSupport};
use dive_value::{DeferredKind, IntMode, Set, SetKind, Value};

use crate::ConstBinding;
use crate::core::{Core, Lit, is_reducible};
use crate::env::{Env, OpVal, St, StateRef, Sv, control};
use crate::error::{EvalError, Result};
use crate::lazy::{Filter, set_op};

/// The kind of a value whose evaluation cannot fail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sure {
    Bool,
    Int,
    /// A Boolean, an integer or a string.
    Scalar,
}

impl Sure {
    fn of(v: &Value) -> Option<Self> {
        match v {
            Value::Bool(_) => Some(Self::Bool),
            Value::Int(_) | Value::BigInt(_) => Some(Self::Int),
            Value::Str(_) => Some(Self::Scalar),
            _ => None,
        }
    }

    fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Scalar }
    }
}

/// A filter's parts, with the evaluated domain.
pub(crate) struct Checked<'a> {
    pub(crate) bound: &'a Bound,
    pub(crate) set: &'a Value,
    pub(crate) pred: ExprId,
    /// The filter itself, for error locations.
    pub(crate) node: ExprId,
}

fn filter(s: &Set) -> Option<&Filter> {
    s.as_deferred()?.as_any()?.downcast_ref()
}

/// Whether TLC lists `set` when it filters it: a set enumeration, an interval,
/// or an operation on them. `known` holds the answers for the parts, which may
/// stand in the set more than once.
fn listed(set: &Value, known: &mut HashMap<usize, bool>) -> bool {
    let Value::Set(s) = set else {
        return false;
    };
    if let Some(&held) = known.get(&s.addr()) {
        return held;
    }
    let held = if crate::tla_cmp::is_unbuilt(set) || is_reducible(set) {
        true
    } else if let Some(filter) = filter(s) {
        listed(&filter.in_val, known)
    } else {
        match set_op(s) {
            Some((DeferredKind::Cup, a, b)) => listed(a, known) && listed(b, known),
            Some((DeferredKind::Cap, a, b)) => listed(a, known) || listed(b, known),
            Some((DeferredKind::Diff, a, _)) => listed(a, known),
            _ => false,
        }
    };
    known.insert(s.addr(), held);
    held
}

/// Whether TLC lists `set` when it filters it.
pub(crate) fn is_listed(set: &Value) -> bool {
    listed(set, &mut HashMap::new())
}

/// The sets that hold the elements of a [`listed`] set. An intersection, a
/// difference or a filter may drop some of them.
fn lists<'a>(set: &'a Value, known: &mut HashMap<usize, bool>) -> Vec<&'a Value> {
    let (mut lists, mut open, mut seen) = (Vec::new(), vec![set], HashSet::new());
    while let Some(set) = open.pop() {
        let Value::Set(s) = set else { continue };
        if !seen.insert(s.addr()) {
            continue;
        }
        if let Some(filter) = filter(s) {
            open.push(&filter.in_val);
            continue;
        }
        match set_op(s) {
            Some((DeferredKind::Cup, a, b)) => open.extend([b, a]),
            Some((DeferredKind::Cap, a, b)) => open.push(if listed(a, known) { a } else { b }),
            Some((DeferredKind::Diff, a, _)) => open.push(a),
            _ => lists.push(set),
        }
    }
    lists
}

impl Core {
    /// Whether calling `operator` may have one of the effects `forbidden`.
    /// What it captures is not looked at. `effects` are the effects of each
    /// expression, where they are not those of the IR.
    pub(crate) fn callable_has_effects(
        &self,
        operator: &OpVal,
        forbidden: Effects,
        effects: Option<&[Effects]>,
    ) -> bool {
        let native = |op: StdOp| {
            op.impure()
                || (op == StdOp::TlcExtTLCGetOrDefault && forbidden.contains(Effects::READS_LEVEL))
                || matches!(op.support(), StdSupport::Io | StdSupport::Introspection)
        };
        let definition = |id: DefId| {
            let Some(def) = self.ir.defs().get(self.redirect(id).index()) else {
                return true;
            };
            def.std.map_or_else(
                || {
                    self.ir.nodes().get(def.body.index()).is_none_or(|node| {
                        effects
                            .and_then(|es| es.get(def.body.index()).copied())
                            .unwrap_or(node.effects)
                            .intersects(forbidden)
                    })
                },
                native,
            )
        };
        match operator {
            OpVal::Std(op) => native(*op),
            OpVal::Def { def, .. } => definition(*def),
            OpVal::Const(id) => match self.consts.get(id.index()).and_then(Option::as_ref) {
                Some(ConstBinding::Def(def)) => definition(*def),
                Some(ConstBinding::Value(_)) | None => true,
            },
            OpVal::Builtin(_) => false,
            OpVal::Unbound(_) => true,
        }
    }

    /// Evaluates the condition of a filter on every element that its lazy
    /// domain may hold, where TLC lists that domain, so that a condition
    /// without a value stops the run although the element asked about decides.
    /// Core's `check_filter` does the same, and also passes over a condition
    /// that cannot fail.
    pub(crate) fn check_filter(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        checked: &Checked<'_>,
    ) -> Result<()> {
        let &Checked {
            bound,
            set,
            pred,
            node,
        } = checked;
        let mut known = HashMap::new();
        if !listed(set, &mut known) {
            return Ok(());
        }
        // This pass can visit a possible element that a later membership
        // test never asks for. Do not run effects on its behalf.
        let effects = Effects::IMPURE | Effects::LIVE_TLCGET;
        if self.ir.node(node).effects.intersects(effects)
            || self.impure_redirect()
            || crate::env::scope_has_effects(&self.ir, env, effects, &|op| {
                self.callable_has_effects(op, effects, None)
            })
        {
            return Err(EvalError::unsupported(
                "a filter with possible effects over a domain with unspecified membership",
            ));
        }
        let lists = lists(set, &mut known);
        if self.cannot_fail(env, st, checked, &lists, &mut known)? {
            return Ok(());
        }
        let slots: Vec<usize> = bound.vars.iter().map(|s| s.index()).collect();
        // Whether the element tested last may be missing from the domain.
        let mut open = false;
        let mut test = |x: Value| -> Result<()> {
            self.loop_work()?;
            // A set operation in the domain may drop the element.
            open = match self.member(&x, set) {
                Ok(false) => return Ok(()),
                Ok(true) => false,
                Err(error) if crate::eq3::is_open(&error) || crate::eq3::is_typed(&error) => true,
                Err(error) => return Err(error),
            };
            #[cfg(test)]
            tests::TESTED.with(|count| count.set(count.get() + 1));
            self.bind_one(env, &slots, bound.tuple, &x, node)?;
            match self.eval_bool(env, st, pred, |c, v| {
                EvalError::general(format!(
                    "Attempted to evaluate an expression of form {{x \\in S : P(x)}} when P was {}.\n{}",
                    v,
                    c.loc(pred)
                ))
            }) {
                Err(error) if !crate::eq3::is_open(&error) => Err(error),
                _ => Ok(()),
            }
        };
        let mut check = |list: &Value| -> Result<()> {
            if let Some(elements) = crate::tla_cmp::written_elements(list) {
                return elements.into_iter().try_for_each(&mut test);
            }
            let Value::Set(s) = list else { return Ok(()) };
            // An interval may be large and its first element may fail.
            if let Some(elements) = s.concrete_element_stream(self.ctx)? {
                return elements.into_iter().try_for_each(&mut test);
            }
            self.explore(s)?.iter().cloned().try_for_each(&mut test)
        };
        let checked = lists.into_iter().try_for_each(&mut check);
        match checked {
            Err(error)
                if open && error.interruption().is_none() && !crate::eq3::reading_active() =>
            {
                self.fails_as_element(env, st, node, error)
            }
            checked => checked,
        }
    }

    /// Whether neither the condition nor the domain of a filter can fail on an
    /// element of `lists`: each comparison in them has an answer or is open.
    /// What is not known to be so is evaluated. Not under an assumed reading,
    /// where the comparisons met decide which readings are left to run.
    fn cannot_fail(
        &self,
        env: &Env,
        st: &St,
        checked: &Checked<'_>,
        lists: &[&Value],
        known: &mut HashMap<usize, bool>,
    ) -> Result<bool> {
        let [var] = &checked.bound.vars[..] else {
            return Ok(false);
        };
        if checked.bound.tuple || crate::eq3::reading_active() {
            return Ok(false);
        }
        // The condition first: reading it is short.
        let sure = |kind| self.sure(env, st, checked.pred, var.index(), kind) == Some(Sure::Bool);
        if !sure(Sure::Int) && !sure(Sure::Bool) && !sure(Sure::Scalar) {
            return Ok(false);
        }
        let mut kinds = HashMap::new();
        if !self.plain(checked.set, known, &mut kinds)? {
            return Ok(false);
        }
        let mut kind = None;
        for list in lists {
            let Value::Set(s) = list else {
                return Ok(false);
            };
            let Some(&of) = kinds.get(&s.addr()) else {
                return Ok(false);
            };
            kind = match (kind, of) {
                (Some(a), Some(b)) => Some(Sure::join(a, b)),
                (a, b) => a.or(b),
            };
        }
        // Without an element there is nothing to evaluate.
        Ok(kind.is_none_or(sure))
    }

    /// Whether asking `set` for a Boolean, an integer or a string cannot fail:
    /// it holds only such values, and each filter in it has been checked on
    /// every element. `kinds` receives the kind of the elements of each part
    /// that is no set operation or filter, `None` for an empty one.
    fn plain(
        &self,
        set: &Value,
        known: &mut HashMap<usize, bool>,
        kinds: &mut HashMap<usize, Option<Sure>>,
    ) -> Result<bool> {
        let mut seen = HashSet::new();
        let mut open = vec![set];
        while let Some(set) = open.pop() {
            let Value::Set(s) = set else {
                return Ok(false);
            };
            if !seen.insert(s.addr()) {
                continue;
            }
            if let Some(filter) = filter(s) {
                if !listed(&filter.in_val, known) {
                    return Ok(false);
                }
                open.push(&filter.in_val);
            } else if let Some((kind, a, b)) = set_op(s) {
                if !matches!(
                    kind,
                    DeferredKind::Cup | DeferredKind::Cap | DeferredKind::Diff
                ) {
                    return Ok(false);
                }
                open.extend([a, b]);
            } else if matches!(s.kind(), SetKind::Interval | SetKind::Nat | SetKind::Int) {
                kinds.insert(s.addr(), Some(Sure::Int));
            } else {
                let elements = crate::tla_cmp::unbuilt_elements(s).or_else(|| s.stored_elements());
                let Some(elements) = elements else {
                    return Ok(false);
                };
                let mut kind = None;
                for x in elements {
                    self.loop_work()?;
                    let Some(of) = Sure::of(x) else {
                        return Ok(false);
                    };
                    kind = Some(kind.map_or(of, |kind| Sure::join(kind, of)));
                }
                kinds.insert(s.addr(), kind);
            }
        }
        Ok(true)
    }

    /// The kind of the value of `e` when its evaluation cannot fail, except
    /// for a comparison that TLA+ leaves open. `slot` holds an element of kind
    /// `element`. `None` for every form that is not listed here.
    fn sure(&self, env: &Env, st: &St, e: ExprId, slot: usize, element: Sure) -> Option<Sure> {
        let sure = |e: ExprId| self.sure(env, st, e, slot, element);
        let bools = |parts: &[ExprId]| {
            parts
                .iter()
                .all(|&part| sure(part) == Some(Sure::Bool))
                .then_some(Sure::Bool)
        };
        match self.ir.expr(e) {
            Expr::Bool(_) | Expr::Num(_) | Expr::Str(_) => match self.lits.get(e.index())? {
                Lit::Val(v) => Sure::of(v),
                _ => None,
            },
            Expr::Local(local) if local.up == 0 && local.slot.index() == slot => Some(element),
            Expr::Local(local) => {
                let frame = env.frame_up(local.up)?;
                match frame.slots.get(local.slot.index())? {
                    Sv::Val(v) => Sure::of(v),
                    _ => None,
                }
            }
            Expr::Var { var, primed: false } if !st.is(control::PRIMED) => match &st.s0 {
                StateRef::Vals(values) => Sure::of(values.get(var.index())?.as_ref()?),
                _ => None,
            },
            Expr::Const(c) => match self.consts.get(c.index())?.as_ref()? {
                ConstBinding::Value(v) => Sure::of(v),
                ConstBinding::Def(_) => None,
            },
            Expr::Def(d) if self.redirect(*d) == *d => {
                let value = self.startup.get(d.index()).and_then(|v| v.get());
                let value = value.or_else(|| self.def_values.get(d));
                Sure::of(value.or_else(|| self.def_cache.get(d.index())?.get())?)
            }
            Expr::Not(a) => bools(&[*a]),
            Expr::Implies(a, b) | Expr::Equiv(a, b) => bools(&[*a, *b]),
            Expr::Junction { items, .. } => bools(items),
            Expr::Builtin {
                op: BuiltinOp::Eq | BuiltinOp::Neq,
                args,
            } => match &args[..] {
                [a, b] => sure(*a).and(sure(*b)).and(Some(Sure::Bool)),
                _ => None,
            },
            Expr::Apply { callee, args } => {
                let op = match callee {
                    OpRef::Std(op) => *op,
                    OpRef::Def(d) => self.ir.def(self.redirect(*d)).std?,
                    _ => return None,
                };
                let redirected = self.std_redirect_table.get(op as usize)?.is_some();
                let [Arg::Expr { expr: a, .. }, Arg::Expr { expr: b, .. }] = &args[..] else {
                    return None;
                };
                if redirected || sure(*a) != Some(Sure::Int) || sure(*b) != Some(Sure::Int) {
                    return None;
                }
                self.sure_integers(op, *b)
            }
            _ => None,
        }
    }

    /// The kind of `a op b` for integers `a` and `b`, as [`Self::sure`] gives it.
    fn sure_integers(&self, op: StdOp, b: ExprId) -> Option<Sure> {
        use StdOp as S;
        match op {
            S::IntegersLt
            | S::IntegersLeq
            | S::IntegersGt
            | S::IntegersGeq
            | S::NaturalsLt
            | S::NaturalsLeq
            | S::NaturalsGt
            | S::NaturalsGeq => Some(Sure::Bool),
            _ if self.ctx.int_mode != IntMode::Big => None,
            S::IntegersPlus | S::IntegersMinus | S::NaturalsPlus | S::NaturalsMinus => {
                Some(Sure::Int)
            }
            S::IntegersDiv | S::IntegersMod | S::NaturalsDiv | S::NaturalsMod => {
                let positive =
                    matches!(self.lits.get(b.index()), Some(Lit::Val(Value::Int(d))) if *d > 0);
                positive.then_some(Sure::Int)
            }
            _ => None,
        }
    }
}

#[cfg(test)]
#[path = "filter_check_tests.rs"]
mod tests;
