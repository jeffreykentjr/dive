//! The body an action enumerates when it applies a function that another
//! value holds, as in `[a |-> [k \in S |-> A]].a[1]`.
//!
//! TLC keeps such a function unbuilt (`FcnLambdaValue`) and enumerates its
//! body as an action (`Tool.getNextStates` and `Tool.enabled`, `OPCODE_fa`).
//! Here a value holds computed functions only, so the constructor is looked
//! up again by the keys applied to it. This is the validator's own walk; the
//! core engine has another one (`compile_select.rs`).

use std::sync::Arc;

use dive_ir::{Bound, DefId, DefKind, DefScope, Effects, ExceptUpdate, Expr, ExprId, Level, OpRef};
use dive_value::Value;

use crate::Result;
use crate::core::Core;
use crate::env::{Env, Ev, St};
use crate::next::OpTarget;

/// A function's body with its parameters bound.
type Body = (Env, ExprId);

impl Core {
    /// The body to enumerate for the action `fcn[arg]`, where `value` is
    /// what evaluating `fcn` gave. `Err` hands `value` back when the
    /// application is one Boolean.
    pub(crate) fn selected_body(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        fcn: ExprId,
        arg: ExprId,
        value: Result<Ev>,
    ) -> Result<std::result::Result<Body, Ev>> {
        if matches!(value, Ok(Ev::F(_)))
            || self.ir.node(fcn).effects.intersects(Effects::IMPURE)
            || self.ir.node(arg).effects.intersects(Effects::IMPURE)
            || self.impure_redirect()
        {
            return value.map(Err);
        }
        // Only a value that could not hold an unbuilt function is looked
        // through: TLC meets any other error too.
        if let Err(error) = &value
            && !error.is_stored_function()
        {
            return value.map(Err);
        }
        let found = self
            .eval_v(&mut env.clone(), st, arg)
            .and_then(|key| self.unbuilt_body(env, st, fcn, &[key]));
        match (value, found) {
            (_, Ok(Some(body))) => Ok(Ok(body)),
            (Ok(value), _) => Ok(Err(value)),
            // The walk fails as TLC does; the value could not be stored.
            (Err(_), Err(error)) if error.is_eval() => Err(error),
            (Err(error), _) => Err(error),
        }
    }

    /// The body of the constructor that `e` holds under the keys `path`, the
    /// next key to apply last, or `None` when it is a built value.
    fn unbuilt_body(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        e: ExprId,
        path: &[Value],
    ) -> Result<Option<Body>> {
        let _g = self.enter(e)?;
        let Some((key, rest)) = path.split_last() else {
            return Ok(None);
        };
        match self.ir.expr(e) {
            Expr::Label { body, .. } | Expr::Selected(body) => {
                self.unbuilt_body(env, st, *body, path)
            }
            Expr::FcnApply { fcn, arg } => {
                let mut path = path.to_vec();
                path.push(self.eval_v(&mut env.clone(), st, *arg)?);
                self.unbuilt_body(env, st, *fcn, &path)
            }
            Expr::RecordSelect { record, .. } => {
                let mut path = path.to_vec();
                path.push(Value::Str(self.field_atoms(e)?[0].clone()));
                self.unbuilt_body(env, st, *record, &path)
            }
            Expr::FcnCons { bounds, body } => {
                self.applied_constructor(env, st, e, bounds, *body, path)
            }
            Expr::Record(fields) => {
                let Value::Str(name) = key else {
                    return Ok(None);
                };
                let at = self.field_atoms(e)?.iter().position(|atom| atom == name);
                let parts: Vec<ExprId> = fields.iter().map(|f| f.value).collect();
                self.component(env, st, &parts, at, rest)
            }
            Expr::Tuple(items) => {
                let at = match key {
                    Value::Int(i) => usize::try_from(*i).ok().and_then(|i| i.checked_sub(1)),
                    _ => None,
                };
                self.component(env, st, items, at, rest)
            }
            Expr::If { cond, then, other } => {
                let taken = match self.eval_v(&mut env.clone(), st, *cond)? {
                    Value::Bool(true) => *then,
                    Value::Bool(false) => *other,
                    _ => return Ok(None),
                };
                self.unbuilt_body(env, st, taken, path)
            }
            Expr::Case { arms, other } => {
                for arm in arms {
                    match self.eval_v(&mut env.clone(), st, arm.guard)? {
                        Value::Bool(true) => return self.unbuilt_body(env, st, arm.value, path),
                        Value::Bool(false) => {}
                        _ => return Ok(None),
                    }
                }
                other.map_or(Ok(None), |o| self.unbuilt_body(env, st, o, path))
            }
            Expr::Let { defs, body } => {
                self.unbuilt_body(&self.bind_let_uncached(env, defs), st, *body, path)
            }
            Expr::Subst { bindings, body } => {
                let inner = self.bind_subst(env, st, bindings, false)?;
                self.unbuilt_body(&inner, st, *body, path)
            }
            Expr::Except { base, updates } => {
                self.updated_constructor(env, st, *base, updates, path)
            }
            Expr::Def(d)
            | Expr::Apply {
                callee: OpRef::Def(d),
                ..
            } if self.built_definition(*d) => Ok(None),
            Expr::Apply {
                callee: OpRef::Std(_),
                ..
            } => Ok(None),
            Expr::Def(_)
            | Expr::Apply { .. }
            | Expr::Local(_)
            | Expr::Const(_)
            | Expr::SubstRef { primed: false, .. } => match self.op_target(env, st, e)? {
                OpTarget::Body(inner, body) => self.unbuilt_body(&inner, st, body, path),
                OpTarget::Thunk(t) => {
                    self.unbuilt_body(&self.captured(st, &t.env), st, t.expr, path)
                }
                OpTarget::Value(_) => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// Whether a use of `d` reads a built value: a recursive or standard
    /// operator's result, or a constant that TLC computes at start-up.
    fn built_definition(self: &Arc<Self>, d: DefId) -> bool {
        let d = self.redirect(d);
        let def = self.ir.def(d);
        if def.recursive || def.std.is_some() {
            return true;
        }
        if !def.params.is_empty()
            || def.level != Level::Constant
            || def.scope != DefScope::TopLevel
            || !matches!(def.kind, DefKind::Operator | DefKind::Function)
            // Looking it up gives its value.
            || self.cacheable(d)
        {
            return false;
        }
        // A definition that fails at start-up stays an expression.
        let mut env = Env::new(
            d,
            def.depth,
            def.frame.len(),
            None,
            crate::env::Dyn::default(),
        );
        self.eval_v(&mut env, &St::constant(), def.body).is_ok()
    }

    /// `path` applied to a function constructor: its body, or the
    /// constructor that its body holds.
    fn applied_constructor(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        e: ExprId,
        bounds: &[Bound],
        body: ExprId,
        path: &[Value],
    ) -> Result<Option<Body>> {
        let Some((key, rest)) = path.split_last() else {
            return Ok(None);
        };
        if bounds.iter().any(|b| b.domain.is_none()) {
            return Ok(None);
        }
        let Ev::F(function) = self.eval(&mut env.clone(), &st.keep_lazy(), e)? else {
            return Ok(None);
        };
        let inner = self.fcn_context(&function, key, e)?;
        if rest.is_empty() {
            return Ok(Some((inner, body)));
        }
        self.unbuilt_body(&inner, st, body, rest)
    }

    /// `path` applied to component `at` of a tuple or record. The others are
    /// evaluated for their errors.
    fn component(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        parts: &[ExprId],
        at: Option<usize>,
        path: &[Value],
    ) -> Result<Option<Body>> {
        let Some(at) = at.filter(|&at| at < parts.len()) else {
            return Ok(None);
        };
        let found = self.unbuilt_body(env, st, parts[at], path)?;
        if found.is_some() {
            for (i, &part) in parts.iter().enumerate() {
                if i != at {
                    self.construct_uncomputed(env, &st.keep_lazy(), part)?;
                }
            }
        }
        Ok(found)
    }

    /// `path` applied to `[base EXCEPT updates]`. The last update of the
    /// selected entry counts; an update of the applied entry itself is a
    /// Boolean (D-080).
    fn updated_constructor(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        base: ExprId,
        updates: &[ExceptUpdate],
        path: &[Value],
    ) -> Result<Option<Body>> {
        let mut taken = (base, path);
        for u in updates {
            if u.path.len() > path.len() {
                return Ok(None);
            }
            let mut hit = true;
            for (&key, applied) in u.path.iter().zip(path.iter().rev()) {
                hit &= self.eval_v(&mut env.clone(), st, key)? == *applied;
            }
            if hit {
                let rest = &path[..path.len() - u.path.len()];
                if rest.is_empty() || u.at_slot.is_some() {
                    return Ok(None);
                }
                taken = (u.value, rest);
            }
        }
        let found = self.unbuilt_body(env, st, taken.0, taken.1)?;
        if found.is_some() {
            // The parts that the new value does not keep fail as they would
            // in TLC. An update that reads `@` was evaluated with the value.
            if taken.0 != base {
                self.construct_uncomputed(env, &st.keep_lazy(), base)?;
            }
            for u in updates {
                if u.value != taken.0 && u.at_slot.is_none() {
                    self.construct_uncomputed(env, &st.keep_lazy(), u.value)?;
                }
            }
        }
        Ok(found)
    }
}
