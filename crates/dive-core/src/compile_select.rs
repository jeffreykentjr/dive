//! A function selected from another value and applied as an action (#2505).
//!
//! TLC evaluates the applied function lazily, so a constructor that comes out
//! of a record, tuple, function, `IF`, `CASE`, `LET`, `EXCEPT`, argument or
//! operator is still unbuilt, and its body is enumerated
//! (`Tool.getNextStates`, `OPCODE_fa`). Here the selection is carried down
//! to the constructor when the plan is compiled. Where that is not possible
//! the application stays one Boolean guard.
//!
//! Under `ENABLED` the default profile also finds an action that a record,
//! tuple or function holds, as in `ENABLED ([a |-> A].a)` (D-088).

use dive_ir::{Arg, DefId, DefScope, Effects, ExceptUpdate, Expr, ExprId, LocalRef, OpRef};

use super::{Compiler, ConstBinding, Mode, Sb};
use crate::Error;
use crate::handle::Handle;
use crate::plan::{G, GNode, Node, P};

/// The deepest chain of definitions and selections followed.
const MAX_SELECT_DEPTH: u32 = 64;

/// The selections still to make, innermost first: the compiled arguments. A
/// field is its string.
type Path<'a> = &'a [P];

impl Compiler<'_> {
    /// `e`, a function application, as an action whose function's body is
    /// enumerated, or `None` when its constructor is not found.
    pub(super) fn selected_action(&mut self, e: ExprId, env: usize) -> Result<Option<G>, Error> {
        self.select(e, env, &[], 0)
    }

    /// `e`, a selection under `ENABLED`, as the action that its record, tuple
    /// or function holds (D-088), or `None` when it is one Boolean: when it
    /// reads no primed variable, or its constructor is not found.
    pub(super) fn held_action(&mut self, e: ExprId, env: usize) -> Result<Option<G>, Error> {
        if !self.held || self.ir.node(e).effects.intersects(Effects::IMPURE) {
            return Ok(None);
        }
        let value = self.p(e, env, Mode::Plain)?;
        if self.info[value as usize].primed == 0 {
            return Ok(None);
        }
        self.selected_action(e, env)
    }

    /// `e` with `path` applied to it.
    #[allow(clippy::too_many_lines, reason = "one arm per form")]
    fn select(
        &mut self,
        e: ExprId,
        env: usize,
        path: Path<'_>,
        depth: u32,
    ) -> Result<Option<G>, Error> {
        if depth > MAX_SELECT_DEPTH {
            return Ok(None);
        }
        if self.held && path.is_empty() && depth > 0 {
            return self.g(e, env).map(Some);
        }
        let depth = depth + 1;
        if let Some(d) = self.replacement(e) {
            let body = self.ir.def(d).body;
            let inner = self.new_env(d, None);
            return self.select(body, inner, path, depth);
        }
        if self.keeps_draw(e, env)? {
            return Ok(None);
        }
        match self.ir.node(e).expr.clone() {
            Expr::Label { body, .. } | Expr::Selected(body) => self.select(body, env, path, depth),
            Expr::FcnApply { fcn, arg } => {
                if self.rec_target(fcn, env, Mode::Plain)?.is_some() {
                    return Ok(None);
                }
                let key = self.p(arg, env, Mode::Plain)?;
                self.select(fcn, env, &prepend(key, path), depth)
            }
            Expr::RecordSelect { record, field } => {
                let name = self.string(&field)?;
                let key = self.konst(name)?;
                self.select(record, env, &prepend(key, path), depth)
            }
            Expr::FcnCons { bounds, body } => {
                let Some((&arg, rest)) = path.split_first() else {
                    return Ok(None);
                };
                if bounds.iter().any(|b| b.domain.is_none()) {
                    return Ok(None);
                }
                let (binds, saved) = self.binds(&bounds, env, Mode::Plain)?;
                let walked = if rest.is_empty() {
                    self.g(body, env).map(Some)
                } else {
                    self.select(body, env, rest, depth)
                };
                self.unbind_bounds(saved);
                let Some(body) = walked? else {
                    return Ok(None);
                };
                Ok(Some(self.gpush(GNode::FcnAction {
                    binds: binds.into(),
                    arg,
                    body,
                })?))
            }
            Expr::Record(fields) => {
                let mut entries = Vec::with_capacity(fields.len());
                for f in &fields {
                    entries.push((self.string(&f.name)?, f.value));
                }
                self.select_entry(&entries, env, path, depth)
            }
            Expr::Tuple(items) => {
                let mut entries = Vec::with_capacity(items.len());
                for (i, &item) in items.iter().enumerate() {
                    let index = i64::try_from(i + 1)
                        .map_err(|_| Error::internal("a tuple literal too long to index"))?;
                    entries.push((self.m.heap.int_from_i64(index), item));
                }
                self.select_entry(&entries, env, path, depth)
            }
            Expr::If { cond, then, other } => {
                let taken = self.select(then, env, path, depth)?;
                let not = self.select(other, env, path, depth)?;
                if taken.is_none() && not.is_none() {
                    return Ok(None);
                }
                let cond = self.p(cond, env, Mode::Plain)?;
                let then = self.or_guard(taken, then, env, path)?;
                let other = self.or_guard(not, other, env, path)?;
                Ok(Some(self.gpush(GNode::If { cond, then, other })?))
            }
            Expr::Case { arms, other } => {
                let mut found = false;
                let mut walks = Vec::with_capacity(arms.len());
                for arm in &arms {
                    let walk = self.select(arm.value, env, path, depth)?;
                    found |= walk.is_some();
                    walks.push(walk);
                }
                let last = match other {
                    Some(o) => self.select(o, env, path, depth)?,
                    None => None,
                };
                if !found && last.is_none() {
                    return Ok(None);
                }
                let mut out = Vec::with_capacity(arms.len());
                for (arm, walk) in arms.iter().zip(walks) {
                    let guard = self.p(arm.guard, env, Mode::Plain)?;
                    out.push((guard, self.or_guard(walk, arm.value, env, path)?));
                }
                let other = match other {
                    Some(o) => Some(self.or_guard(last, o, env, path)?),
                    None => None,
                };
                Ok(Some(self.gpush(GNode::Case {
                    arms: out.into(),
                    other,
                })?))
            }
            Expr::Let { defs, body } => {
                let (g, reset) =
                    self.let_scope(&defs, env, |c| c.select(body, env, path, depth))?;
                self.scoped(g, reset)
            }
            Expr::Subst { bindings, body } => {
                let (g, reset) = self.subst_scope(&bindings, env, Mode::Plain, |c| {
                    c.select(body, env, path, depth)
                })?;
                self.scoped(g, reset)
            }
            Expr::SubstRef {
                decl,
                primed: false,
            } if !self.subst_is_value(decl) => match self.subst_expr(decl) {
                Some(found) => {
                    let (expr, aenv, levels) = found?;
                    self.outside(levels, |c| c.select(expr, aenv, path, depth))
                }
                None => Ok(None),
            },
            Expr::Local(r) => match self.local_expr(r, env)? {
                Some((expr, aenv)) => {
                    self.stats.by_name += 1;
                    self.select(expr, aenv, path, depth)
                }
                None => Ok(None),
            },
            Expr::Def(d) => self.select_def(d, env, path, depth),
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } if args.is_empty() => self.select_def(d, env, path, depth),
            Expr::Apply { callee, args } => {
                let (op, aenv) = match callee {
                    OpRef::Param(r) => match self.resolve_param(r, env)? {
                        (op, aenv, false) => (op, aenv),
                        _ => return Ok(None),
                    },
                    OpRef::Subst(decl) => self.subst_op(decl, env)?,
                    op => (op, env),
                };
                self.select_call(&op, &args, env, aenv, path, depth)
            }
            Expr::Except { base, updates } => {
                self.select_except(e, base, &updates, env, path, depth)
            }
            _ => Ok(None),
        }
    }

    /// `walk`, or the application of `path` to `e` as a Boolean guard.
    fn or_guard(
        &mut self,
        walk: Option<G>,
        e: ExprId,
        env: usize,
        path: Path<'_>,
    ) -> Result<G, Error> {
        if let Some(g) = walk {
            return Ok(g);
        }
        let value = self.applied(e, env, path)?;
        self.guard(value)
    }

    /// The value of `e` with `path` applied to it.
    fn applied(&mut self, e: ExprId, env: usize, path: Path<'_>) -> Result<P, Error> {
        let mut value = self.p(e, env, Mode::Plain)?;
        for &key in path {
            value = self.apply_value(value, key)?;
        }
        Ok(value)
    }

    fn scoped(&mut self, g: Option<G>, reset: Vec<u32>) -> Result<Option<G>, Error> {
        match g {
            Some(body) if !reset.is_empty() => Ok(Some(self.gpush(GNode::Scope {
                reset: reset.into(),
                body,
            })?)),
            g => Ok(g),
        }
    }

    /// The expression a local stands for, with its environment.
    fn local_expr(&self, r: LocalRef, env: usize) -> Result<Option<(ExprId, usize)>, Error> {
        let fe = self.frame_env(env, r.up)?;
        let slot = r.slot.index();
        let (expr, at) = match self.envs[fe].slots.get(slot) {
            Some(Sb::Arg { expr, env, .. }) => (*expr, *env),
            Some(Sb::LetVal { def, env, .. }) => (self.ir.def(*def).body, *env),
            _ => return Ok(None),
        };
        // An expression of the caller of a lifted function has no meaning
        // here: only its captured value has.
        Ok((!self.outside_lift(fe, slot) || self.encloses(at)).then_some((expr, at)))
    }

    /// A definition without parameters. One with a start-up value is built.
    fn select_def(
        &mut self,
        d: DefId,
        env: usize,
        path: Path<'_>,
        depth: u32,
    ) -> Result<Option<G>, Error> {
        let d = self.redirect(d);
        let def = self.ir.def(d);
        if self.has_startup_value(d)
            || self.h.unevaluated.contains(&d)
            || def.std.is_some()
            || def.recursive
            || !def.params.is_empty()
            || matches!(def.scope, DefScope::LetValue { .. })
        {
            return Ok(None);
        }
        let parent = self.lexical_parent(d, env)?;
        let inner = self.new_env(d, parent);
        self.select(def.body, inner, path, depth)
    }

    /// An operator applied to `args`; `aenv` is where it was resolved.
    fn select_call(
        &mut self,
        op: &OpRef,
        args: &[Arg],
        env: usize,
        aenv: usize,
        path: Path<'_>,
        depth: u32,
    ) -> Result<Option<G>, Error> {
        let d = match *op {
            OpRef::Def(d) => d,
            OpRef::Const(c) => match self.h.constants.get(c.index()).cloned().flatten() {
                Some(ConstBinding::Def(d)) => d,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let d = self.redirect(d);
        let def = self.ir.def(d);
        if self.h.overrides.contains(&d) || def.std.is_some() || def.recursive || args.is_empty() {
            return Ok(None);
        }
        let body = def.body;
        let def_env = if def.scope == DefScope::TopLevel {
            env
        } else {
            aenv
        };
        let (inner, reset) = self.inline(d, args, env, def_env, Mode::Plain)?;
        let g = self.select(body, inner, path, depth)?;
        self.scoped(g, reset)
    }

    /// The entry of a record or tuple literal that `path` selects. TLC
    /// evaluates the other entries too, except for unbuilt functions.
    fn select_entry(
        &mut self,
        entries: &[(Handle, ExprId)],
        env: usize,
        path: Path<'_>,
        depth: u32,
    ) -> Result<Option<G>, Error> {
        let Some((&key, rest)) = path.split_first() else {
            return Ok(None);
        };
        // The entry itself is a Boolean: one value.
        if rest.is_empty() && !self.held {
            return Ok(None);
        }
        let mut arms = Vec::new();
        for (i, &(name, value)) in entries.iter().enumerate() {
            let name = self.konst(name)?;
            let hit = self.same_key(key, name)?;
            if matches!(hit, Hit::Never) {
                continue;
            }
            let Some(walk) = self.select(value, env, rest, depth)? else {
                return Ok(None);
            };
            let others = entries
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, (_, e))| *e);
            let walk = self.demanding(others, env, walk)?;
            match hit {
                Hit::Always => return Ok(Some(walk)),
                Hit::When(p) => arms.push((p, walk)),
                Hit::Never => {}
            }
        }
        // No entry: the evaluation error of the application.
        if arms.is_empty() {
            return Ok(None);
        }
        Ok(Some(self.gpush(GNode::Case {
            arms: arms.into(),
            other: None,
        })?))
    }

    /// `walk` after evaluating `parts` as TLC does with the parts of a value
    /// it builds, for their errors.
    fn demanding(
        &mut self,
        parts: impl Iterator<Item = ExprId>,
        env: usize,
        walk: G,
    ) -> Result<G, Error> {
        let mut values = Vec::new();
        let mut parts: Vec<ExprId> = parts.collect();
        parts.reverse();
        while let Some(part) = parts.pop() {
            if self.held {
                match &self.ir.node(part).expr {
                    Expr::Record(fields) => {
                        parts.extend(fields.iter().rev().map(|field| field.value));
                        continue;
                    }
                    Expr::Tuple(items) => {
                        parts.extend(items.iter().rev());
                        continue;
                    }
                    _ => {}
                }
            }
            let p = self.p(part, env, Mode::Plain)?;
            // Nothing asks for another action that the value holds.
            if self.held && self.info[p as usize].primed != 0 {
                continue;
            }
            if !self.is_trivial(p) && self.lambda(p).is_none() {
                values.push(p);
            }
        }
        self.after_parts(values, walk)
    }

    /// `walk` after the evaluation of `values`.
    fn after_parts(&mut self, values: Vec<P>, walk: G) -> Result<G, Error> {
        if values.is_empty() {
            return Ok(walk);
        }
        // A tuple with components differs from the empty one, whatever they
        // are.
        let built = self.push(Node::Tuple(values.into()))?;
        let empty = self.push(Node::Tuple(Box::default()))?;
        let test = self.push(Node::Neq(built, empty))?;
        let none = self.konst(Handle::bool(false))?;
        let other = self.gpush(GNode::Guard(none))?;
        self.gpush(GNode::If {
            cond: test,
            then: walk,
            other,
        })
    }

    /// Whether the keys `a` and `b` are equal.
    fn same_key(&mut self, a: P, b: P) -> Result<Hit, Error> {
        if let (Some(&Node::Const(x)), Some(&Node::Const(y))) = (
            self.code.nodes.get(a as usize),
            self.code.nodes.get(b as usize),
        ) && !self.m.heap.mentions_minus(x)
            && !self.m.heap.mentions_minus(y)
        {
            return Ok(if self.m.heap.cmp(x, y).is_eq() {
                Hit::Always
            } else {
                Hit::Never
            });
        }
        Ok(Hit::When(self.push(Node::Eq(a, b))?))
    }

    /// `[base EXCEPT updates]` (the expression `e`). An updated entry is its
    /// new value; TLC enumerates the old body for it when `base` is itself
    /// the unbuilt function (D-080).
    fn select_except(
        &mut self,
        e: ExprId,
        base: ExprId,
        updates: &[ExceptUpdate],
        env: usize,
        path: Path<'_>,
        depth: u32,
    ) -> Result<Option<G>, Error> {
        if path.is_empty() {
            return Ok(None);
        }
        let Some(mut walk) = self.select(base, env, path, depth)? else {
            return self.select_updated(e, base, updates, env, path, depth);
        };
        // When only fields are updated, the walk of the base evaluates its
        // other parts. TLC evaluates an updated entry of a function for `@`,
        // so there the whole value is computed first.
        let mut fields_only = true;
        for u in updates {
            let keys = self.ps(&u.path, env, Mode::Plain)?;
            if keys.len() > path.len() {
                return Ok(None);
            }
            fields_only &=
                u.at_slot.is_none() && (self.held || u.path.iter().all(|&k| self.is_string(k)));
            let mut hit = Hit::Always;
            for (&key, &at) in keys.iter().zip(path) {
                hit = match (hit, self.same_key(key, at)?) {
                    (Hit::Never, _) | (_, Hit::Never) => Hit::Never,
                    (Hit::Always, other) | (other, Hit::Always) => other,
                    (Hit::When(a), Hit::When(b)) => {
                        Hit::When(self.push(Node::And(vec![a, b].into()))?)
                    }
                };
            }
            if matches!(hit, Hit::Never) {
                continue;
            }
            let rest = &path[keys.len()..];
            fields_only &= self.held || !rest.is_empty();
            let Some(new) = self.new_value(u, env, rest, depth)? else {
                return Ok(None);
            };
            walk = match hit {
                Hit::When(cond) => self.gpush(GNode::If {
                    cond,
                    then: new,
                    other: walk,
                })?,
                _ => new,
            };
        }
        if fields_only {
            let values: Vec<ExprId> = updates.iter().map(|u| u.value).collect();
            return self.demanding(values.into_iter(), env, walk).map(Some);
        }
        self.after_value(e, env, path, walk).map(Some)
    }

    /// `[base EXCEPT updates]` where only a new value leads to a function.
    fn select_updated(
        &mut self,
        e: ExprId,
        base: ExprId,
        updates: &[ExceptUpdate],
        env: usize,
        path: Path<'_>,
        depth: u32,
    ) -> Result<Option<G>, Error> {
        let [u] = updates else { return Ok(None) };
        let keys = self.ps(&u.path, env, Mode::Plain)?;
        let whole = self.held && keys.len() == path.len();
        if keys.len() >= path.len() && !whole || u.at_slot.is_some() {
            return Ok(None);
        }
        for (&key, &at) in keys.iter().zip(path) {
            if !matches!(self.same_key(key, at)?, Hit::Always) {
                return Ok(None);
            }
        }
        let Some(walk) = self.select(u.value, env, &path[keys.len()..], depth)? else {
            return Ok(None);
        };
        if whole {
            // `EXCEPT` replaces only an entry that `base` has.
            let entry = self.applied(base, env, path)?;
            return self.after_parts(vec![entry], walk).map(Some);
        }
        if u.path.iter().all(|&k| self.is_string(k)) {
            return self.demanding([base].into_iter(), env, walk).map(Some);
        }
        self.after_value(e, env, path, walk).map(Some)
    }

    /// The new value of `u` with `rest` applied to it: one Boolean when
    /// nothing is left to apply. The caller has computed the whole value, so
    /// that Boolean is already known to hold. Under `ENABLED` it is an action
    /// (D-088).
    fn new_value(
        &mut self,
        u: &ExceptUpdate,
        env: usize,
        rest: Path<'_>,
        depth: u32,
    ) -> Result<Option<G>, Error> {
        if rest.is_empty() && self.held && u.at_slot.is_none() {
            return self.g(u.value, env).map(Some);
        }
        if rest.is_empty() {
            let held = self.konst(Handle::bool(true))?;
            return Ok(Some(self.gpush(GNode::Guard(held))?));
        }
        if u.at_slot.is_some() {
            return Ok(None);
        }
        self.select(u.value, env, rest, depth)
    }

    /// `walk` where the application of `path` to `e` holds as a value.
    fn after_value(&mut self, e: ExprId, env: usize, path: Path<'_>, walk: G) -> Result<G, Error> {
        let cond = self.applied(e, env, path)?;
        let none = self.konst(Handle::bool(false))?;
        let other = self.gpush(GNode::Guard(none))?;
        self.gpush(GNode::If {
            cond,
            then: walk,
            other,
        })
    }

    fn is_string(&self, e: ExprId) -> bool {
        matches!(self.ir.node(e).expr, Expr::Str(_))
    }
}

/// Whether two keys are equal: decided now, or by a test.
enum Hit {
    Always,
    Never,
    When(P),
}

fn prepend(key: P, path: Path<'_>) -> Vec<P> {
    std::iter::once(key).chain(path.iter().copied()).collect()
}
