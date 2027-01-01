//! Expressions that no reading can make fail ([`dive_ir::certain`]): the walk
//! of this evaluator, and the parts that are constant for both evaluators.
//!
//! A part that reads no variable and no name bound outside it has one value
//! for the whole run. Where its form proves nothing, as for `9 \div 4`, it is
//! evaluated, once and here for Core too. The evaluation gets an evaluator of
//! its own and a fixed bound on its work, so the answer depends on the part and
//! the configuration alone: not on who asks first, on values kept from
//! elsewhere, or on a limit of the run.

use std::collections::HashMap;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

use dive_ir::certain::{Constant, Form, Kind, Limits, Names, VALUE_DEPTH, form};
use dive_ir::{Arg, BuiltinOp, DefId, DefScope, Expr, ExprId, LocalRef, OpRef, StdOp, StdSupport};
use dive_value::{IntMode, SetKind, Value};

use crate::ConstBinding;
use crate::core::Core;
use crate::env::{Dyn, Env, Ev, OpVal, St, Sv};
use crate::host::{HostControl, Interrupted};

/// The most expressions the evaluation of a constant part may stand for, once
/// the definitions it uses are written out.
const EXPANDED: usize = 1024;

/// How often the evaluation of a constant part may ask to go on. It asks after
/// 1,024 rounds of its loops, and within a long operation on values.
const CHECKS: u32 = 16;

/// How deep the expressions of a specification are searched for free names.
const DEPTH: u32 = 1000;

/// What this evaluator knows about constant parts.
#[derive(Debug, Default)]
pub(crate) struct Parts {
    /// Whether each expression reads no variable and no name bound outside.
    closed: OnceLock<Vec<bool>>,
    answers: Mutex<HashMap<ExprId, Constant>>,
    /// This evaluator only computes the value of a constant part.
    bare: bool,
}

/// Ends an evaluation after a fixed number of checks.
#[derive(Debug)]
struct Bound(AtomicU32);

impl HostControl for Bound {
    fn check(&self) -> Result<(), Interrupted> {
        self.0
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |left| {
                left.checked_sub(1)
            })
            .map(|_| ())
            .map_err(|_| Interrupted::new(0))
    }
}

impl Names for Core {
    fn redirect(&self, def: DefId) -> DefId {
        Self::redirect(self, def)
    }

    fn is_value(&self, def: DefId) -> bool {
        self.def_values.contains_key(&def)
    }

    fn replaces(&self, op: StdOp) -> bool {
        let at = op as usize;
        self.std_redirect_table.get(at).is_none_or(Option::is_some)
            || self.std_value_table.get(at).is_none_or(Option::is_some)
    }

    fn exact(&self) -> bool {
        self.ctx.int_mode == IntMode::Big
    }
}

/// Where an expression is read.
struct Place {
    /// The definition whose frame this is.
    def: DefId,
    /// The values of the names; none inside a definition's body.
    env: Option<Env>,
    /// What the names hold that are bound inside the expression.
    bound: Option<Rc<Link>>,
    /// The frame around a `LET` operator.
    outer: Option<Rc<Place>>,
}

struct Link {
    slot: usize,
    held: Held,
    next: Option<Rc<Link>>,
}

#[derive(Clone)]
enum Held {
    /// An element of a domain.
    Element(Kind),
    /// An expression, read where the name is used.
    Later(Rc<Place>, ExprId),
    /// An operator passed as an argument, named where it was written.
    Operator(Rc<Place>, OpRef),
}

impl Place {
    fn top(def: DefId) -> Self {
        Self {
            def,
            env: None,
            bound: None,
            outer: None,
        }
    }

    fn real(env: Env) -> Self {
        Self {
            def: env.frame.def,
            env: Some(env),
            bound: None,
            outer: None,
        }
    }

    /// This place with `slot` holding `held`.
    fn with(&self, slot: usize, held: Held) -> Self {
        Self {
            def: self.def,
            env: self.env.clone(),
            bound: Some(Rc::new(Link {
                slot,
                held,
                next: self.bound.clone(),
            })),
            outer: self.outer.clone(),
        }
    }

    /// The frame around this one.
    fn around(&self) -> Option<Rc<Self>> {
        if let Some(outer) = &self.outer {
            return Some(outer.clone());
        }
        let env = self.env.as_ref()?;
        let frame = env.frame.parent.clone()?;
        Some(Rc::new(Self::real(Env {
            frame,
            dynamic: env.dynamic.clone(),
        })))
    }

    fn held(&self, slot: usize) -> Option<Held> {
        let mut link = self.bound.as_deref();
        while let Some(at) = link {
            if at.slot == slot {
                return Some(at.held.clone());
            }
            link = at.next.as_deref();
        }
        None
    }
}

impl Core {
    /// The kind of the value of an `e` that has one under every reading. Only
    /// the forms known to do so count; every other one may fail.
    pub(crate) fn certain_kind(self: &Arc<Self>, env: &Env, st: &St, e: ExprId) -> Option<Kind> {
        if self.parts.bare {
            return None;
        }
        let mut walk = Walk::new(self, st);
        walk.kind(&Rc::new(Place::real(env.clone())), e)
    }

    /// What is known of `e` as a constant part.
    pub(crate) fn constant_part(self: &Arc<Self>, e: ExprId) -> Constant {
        let parts = &self.parts;
        let closed = parts.closed.get_or_init(|| Closed::of(self));
        if parts.bare || !closed.get(e.index()).is_some_and(|&closed| closed) {
            return Constant::No;
        }
        let answers = || parts.answers.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(&known) = answers().get(&e) {
            return known;
        }
        let state = St::constant();
        let mut walk = Walk::new(self, &state);
        let place = Rc::new(Place::top(self.frame_owner(e)));
        let kind = walk
            .by_form(&place, e)
            .or_else(|| crate::eq3::without_reading(|| self.evaluated(e)));
        let answer = kind.map_or(Constant::MayFail, Constant::Is);
        answers().insert(e, answer);
        answer
    }

    fn frame_owner(&self, e: ExprId) -> DefId {
        self.frame_owners
            .get(e.index())
            .copied()
            .unwrap_or(DefId(0))
    }

    /// The kind of the value the constant part `e` evaluates to.
    fn evaluated(self: &Arc<Self>, e: ExprId) -> Option<Kind> {
        let mut left = EXPANDED;
        self.expanded(e, &mut left)?;
        let model = crate::Model {
            ir: self.ir.clone(),
            names: self.names.clone(),
            constants: self.consts.clone(),
            redirects: self.redirects.clone(),
            def_values: self.def_values.clone(),
        };
        let mut core = Self::new(
            model,
            self.opts,
            Arc::new(crate::core::CollectSink::default()),
        );
        core.parts.bare = true;
        let core = Arc::new(core);
        let control: Arc<dyn HostControl> = Arc::new(Bound(AtomicU32::new(CHECKS)));
        core.host.push_control(Some(control)).ok()?;
        let owner = self.frame_owner(e);
        let def = self.ir.def(owner);
        let mut env = Env::new(owner, def.depth, def.frame.len(), None, Dyn::default());
        let value = crate::core::counted_afresh(|| core.eval(&mut env, &St::constant(), e));
        let Ok(Ev::V(value)) = value else { return None };
        Walk::new(self, &St::constant()).value(&value, VALUE_DEPTH)
    }

    /// Counts the expressions `e` stands for; `None` past the bound.
    fn expanded(&self, e: ExprId, left: &mut usize) -> Option<()> {
        *left = left.checked_sub(1)?;
        let expr = self.ir.expr(e);
        let mut used: Vec<DefId> = Vec::new();
        match expr {
            Expr::Def(d) => used.push(*d),
            Expr::Let { defs, .. } => used.extend(defs.iter().copied()),
            Expr::Const(c) => {
                if let Some(Some(ConstBinding::Def(d))) = self.consts.get(c.index()) {
                    used.push(*d);
                }
            }
            _ => {}
        }
        for op in expr.op_refs() {
            if let OpRef::Def(d) = op {
                used.push(*d);
            }
        }
        for d in used {
            let d = self.redirect(d);
            let def = self.ir.def(d);
            if def.std.is_none() && !self.def_values.contains_key(&d) {
                self.expanded(def.body, left)?;
            }
        }
        expr.try_for_each_child(|child| self.expanded(child, left).ok_or(()))
            .ok()
    }
}

/// The search for the expressions that read no variable and no outer name.
struct Closed<'a> {
    core: &'a Core,
    /// The names of its frame that each expression reads and does not bind;
    /// `None` for one that is no constant part whatever they hold.
    free: Vec<Option<Rc<[usize]>>>,
    /// Whether the search has been at an expression.
    done: Vec<bool>,
    /// The definitions being searched.
    open: Vec<bool>,
}

impl<'a> Closed<'a> {
    fn of(core: &'a Core) -> Vec<bool> {
        let n = core.ir.nodes().len();
        let mut search = Self {
            core,
            free: vec![None; n],
            done: vec![false; n],
            open: vec![false; core.ir.defs().len()],
        };
        (0..n)
            .map(|i| {
                let e = ExprId(u32::try_from(i).unwrap_or(u32::MAX));
                search.free(e, DEPTH).is_some_and(|free| free.is_empty())
            })
            .collect()
    }

    fn free(&mut self, e: ExprId, depth: u32) -> Option<Rc<[usize]>> {
        if *self.done.get(e.index())? {
            return self.free[e.index()].clone();
        }
        let mut names = Vec::new();
        let found = depth
            .checked_sub(1)
            .and_then(|depth| self.names(e, &mut names, depth));
        names.sort_unstable();
        names.dedup();
        let answer: Option<Rc<[usize]>> = found.map(|()| names.into());
        self.free[e.index()].clone_from(&answer);
        self.done[e.index()] = true;
        answer
    }

    /// Adds the names that `e` reads.
    fn add(&mut self, e: ExprId, names: &mut Vec<usize>, depth: u32) -> Option<()> {
        names.extend(self.free(e, depth)?.iter());
        Some(())
    }

    /// Adds the names that `e` reads and that `bound` does not bind.
    fn within(
        &mut self,
        e: ExprId,
        bound: &[usize],
        names: &mut Vec<usize>,
        depth: u32,
    ) -> Option<()> {
        let free = self.free(e, depth)?;
        names.extend(free.iter().filter(|slot| !bound.contains(slot)));
        Some(())
    }

    /// A use of the definition `d`, whose body may read its parameters only.
    fn used(&mut self, d: DefId, args: &[Arg], depth: u32) -> Option<()> {
        let core = self.core;
        let d = core.redirect(d);
        if core.def_values.contains_key(&d) {
            return Some(());
        }
        let def = core.ir.def(d);
        if let Some(op) = def.std {
            return self.standard(op);
        }
        let value = matches!(def.scope, DefScope::LetValue { .. });
        if def.recursive || value || def.params.len() != args.len() || *self.open.get(d.index())? {
            return None;
        }
        self.open[d.index()] = true;
        let free = self.free(def.body, depth);
        self.open[d.index()] = false;
        free?
            .iter()
            .all(|&slot| slot < def.params.len())
            .then_some(())
    }

    fn standard(&mut self, op: StdOp) -> Option<()> {
        let at = op as usize;
        let replaced = self.core.std_redirect_table.get(at)?.is_some();
        let fits = !replaced && !op.impure() && op.support() == StdSupport::Core;
        // A register is no constant.
        (fits && !matches!(op, StdOp::TlcTLCGet | StdOp::TlcExtTLCGetOrDefault)).then_some(())
    }

    fn names(&mut self, e: ExprId, names: &mut Vec<usize>, depth: u32) -> Option<()> {
        let core = self.core;
        let expr = core.ir.expr(e);
        match expr {
            Expr::Local(LocalRef { up: 0, slot }) => names.push(slot.index()),
            Expr::ExceptAt => {
                let at = core.ir.lexical_at(e).filter(|at| at.up == 0)?;
                names.push(at.slot.index());
            }
            Expr::Const(c) => match core.consts.get(c.index())?.as_ref()? {
                ConstBinding::Value(_) => {}
                ConstBinding::Def(d) => self.used(*d, &[], depth)?,
            },
            Expr::Def(d) => self.used(*d, &[], depth)?,
            Expr::Apply { callee, args } => {
                match callee {
                    OpRef::Def(d) => self.used(*d, args, depth)?,
                    OpRef::Std(op) => self.standard(*op)?,
                    _ => return None,
                }
                for arg in args {
                    let Arg::Expr { expr, .. } = arg else {
                        return None;
                    };
                    self.add(*expr, names, depth)?;
                }
            }
            Expr::Quant { bounds, body, .. } | Expr::FcnCons { bounds, body } => {
                self.under(bounds, *body, names, depth)?;
            }
            Expr::SetMap { expr, bounds } => self.under(bounds, *expr, names, depth)?,
            Expr::SetFilter { bound, pred } => {
                self.under(std::slice::from_ref(bound), *pred, names, depth)?;
            }
            Expr::Let { defs, body } => self.under_let(defs, *body, names, depth)?,
            Expr::Except { base, updates } => {
                self.add(*base, names, depth)?;
                self.updates(updates, names, depth)?;
            }
            Expr::Builtin {
                op:
                    BuiltinOp::Prime
                    | BuiltinOp::Enabled
                    | BuiltinOp::Unchanged
                    | BuiltinOp::Cdot
                    | BuiltinOp::Always
                    | BuiltinOp::Eventually
                    | BuiltinOp::LeadsTo
                    | BuiltinOp::WhilePlus,
                ..
            }
            // A name of an instance has another meaning in each of them.
            | Expr::Subst { .. }
            | Expr::SubstRef { .. }
            | Expr::Local(_)
            | Expr::Var { .. }
            | Expr::Decimal { .. }
            | Expr::RecFcn { .. }
            | Expr::Prime(_)
            | Expr::Unchanged(_)
            | Expr::StepBox { .. }
            | Expr::StepAngle { .. }
            | Expr::Enabled(_)
            | Expr::Cdot(..)
            | Expr::Always(_)
            | Expr::Eventually(_)
            | Expr::LeadsTo(..)
            | Expr::WhilePlus(..)
            | Expr::Wf { .. }
            | Expr::Sf { .. }
            | Expr::TemporalQuant { .. }
            | Expr::Unbound(_)
            | Expr::Unevaluable(_) => return None,
            Expr::Bool(_)
            | Expr::Num(_)
            | Expr::Str(_)
            | Expr::Builtin { .. }
            | Expr::Junction { .. }
            | Expr::Not(_)
            | Expr::Implies(..)
            | Expr::Equiv(..)
            | Expr::If { .. }
            | Expr::Case { .. }
            | Expr::SetEnum(_)
            | Expr::Tuple(_)
            | Expr::Record(_)
            | Expr::RecordSet(_)
            | Expr::FcnSet { .. }
            | Expr::Cartesian(_)
            | Expr::FcnApply { .. }
            | Expr::RecordSelect { .. }
            | Expr::Selected(_)
            | Expr::Label { .. } => {
                expr.try_for_each_child(|child| self.add(child, names, depth).ok_or(()))
                    .ok()?;
            }
        }
        Some(())
    }

    fn under_let(
        &mut self,
        defs: &[DefId],
        body: ExprId,
        names: &mut Vec<usize>,
        depth: u32,
    ) -> Option<()> {
        let core = self.core;
        let mut bound = Vec::new();
        for &d in defs {
            let def = core.ir.def(d);
            if let DefScope::LetValue { slot, .. } = def.scope {
                self.within(def.body, &bound, names, depth)?;
                bound.push(slot.index());
            }
        }
        self.within(body, &bound, names, depth)
    }

    fn updates(
        &mut self,
        updates: &[dive_ir::ExceptUpdate],
        names: &mut Vec<usize>,
        depth: u32,
    ) -> Option<()> {
        for update in updates {
            for &key in &update.path {
                self.add(key, names, depth)?;
            }
            let at: Vec<usize> = update.at_slot.iter().map(|slot| slot.index()).collect();
            self.within(update.value, &at, names, depth)?;
        }
        Some(())
    }

    fn under(
        &mut self,
        bounds: &[dive_ir::Bound],
        body: ExprId,
        names: &mut Vec<usize>,
        depth: u32,
    ) -> Option<()> {
        let mut bound = Vec::new();
        for group in bounds {
            self.add(group.domain?, names, depth)?;
            bound.extend(group.vars.iter().map(|slot| slot.index()));
        }
        self.within(body, &bound, names, depth)
    }
}

struct Walk<'a> {
    core: &'a Arc<Core>,
    st: &'a St,
    limits: Limits,
}

impl<'a> Walk<'a> {
    fn new(core: &'a Arc<Core>, st: &'a St) -> Self {
        Self {
            core,
            st,
            limits: Limits::default(),
        }
    }

    /// The kind of the value of `e`, for an `e` that no reading makes fail.
    fn kind(&mut self, place: &Rc<Place>, e: ExprId) -> Option<Kind> {
        match self.core.constant_part(e) {
            Constant::Is(kind) => Some(kind),
            Constant::MayFail => None,
            Constant::No => self.by_form(place, e),
        }
    }

    fn kinds(&mut self, place: &Rc<Place>, items: &[ExprId]) -> Option<Vec<Kind>> {
        items.iter().map(|&item| self.kind(place, item)).collect()
    }

    fn by_form(&mut self, place: &Rc<Place>, e: ExprId) -> Option<Kind> {
        let core = self.core;
        match form(&core.ir, core.as_ref(), e) {
            Form::MayFail => None,
            Form::Is(kind) => Some(kind),
            Form::Same => self.same(place, e),
            Form::Read => {
                let Expr::Var { var, primed } = core.ir.expr(e) else {
                    return None;
                };
                let state = if *primed { &self.st.s1 } else { &self.st.s0 };
                let name = &core.ir.decl(core.ir.vars()[var.index()]).name;
                let value = core.state_variable(state, name, Some(var.index())).ok()??;
                self.value(value, VALUE_DEPTH)
            }
            Form::Of(rule, parts) => {
                self.limits.enter()?;
                let kind = self
                    .kinds(place, &parts)
                    .and_then(|kinds| rule.value(&kinds));
                self.limits.leave();
                kind
            }
            Form::Each(binder, bounds, body) => {
                self.limits.enter()?;
                let mut inner = place.clone();
                let mut domains = Vec::with_capacity(bounds.len());
                for bound in bounds {
                    let domain = self.kind(place, bound.domain?)?;
                    let element = binder.element(domain)?;
                    domains.push(domain);
                    for slot in &bound.vars {
                        inner = Rc::new(inner.with(slot.index(), Held::Element(element)));
                    }
                }
                let body = self.kind(&inner, body)?;
                self.limits.leave();
                binder.value(&domains, body)
            }
            Form::Field(record, at) => {
                let Form::Of(_, fields) = form(&core.ir, core.as_ref(), record) else {
                    return None;
                };
                self.limits.enter()?;
                let kinds = self.kinds(place, &fields);
                self.limits.leave();
                kinds?.get(at).copied()
            }
        }
    }

    /// The kind of what `e` stands for.
    fn same(&mut self, place: &Rc<Place>, e: ExprId) -> Option<Kind> {
        let core = self.core;
        match core.ir.expr(e) {
            Expr::Const(c) => match core.consts.get(c.index())?.as_ref()? {
                ConstBinding::Value(value) => self.value(value, VALUE_DEPTH),
                ConstBinding::Def(d) => self.body(place, *d, &[]),
            },
            Expr::Local(local) => self.local(place, *local),
            Expr::Def(d) => self.body(place, *d, &[]),
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => self.body(place, *d, args),
            Expr::Apply { callee, args } => {
                let (around, d) = Self::operator(place, callee)?;
                self.applied(place, around.as_ref(), d, args)
            }
            Expr::Let { defs, body } => {
                let mut inner = place.clone();
                for &d in defs {
                    let def = core.ir.def(d);
                    if let DefScope::LetValue { slot, .. } = def.scope {
                        let held = Held::Later(inner.clone(), def.body);
                        inner = Rc::new(inner.with(slot.index(), held));
                    }
                }
                self.kind(&inner, *body)
            }
            Expr::Selected(body) | Expr::Label { body, .. } => self.kind(place, *body),
            _ => None,
        }
    }

    fn local(&mut self, place: &Rc<Place>, local: LocalRef) -> Option<Kind> {
        let mut place = place.clone();
        for _ in 0..local.up {
            place = place.around()?;
        }
        let slot = local.slot.index();
        match place.held(slot) {
            Some(Held::Element(kind)) => return Some(kind),
            Some(Held::Later(place, e)) => return self.kind(&place, e),
            Some(Held::Operator(..)) => return None,
            None => {}
        }
        match place.env.as_ref()?.frame.slots.get(slot)? {
            Sv::Val(value) => self.value(value, VALUE_DEPTH),
            Sv::Thunk(thunk) => self.kind(&Rc::new(Place::real(thunk.env.clone())), thunk.expr),
            _ => None,
        }
    }

    /// The definition that `op` stands for in `place`, and a place inside the
    /// frame that its body reads.
    fn operator(place: &Rc<Place>, op: &OpRef) -> Option<(Option<Rc<Place>>, DefId)> {
        let local = match op {
            OpRef::Def(d) => return Some((Some(place.clone()), *d)),
            OpRef::Param(local) => local,
            _ => return None,
        };
        let mut place = place.clone();
        for _ in 0..local.up {
            place = place.around()?;
        }
        let slot = local.slot.index();
        match place.held(slot) {
            Some(Held::Operator(place, op)) => return Self::operator(&place, &op),
            Some(_) => return None,
            None => {}
        }
        let env = place.env.as_ref()?;
        let Sv::Op(op) = env.frame.slots.get(slot)? else {
            return None;
        };
        let OpVal::Def {
            def,
            parent,
            dynamic,
        } = &**op
        else {
            return None;
        };
        let dynamic = dynamic.as_ref().unwrap_or(&env.dynamic);
        let around = parent.clone().map(|frame| {
            Rc::new(Place::real(Env {
                frame,
                dynamic: dynamic.clone(),
            }))
        });
        Some((around, *def))
    }

    /// The kind of the definition `d` applied to `args`.
    fn body(&mut self, place: &Rc<Place>, d: DefId, args: &[Arg]) -> Option<Kind> {
        self.applied(place, Some(place), d, args)
    }

    /// As [`Self::body`], for a definition written in the frame `around` or in
    /// one inside it. The arguments are read in `place`.
    fn applied(
        &mut self,
        place: &Rc<Place>,
        around: Option<&Rc<Place>>,
        d: DefId,
        args: &[Arg],
    ) -> Option<Kind> {
        let core = self.core;
        let d = core.redirect(d);
        if let Some(value) = core.def_values.get(&d) {
            return self.value(value, VALUE_DEPTH);
        }
        let def = core.ir.def(d);
        if def.std.is_some() || def.recursive || def.params.len() != args.len() {
            return None;
        }
        // `N <- M` with `M == N` leads back to itself without a form between.
        if core.replacement_cycles().contains(&d) {
            return None;
        }
        let outer = match def.scope {
            DefScope::TopLevel => None,
            DefScope::Local { parent } | DefScope::Inline { parent } => {
                let mut at = around?.clone();
                while at.def != parent {
                    at = at.around()?;
                }
                Some(at)
            }
            DefScope::LetValue { .. } => return None,
        };
        let mut inner = Place {
            outer,
            ..Place::top(d)
        };
        for (slot, arg) in args.iter().enumerate() {
            let held = match arg {
                Arg::Expr { expr, .. } => Held::Later(place.clone(), *expr),
                Arg::Op { op, .. } => Held::Operator(place.clone(), op.clone()),
            };
            inner = inner.with(slot, held);
        }
        self.kind(&Rc::new(inner), def.body)
    }

    /// The kind of a value all of whose comparisons have a value or are open:
    /// it holds no typed model value and no expression.
    fn value(&mut self, value: &Value, depth: u32) -> Option<Kind> {
        let depth = depth.checked_sub(1)?;
        match value {
            Value::Bool(_) => Some(Kind::Bool),
            Value::Int(_) | Value::BigInt(_) => Some(Kind::Int),
            Value::Str(_) => Some(Kind::Atom),
            Value::Model(name) => name.mv_type().is_none().then_some(Kind::Atom),
            Value::Fcn(f) => {
                self.limits.read(f.len())?;
                let mut parts = Vec::with_capacity(f.len());
                for i in 0..f.len() {
                    let (key, value) = f.entry(i)?;
                    parts.push(self.value(&key, depth)?);
                    parts.push(self.value(value, depth)?);
                }
                Some(Kind::holding(&parts))
            }
            Value::Set(set) => self.set(set, depth),
        }
    }

    fn set(&mut self, set: &dive_value::Set, depth: u32) -> Option<Kind> {
        match set.kind() {
            SetKind::Interval => return Some(Kind::Ints),
            SetKind::Nat | SetKind::Int => return Some(Kind::Set),
            SetKind::Subset
            | SetKind::FcnSet
            | SetKind::RcdSet
            | SetKind::Product
            | SetKind::Seq => {
                let mut parts = Vec::new();
                for (_, part) in set.components() {
                    parts.push(self.value(&part, depth)?);
                }
                let kind = Kind::composed(&parts)?;
                return Some(if set.kind() == SetKind::Seq {
                    Kind::Composed
                } else {
                    kind
                });
            }
            _ => {}
        }
        let elements = set
            .stored_elements()
            .or_else(|| set.raw_elements())
            .or_else(|| crate::tla_cmp::unbuilt_elements(set))?;
        self.limits.read(elements.len())?;
        let mut kinds = Vec::with_capacity(elements.len());
        for element in elements {
            kinds.push(self.value(element, depth)?);
        }
        Some(Kind::listing(&kinds))
    }
}
