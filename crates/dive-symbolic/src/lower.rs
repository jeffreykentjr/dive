//! Lowering of a bound safety question to the transition form of ADR 0179.
//!
//! This is the only walk over TLA+ that the transition form needs: a backend
//! reads [`System`] and never the IR. A construct outside the fragment is
//! refused by name; nothing is approximated, except that a partial operator
//! under a quantifier, set map or function constructor raises its fault when any
//! element would fail, where TLC may stop at an earlier element.
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use dive_ir::{
    Arg, Bound, BuiltinOp, DefId, DefScope, Expr, ExprId, JunctionKind, OpRef,
    QuantKind as IrQuant, SlotKind, StdOp, VarId,
};
use num_bigint::BigInt;

use crate::datum::Datum;
use crate::finding::{FaultClass, Feature, Unsupported};
use crate::input::{Constant, Profile, SymbolicInput};
use crate::system::{Action, Branch, Choice, Fault, Predicate, System, Update, VarDecl};
use crate::term::{
    ArithOp, BindId, CmpOp, Frame, Infinite, QuantKind, SeqOp, SetOp, Term, TermId, Terms,
};

type R<T> = Result<T, String>;

/// An operator frame: the thunks of its slots.
#[derive(Clone)]
struct Env {
    def: DefId,
    parent: Option<Rc<Env>>,
    slots: BTreeMap<u32, Binding>,
}

impl Env {
    /// A module body has no caller bindings.
    fn root(def: DefId) -> Rc<Self> {
        Rc::new(Env {
            def,
            parent: None,
            slots: BTreeMap::new(),
        })
    }
}

#[derive(Clone)]
enum Binding {
    Term(TermId),
    /// Lazy argument: lowered at each use, under the use's path condition.
    Thunk(ExprId, Rc<Env>),
    Op(OpRef, Rc<Env>),
    /// The value `@` names, and whether it was read under a prime.
    Old(TermId, bool),
}

/// One path through `Init` or `Next`.
#[derive(Clone, Default)]
struct Path {
    choices: Vec<Choice>,
    guard: Vec<TermId>,
    assigned: BTreeMap<u32, Update>,
    faults: Vec<Fault>,
}

/// The most elements of a set over which the faults of a quantifier are
/// limited to those reached. Each one is asked about all smaller ones.
const ORDERED_LIMIT: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Init,
    Next,
    State,
}

struct Lower<'a> {
    input: &'a SymbolicInput,
    terms: Terms,
    /// Faults already substituted on a path keep this many choices.
    chosen: u32,
    substituted: BTreeMap<TermId, TermId>,
    binds: u32,
    /// How many quantifiers limited their faults to the elements reached.
    limited: u32,
    depth: u32,
    replacements: BTreeSet<DefId>,
    mode: Mode,
    /// Reading under a prime (`e'`).
    primed: bool,
    /// The strings and model values of the terms built so far.
    atoms: BTreeSet<Datum>,
    at: ExprId,
    /// Path condition of the value being lowered.
    cond: Vec<TermId>,
    faults: Vec<Fault>,
}

impl Lower<'_> {
    fn t(&mut self, term: Term) -> TermId {
        self.terms.intern(term)
    }
    fn konst(&mut self, d: Datum) -> TermId {
        self.note_atoms(&d);
        self.t(Term::Const(d))
    }
    fn note_atoms(&mut self, d: &Datum) {
        match d {
            Datum::Str(_) | Datum::Model(_) => {
                self.atoms.insert(d.clone());
            }
            Datum::Set(items) | Datum::Tuple(items) => {
                for x in items {
                    self.note_atoms(x);
                }
            }
            Datum::Record(fields) => {
                for (name, x) in fields {
                    self.atoms.insert(Datum::Str(name.clone()));
                    self.note_atoms(x);
                }
            }
            Datum::Function(pairs) => {
                for (k, x) in pairs {
                    self.note_atoms(k);
                    self.note_atoms(x);
                }
            }
            Datum::Bool(_) | Datum::Int(_) => {}
        }
    }
    fn truth(&mut self, b: bool) -> TermId {
        self.konst(Datum::Bool(b))
    }
    fn int(&mut self, i: i64) -> TermId {
        self.konst(Datum::Int(BigInt::from(i)))
    }
    fn not(&mut self, a: TermId) -> TermId {
        self.t(Term::Not(a))
    }
    fn and(&mut self, items: Vec<TermId>) -> TermId {
        if items.len() == 1 {
            items[0]
        } else {
            self.t(Term::And(items))
        }
    }
    fn fresh(&mut self) -> BindId {
        self.binds += 1;
        BindId(self.binds)
    }
    fn fault(&mut self, bad: TermId) {
        let mut items = self.cond.clone();
        items.push(bad);
        let when = self.and(items);
        self.faults.push(Fault {
            after: self.chosen,
            when,
            class: FaultClass::Evaluation,
            at: self.at,
        });
    }

    /// TLC builds every domain of a list of bounds before it binds any, so
    /// each is built even where an earlier one is empty, and a domain it cannot
    /// enumerate is an error. For each of several domains this is a condition
    /// to be raised as a fault: one that never holds and reads the domain, so
    /// that a backend evaluates it, or one that always holds.
    fn unbuilt(&mut self, domains: &[(u32, TermId)], least: usize) -> Vec<TermId> {
        if domains.len() < least {
            return Vec::new();
        }
        domains
            .iter()
            .map(|&(_, domain)| {
                if !self.enumerable(domain) {
                    return self.truth(true);
                }
                let none = self.konst(Datum::set(Vec::new()));
                let built = self.t(Term::Subset(none, domain));
                self.not(built)
            })
            .collect()
    }

    /// Whether TLC can enumerate `set`, as far as its form tells.
    fn enumerable(&self, set: TermId) -> bool {
        match self.terms.get(set) {
            Some(Term::Infinite(_)) => false,
            Some(Term::PowerSet(base)) => self.enumerable(*base),
            // `[{} -> S]` has one member whatever `S` is.
            Some(Term::FunctionSet(domain, range)) => {
                self.members_of(*domain) == Some((Vec::new(), true))
                    || (self.enumerable(*domain) && self.enumerable(*range))
            }
            Some(Term::Filter { domain, .. }) => self.enumerable(*domain),
            Some(Term::SetOp(SetOp::Union, a, b)) => self.enumerable(*a) && self.enumerable(*b),
            Some(Term::SetOp(SetOp::Intersect, a, b)) => self.enumerable(*a) || self.enumerable(*b),
            Some(Term::SetOp(SetOp::Difference, a, _)) => self.enumerable(*a),
            _ => true,
        }
    }

    /// A list of pure integer quantifiers needs no enumeration. Other
    /// bound lists still check construction of every domain, including
    /// those after an empty domain. Set builders must always enumerate.
    fn integer_bounds(&self, domains: &[(u32, TermId)]) -> bool {
        domains.iter().all(|&(_, domain)| {
            matches!(
                self.terms.get(domain),
                Some(Term::Infinite(Infinite::Nat | Infinite::Int))
            )
        })
    }

    fn build_all(&mut self, domains: &[(u32, TermId)]) {
        for never in self.unbuilt(domains, 2) {
            self.fault(never);
        }
    }

    /// [`Self::build_all`] in action position.
    fn build_all_on(&mut self, domains: &[(u32, TermId)], least: usize, path: &mut Path) -> R<()> {
        for never in self.unbuilt(domains, least) {
            self.fault_on(never, path)?;
        }
        Ok(())
    }

    /// [`Self::fault`] in action position.
    fn fault_on(&mut self, bad: TermId, path: &mut Path) -> R<()> {
        let mut items = path.guard.clone();
        items.push(bad);
        let when = self.and(items);
        path.faults.push(Fault {
            after: u32::try_from(path.choices.len()).map_err(|_| "too many choices")?,
            when,
            class: FaultClass::Evaluation,
            at: self.at,
        });
        Ok(())
    }

    fn datum(json: &serde_json::Value) -> R<Datum> {
        use serde_json::Value as J;
        Ok(match json {
            J::Bool(b) => Datum::Bool(*b),
            J::Number(n) => Datum::Int(n.to_string().parse().map_err(|_| "number")?),
            J::String(s) => Datum::Str(s.clone()),
            J::Object(o) => {
                let (tag, body) = o.iter().next().ok_or("empty object")?;
                match (tag.as_str(), body) {
                    ("model", J::String(s)) => Datum::Model(s.clone()),
                    ("set", J::Array(a)) => {
                        Datum::set(a.iter().map(Self::datum).collect::<R<_>>()?)
                    }
                    ("seq", J::Array(a)) => {
                        Datum::Tuple(a.iter().map(Self::datum).collect::<R<_>>()?)
                    }
                    ("fcn", J::Array(entries)) if o.len() == 1 => {
                        let mut pairs = Vec::with_capacity(entries.len());
                        for entry in entries {
                            let Some([key, value]) = entry.as_array().map(Vec::as_slice) else {
                                return Err("configured function entry".into());
                            };
                            pairs.push((Self::datum(key)?, Self::datum(value)?));
                        }
                        Datum::function(pairs).ok_or("conflicting configured function entries")?
                    }
                    ("record", J::Object(f)) => Datum::record(
                        f.iter()
                            .map(|(k, v)| Ok((k.clone(), Self::datum(v)?)))
                            .collect::<R<_>>()?,
                    )
                    .ok_or("record")?,
                    other => return Err(format!("configured value {other:?}")),
                }
            }
            other => return Err(format!("configured value {other}")),
        })
    }

    fn local(env: &Rc<Env>, up: u32, slot: u32) -> R<(Rc<Env>, Option<Binding>)> {
        let mut e = env.clone();
        for _ in 0..up {
            e = e.parent.clone().ok_or("frame depth")?;
        }
        let b = e.slots.get(&slot).cloned();
        Ok((e, b))
    }

    /// A passed operator closes over the frame where it was named. Its
    /// actual arguments instead refer to the caller, even after forwarding.
    fn frame(&self, def: DefId, args: &[Arg], caller: &Rc<Env>, lexical: &Rc<Env>) -> R<Rc<Env>> {
        let input = self.input;
        let d = input.ir.def(def);
        let parent = match d.scope {
            DefScope::TopLevel => None,
            DefScope::Local { parent } | DefScope::Inline { parent } => {
                let mut e = lexical.clone();
                while e.def != parent {
                    e = e.parent.clone().ok_or_else(|| {
                        format!(
                            "operator `{}` used outside the definition that encloses it",
                            d.name
                        )
                    })?;
                }
                Some(e)
            }
            DefScope::LetValue { .. } => return Err("LetValue applied".into()),
        };
        let mut slots = BTreeMap::new();
        for (i, arg) in args.iter().enumerate() {
            let binding = match arg {
                Arg::Expr { expr, .. } => Binding::Thunk(*expr, caller.clone()),
                Arg::Op { op, .. } => Binding::Op(op.clone(), caller.clone()),
            };
            slots.insert(
                u32::try_from(i).map_err(|_| "too many parameters")?,
                binding,
            );
        }
        Ok(Rc::new(Env { def, parent, slots }))
    }

    /// Resolves an operator reference to a definition and its frame.
    fn resolve(callee: &OpRef, env: &Rc<Env>) -> R<(OpRef, Rc<Env>)> {
        match callee {
            OpRef::Param(r) => match Self::local(env, r.up, r.slot.0)?.1 {
                Some(Binding::Op(op, at)) => Self::resolve(&op, &at),
                _ => Err("operator parameter".into()),
            },
            other => Ok((other.clone(), env.clone())),
        }
    }

    fn bind_slot(env: &Rc<Env>, slot: u32, value: TermId) -> Rc<Env> {
        let mut e = (**env).clone();
        e.slots.insert(slot, Binding::Term(value));
        Rc::new(e)
    }

    /// Lowers `body` with one bound variable and wraps the faults raised
    /// inside it by `\E x \in domain`. `stops` is the quantifier that `body`
    /// decides, if TLC takes the elements of `domain` one after the other.
    fn under_bind(
        &mut self,
        domain: TermId,
        slot: u32,
        stops: Option<QuantKind>,
        env: &Rc<Env>,
        body: impl FnOnce(&mut Self, &Rc<Env>) -> R<TermId>,
    ) -> R<(BindId, TermId)> {
        let bind = self.fresh();
        let x = self.t(Term::Bound(bind));
        let inner = Self::bind_slot(env, slot, x);
        let (mark, limited) = (self.faults.len(), self.limited);
        let cond = std::mem::take(&mut self.cond);
        let out = body(self, &inner);
        self.cond = cond;
        let out = out?;
        let mut raised: Vec<Fault> = self.faults.split_off(mark);
        // A fault that an inner quantifier limited already is kept as it is,
        // which bounds the size of the condition.
        let stops = stops.filter(|_| {
            !raised.is_empty()
                && self.limited == limited
                && self.terms.ascending(domain)
                && self.most(domain).is_some_and(|most| most <= ORDERED_LIMIT)
        });
        if let Some(kind) = stops {
            self.stop_at_decision(kind, bind, domain, out, &mut raised);
        }
        for f in raised {
            // Over-approximates left-to-right short-circuit across elements
            // whose order is not known.
            let some = if stops.is_some() {
                f.when
            } else {
                self.some(bind, domain, vec![f.when])
            };
            let mut items = self.cond.clone();
            items.push(some);
            let when = self.and(items);
            self.faults.push(Fault { when, ..f });
        }
        Ok((bind, out))
    }

    /// The body of a set map over `bounds` and the binders in `binds`,
    /// outermost first.
    fn map_body(
        &mut self,
        bounds: &[(u32, TermId)],
        expr: ExprId,
        env: &Rc<Env>,
        binds: &mut Vec<(BindId, TermId)>,
    ) -> R<TermId> {
        let Some((&(slot, domain), rest)) = bounds.split_first() else {
            return self.value(expr, env);
        };
        let mut inner = Vec::new();
        let (bind, body) = self.under_bind(domain, slot, None, env, |s, env| {
            s.map_body(rest, expr, env, &mut inner)
        })?;
        binds.push((bind, domain));
        binds.append(&mut inner);
        Ok(body)
    }

    /// The domains of `bounds`. TLC evaluates every one of them before it
    /// binds a variable, also when an earlier one is empty.
    fn domains(&mut self, bounds: &[(u32, ExprId)], env: &Rc<Env>) -> R<Vec<(u32, TermId)>> {
        bounds
            .iter()
            .map(|&(slot, d)| Ok((slot, self.value(d, env)?)))
            .collect()
    }

    fn single(bounds: &[Bound]) -> R<Vec<(u32, ExprId)>> {
        let mut out = Vec::new();
        for b in bounds {
            if b.tuple {
                return Err("tuple bound".into());
            }
            let d = b.domain.ok_or("unbounded quantifier")?;
            for v in &b.vars {
                out.push((v.0, d));
            }
        }
        Ok(out)
    }

    fn quant(
        &mut self,
        kind: QuantKind,
        bounds: &[(u32, TermId)],
        body: ExprId,
        env: &Rc<Env>,
    ) -> R<TermId> {
        let Some(&(slot, domain)) = bounds.first() else {
            return self.value(body, env);
        };
        // TLC varies the first of several variables fastest, so it does not
        // finish the elements of the first set one after the other.
        let stops = (bounds.len() == 1).then_some(kind);
        let (bind, inner) = self.under_bind(domain, slot, stops, env, |s, e| {
            s.quant(kind, &bounds[1..], body, e)
        })?;
        Ok(self.t(Term::Quant {
            kind,
            bind,
            domain,
            body: inner,
        }))
    }

    /// Limits the faults that a quantifier over the ascending set `domain`
    /// raised to the elements TLC reaches: those without a smaller one that
    /// decides the quantifier. The first element that fails has only elements
    /// with a value before it, so its fault is never lost.
    fn stop_at_decision(
        &mut self,
        kind: QuantKind,
        bind: BindId,
        domain: TermId,
        body: TermId,
        raised: &mut [Fault],
    ) {
        // `\E bind \in domain : bind < at /\ body decides`, where `at` stands
        // for the failing element. Elements that are no integers have no
        // order here, so none of them limits a fault.
        let at = self.fresh();
        let (x, last) = (self.t(Term::Bound(bind)), self.t(Term::Bound(at)));
        let decides = match kind {
            QuantKind::Exists => body,
            QuantKind::Forall => self.not(body),
        };
        let before = self.t(Term::SmallerInteger(x, last));
        let stopped = self.some(bind, domain, vec![before, decides]);
        let reached = self.not(stopped);
        let here = self.t(Term::Eq(x, last));
        for fault in raised {
            let failed = self.some(bind, domain, vec![here, fault.when]);
            // The condition of a fault may have no value itself, so it is
            // read only for an element that TLC reaches.
            fault.when = self.some(at, domain, vec![reached, failed]);
        }
        self.limited += 1;
    }

    /// `\E bind \in domain : items[0] /\ ...`.
    fn some(&mut self, bind: BindId, domain: TermId, items: Vec<TermId>) -> TermId {
        let body = self.and(items);
        self.t(Term::Quant {
            kind: QuantKind::Exists,
            bind,
            domain,
            body,
        })
    }

    /// The most elements the written set `set` can have, where that is known.
    fn most(&self, set: TermId) -> Option<usize> {
        match self.terms.get(set)? {
            Term::Enumerate(items) => Some(items.len()),
            Term::Filter { domain, .. } => self.most(*domain),
            Term::SetOp(SetOp::Union, a, b) => Some(self.most(*a)? + self.most(*b)?),
            Term::SetOp(_, a, _) => self.most(*a),
            _ => Some(self.members_of(set)?.0.len()),
        }
    }

    fn var(&mut self, var: VarId, primed: bool) -> R<TermId> {
        let primed = primed || self.primed;
        match self.mode {
            Mode::State if primed => Ok(self.t(Term::Read {
                var,
                frame: Frame::Next,
            })),
            Mode::State => Ok(self.t(Term::Read {
                var,
                frame: Frame::Current,
            })),
            Mode::Next if !primed => Ok(self.t(Term::Read {
                var,
                frame: Frame::Current,
            })),
            Mode::Next | Mode::Init => {
                Err("a variable is read before the action assigns it".into())
            }
        }
    }

    /// A value or predicate outside action position. `path` assignments are
    /// substituted by the caller through `self.assigned`.
    fn value(&mut self, id: ExprId, env: &Rc<Env>) -> R<TermId> {
        self.depth += 1;
        if self.depth > 200 {
            return Err("recursion".into());
        }
        let at = std::mem::replace(&mut self.at, id);
        let out = self.value_inner(id, env);
        self.at = at;
        self.depth -= 1;
        out
    }

    #[allow(clippy::too_many_lines, reason = "one arm per IR form")]
    fn value_inner(&mut self, id: ExprId, env: &Rc<Env>) -> R<TermId> {
        let input = self.input;
        let ir = &input.ir;
        Ok(match ir.expr(id) {
            Expr::Bool(b) => self.truth(*b),
            Expr::Num(n) => {
                let n: BigInt = n.parse().map_err(|_| "number")?;
                self.konst(Datum::Int(n))
            }
            Expr::Str(s) => self.konst(Datum::Str(s.to_string())),
            Expr::Var { var, primed } => self.var(*var, *primed)?,
            Expr::Const(c) => match &input.constants[c.index()] {
                Constant::Value(v) => {
                    let d = Self::datum(v)?;
                    self.konst(d)
                }
                Constant::Unbound { .. } => return Err("unbound constant".into()),
            },
            Expr::Local(r) => {
                let (frame, binding) = Self::local(env, r.up, r.slot.0)?;
                match binding {
                    Some(Binding::Term(t)) => t,
                    Some(Binding::Thunk(e, at)) => self.value(e, &at)?,
                    Some(Binding::Op(..)) => return Err("operator used as value".into()),
                    Some(Binding::Old(..)) => return Err("`@` read as a name".into()),
                    None => match ir
                        .def(frame.def)
                        .frame
                        .get(r.slot.0 as usize)
                        .map(|s| s.kind.clone())
                    {
                        Some(SlotKind::LetValue(d)) => self.value(ir.def(d).body, &frame)?,
                        _ => return Err("a name whose binding the lowering does not track".into()),
                    },
                }
            }
            Expr::Def(d) => self.apply(&OpRef::Def(*d), &[], env)?,
            Expr::Apply { callee, args } => self.apply(callee, args, env)?,
            Expr::Builtin { op, args } => {
                let mut ts = Vec::new();
                for a in args {
                    ts.push(self.value(*a, env)?);
                }
                self.builtin(*op, &ts)?
            }
            Expr::Junction { kind, items, .. } => {
                let mark = self.cond.len();
                let mut ts = Vec::new();
                for i in items {
                    let t = self.value(*i, env)?;
                    ts.push(t);
                    let seen = if *kind == JunctionKind::And {
                        t
                    } else {
                        self.not(t)
                    };
                    self.cond.push(seen);
                }
                self.cond.truncate(mark);
                match kind {
                    JunctionKind::And => self.t(Term::And(ts)),
                    JunctionKind::Or => self.t(Term::Or(ts)),
                }
            }
            Expr::Not(a) => {
                let a = self.value(*a, env)?;
                self.not(a)
            }
            Expr::Implies(a, b) => {
                let a = self.value(*a, env)?;
                self.cond.push(a);
                let b = self.value(*b, env);
                self.cond.pop();
                let na = self.not(a);
                let b = b?;
                self.t(Term::Or(vec![na, b]))
            }
            Expr::Equiv(a, b) => {
                let a = self.value(*a, env)?;
                let b = self.value(*b, env)?;
                self.t(Term::Eq(a, b))
            }
            Expr::If { cond, then, other } => {
                let c = self.value(*cond, env)?;
                self.cond.push(c);
                let a = self.value(*then, env);
                self.cond.pop();
                let nc = self.not(c);
                self.cond.push(nc);
                let b = self.value(*other, env);
                self.cond.pop();
                let (a, b) = (a?, b?);
                self.t(Term::Ite(c, a, b))
            }
            Expr::Case { arms, other } => {
                let mark = self.cond.len();
                let mut done = Vec::new();
                for arm in arms {
                    let g = self.value(arm.guard, env)?;
                    self.cond.push(g);
                    let v = self.value(arm.value, env)?;
                    self.cond.pop();
                    let ng = self.not(g);
                    self.cond.push(ng);
                    done.push((g, v));
                }
                let mut out = if let Some(o) = other {
                    self.value(*o, env)?
                } else {
                    let t = self.truth(true);
                    self.cond.truncate(mark + done.len());
                    self.fault(t);
                    done.last().ok_or("empty CASE")?.1
                };
                self.cond.truncate(mark);
                for (g, v) in done.into_iter().rev() {
                    out = self.t(Term::Ite(g, v, out));
                }
                out
            }
            Expr::Quant {
                kind: IrQuant::Choose,
                bounds,
                body,
            } => {
                let b = Self::single(bounds)?;
                let [(slot, d)] = b[..] else {
                    return Err("CHOOSE with several variables".into());
                };
                let domain = self.value(d, env)?;
                let body = *body;
                let (bind, pred) =
                    self.under_bind(domain, slot, None, env, |s, e| s.value(body, e))?;
                let some = self.t(Term::Quant {
                    kind: QuantKind::Exists,
                    bind,
                    domain,
                    body: pred,
                });
                let none = self.not(some);
                self.fault(none);
                self.t(Term::Choose {
                    bind,
                    domain,
                    body: pred,
                })
            }
            Expr::Quant { kind, bounds, body } => {
                let k = if *kind == IrQuant::Exists {
                    QuantKind::Exists
                } else {
                    QuantKind::Forall
                };
                let b = Self::single(bounds)?;
                let b = self.domains(&b, env)?;
                if !self.integer_bounds(&b) {
                    self.build_all(&b);
                }
                self.quant(k, &b, *body, env)?
            }
            Expr::SetFilter { bound, pred } => {
                let b = Self::single(std::slice::from_ref(bound))?;
                let [(slot, d)] = b[..] else {
                    return Err("filter".into());
                };
                let domain = self.value(d, env)?;
                let pred = *pred;
                let (bind, keep) =
                    self.under_bind(domain, slot, None, env, |s, e| s.value(pred, e))?;
                self.t(Term::Filter { bind, domain, keep })
            }
            Expr::SetMap { expr, bounds } => {
                let b = Self::single(bounds)?;
                let b = self.domains(&b, env)?;
                self.build_all(&b);
                let mut binds = Vec::new();
                let body = self.map_body(&b, *expr, env, &mut binds)?;
                self.t(Term::Map { binds, body })
            }
            Expr::FcnCons { bounds, body } => {
                let b = Self::single(bounds)?;
                let [(slot, d)] = b[..] else {
                    return Err("function of several arguments".into());
                };
                let domain = self.value(d, env)?;
                let body = *body;
                let (bind, body) =
                    self.under_bind(domain, slot, None, env, |s, e| s.value(body, e))?;
                self.t(Term::Lambda { bind, domain, body })
            }
            Expr::SetEnum(items) => {
                let t = self.truth(true);
                let mut out = Vec::new();
                for i in items {
                    out.push((t, self.value(*i, env)?));
                }
                self.t(Term::Enumerate(out))
            }
            Expr::Tuple(items) => {
                let mut out = Vec::new();
                for i in items {
                    out.push(self.value(*i, env)?);
                }
                self.t(Term::Tuple(out))
            }
            Expr::Record(fields) => {
                let mut out = Vec::new();
                for f in fields {
                    out.push((f.name.to_string(), self.value(f.value, env)?));
                }
                self.t(Term::Record(out))
            }
            Expr::RecordSet(fields) => {
                let mut binds = Vec::new();
                let mut body = Vec::new();
                for f in fields {
                    let domain = self.value(f.value, env)?;
                    let bind = self.fresh();
                    binds.push((bind, domain));
                    body.push((f.name.to_string(), self.t(Term::Bound(bind))));
                }
                let body = self.t(Term::Record(body));
                self.t(Term::Product { binds, body })
            }
            Expr::FcnSet { domain, range } => {
                let a = self.value(*domain, env)?;
                let b = self.value(*range, env)?;
                self.t(Term::FunctionSet(a, b))
            }
            Expr::FcnApply { fcn, arg } => {
                let f = self.value(*fcn, env)?;
                let x = self.value(*arg, env)?;
                self.domain_fault(f, x);
                self.t(Term::Apply(f, x))
            }
            Expr::RecordSelect { record, field } => {
                let r = self.value(*record, env)?;
                let x = self.konst(Datum::Str(field.to_string()));
                self.domain_fault(r, x);
                self.t(Term::Field(r, field.to_string()))
            }
            Expr::Except { base, updates } => {
                let mut out = self.value(*base, env)?;
                for u in updates {
                    let mut keys = Vec::new();
                    for p in &u.path {
                        keys.push(self.value(*p, env)?);
                    }
                    out = self.except(out, &keys, u.value, u.at_slot.map(|s| s.0), env)?;
                }
                out
            }
            Expr::Let { body, .. } | Expr::Label { body, .. } => self.value(*body, env)?,
            Expr::Selected(e) => self.value(*e, env)?,
            Expr::Prime(e) => {
                let was = std::mem::replace(&mut self.primed, true);
                let out = self.value(*e, env);
                self.primed = was;
                out?
            }
            Expr::Unchanged(e) => {
                let now = self.value(*e, env)?;
                let was = std::mem::replace(&mut self.primed, true);
                let next = self.value(*e, env);
                self.primed = was;
                let next = next?;
                self.t(Term::Eq(next, now))
            }
            // `@` belongs to the update it is written in, also inside an
            // operator that another update calls (D-063).
            Expr::ExceptAt => {
                let r = ir.lexical_at(id).ok_or("`@` outside EXCEPT")?;
                match Self::local(env, r.up, r.slot.0)?.1 {
                    Some(Binding::Old(old, primed)) if primed == self.primed => old,
                    Some(Binding::Old(..)) => {
                        return Err("a prime around an `@` bound outside it".into());
                    }
                    _ => return Err("`@` outside EXCEPT".into()),
                }
            }
            Expr::Cartesian(sets) => {
                let mut binds = Vec::new();
                let mut body = Vec::new();
                for set in sets {
                    let domain = self.value(*set, env)?;
                    let bind = self.fresh();
                    binds.push((bind, domain));
                    body.push(self.t(Term::Bound(bind)));
                }
                let body = self.t(Term::Tuple(body));
                self.t(Term::Product { binds, body })
            }
            other => return Err(format!("construct {}", other.tag())),
        })
    }

    /// `@` is the slot the lowering names.
    fn except(
        &mut self,
        f: TermId,
        keys: &[TermId],
        value: ExprId,
        at: Option<u32>,
        env: &Rc<Env>,
    ) -> R<TermId> {
        let Some((&key, rest)) = keys.split_first() else {
            return Err("empty EXCEPT path".into());
        };
        // TLC ignores an update outside the domain (with a warning) and does
        // not evaluate its value.
        let old = self.t(Term::Apply(f, key));
        let dom = self.t(Term::Domain(f));
        let inside = self.t(Term::Member(key, dom));
        self.cond.push(inside);
        let new = if rest.is_empty() {
            let env = match at {
                Some(s) => {
                    let mut inner = (**env).clone();
                    inner.slots.insert(s, Binding::Old(old, self.primed));
                    Rc::new(inner)
                }
                None => env.clone(),
            };
            self.value(value, &env)
        } else {
            self.except(old, rest, value, at, env)
        };
        self.cond.pop();
        let new = new?;
        Ok(self.t(Term::Except(f, key, new)))
    }

    fn domain_fault(&mut self, f: TermId, x: TermId) {
        let dom = self.t(Term::Domain(f));
        let inside = self.t(Term::Member(x, dom));
        let bad = self.not(inside);
        self.fault(bad);
    }

    fn builtin(&mut self, op: BuiltinOp, a: &[TermId]) -> R<TermId> {
        Ok(match (op, a) {
            (BuiltinOp::Eq | BuiltinOp::Equiv, &[x, y]) => self.t(Term::Eq(x, y)),
            (BuiltinOp::Neq, &[x, y]) => {
                let e = self.t(Term::Eq(x, y));
                self.not(e)
            }
            (BuiltinOp::In, &[x, s]) => self.t(Term::Member(x, s)),
            (BuiltinOp::NotIn, &[x, s]) => {
                let e = self.t(Term::Member(x, s));
                self.not(e)
            }
            (BuiltinOp::Subseteq, &[x, y]) => self.t(Term::Subset(x, y)),
            (BuiltinOp::Cup, &[x, y]) => self.t(Term::SetOp(SetOp::Union, x, y)),
            (BuiltinOp::Cap, &[x, y]) => self.t(Term::SetOp(SetOp::Intersect, x, y)),
            (BuiltinOp::SetMinus, &[x, y]) => self.t(Term::SetOp(SetOp::Difference, x, y)),
            (BuiltinOp::PowerSet, &[x]) => self.t(Term::PowerSet(x)),
            (BuiltinOp::BigUnion, &[x]) => self.t(Term::BigUnion(x)),
            (BuiltinOp::Domain, &[x]) => self.t(Term::Domain(x)),
            (BuiltinOp::Boolean, &[]) => {
                self.konst(Datum::set(vec![Datum::Bool(false), Datum::Bool(true)]))
            }
            (BuiltinOp::Not, &[x]) => self.not(x),
            other => return Err(format!("builtin {:?}", other.0)),
        })
    }

    fn std(&mut self, op: StdOp, a: &[TermId]) -> R<TermId> {
        use StdOp as S;
        let arith = |s: &mut Self, o, v: &[TermId]| s.t(Term::Arith(o, v.to_vec()));
        // `CONSTANT Nat = {0, 1}` replaces the standard definition.
        let input = self.input;
        if let Some((_, v)) = input
            .overrides
            .iter()
            .find(|(d, _)| input.ir.def(**d).std == Some(op) && input.ir.reaches_std_uses(**d))
        {
            let v = Self::datum(v)?;
            return Ok(self.konst(v));
        }
        Ok(match (op, a) {
            (S::NaturalsPlus | S::IntegersPlus, _) => arith(self, ArithOp::Add, a),
            (S::NaturalsMinus | S::IntegersMinus, _) => arith(self, ArithOp::Sub, a),
            (S::NaturalsTimes | S::IntegersTimes, _) => arith(self, ArithOp::Mul, a),
            (S::IntegersNeg, _) => arith(self, ArithOp::Neg, a),
            (S::NaturalsDiv | S::IntegersDiv | S::NaturalsMod | S::IntegersMod, &[_, d]) => {
                // TLC divides by a negative number but takes no remainder.
                let zero = self.int(0);
                let (o, bad) = if matches!(op, S::NaturalsDiv | S::IntegersDiv) {
                    (ArithOp::Div, self.t(Term::Eq(d, zero)))
                } else {
                    (ArithOp::Mod, self.t(Term::Compare(CmpOp::Le, d, zero)))
                };
                self.fault(bad);
                arith(self, o, a)
            }
            (S::NaturalsLt | S::IntegersLt, &[x, y]) => self.t(Term::Compare(CmpOp::Lt, x, y)),
            (S::NaturalsLeq | S::IntegersLeq, &[x, y]) => self.t(Term::Compare(CmpOp::Le, x, y)),
            (S::NaturalsGt | S::IntegersGt, &[x, y]) => self.t(Term::Compare(CmpOp::Gt, x, y)),
            (S::NaturalsGeq | S::IntegersGeq, &[x, y]) => self.t(Term::Compare(CmpOp::Ge, x, y)),
            (S::NaturalsDotDot | S::IntegersDotDot, &[x, y]) => self.t(Term::Interval(x, y)),
            (S::NaturalsNat | S::IntegersNat, &[]) => self.t(Term::Infinite(Infinite::Nat)),
            (S::IntegersInt, &[]) => self.t(Term::Infinite(Infinite::Int)),
            (S::FiniteSetsCardinality, &[s]) => self.t(Term::Cardinality(s)),
            (S::SequencesLen, _) => self.t(Term::Seq(SeqOp::Len, a.to_vec())),
            (S::SequencesAppend, _) => self.t(Term::Seq(SeqOp::Append, a.to_vec())),
            (S::SequencesHead | S::SequencesTail, &[s]) => {
                let len = self.t(Term::Seq(SeqOp::Len, vec![s]));
                let zero = self.int(0);
                let bad = self.t(Term::Eq(len, zero));
                self.fault(bad);
                let o = if op == S::SequencesHead {
                    SeqOp::Head
                } else {
                    SeqOp::Tail
                };
                self.t(Term::Seq(o, vec![s]))
            }
            _ => return Err(format!("operator {}", op.name())),
        })
    }

    fn apply(&mut self, callee: &OpRef, args: &[Arg], env: &Rc<Env>) -> R<TermId> {
        let input = self.input;
        let (op, lexical) = Self::resolve(callee, env)?;
        let values = |s: &mut Self| -> R<Vec<TermId>> {
            args.iter()
                .map(|a| match a {
                    Arg::Expr { expr, .. } => s.value(*expr, env),
                    Arg::Op { .. } => Err("operator argument to a built-in".into()),
                })
                .collect()
        };
        match op {
            OpRef::Std(s) => {
                let a = values(self)?;
                self.std(s, &a)
            }
            OpRef::Builtin(b) => {
                let a = values(self)?;
                self.builtin(b, &a)
            }
            OpRef::Def(d) => {
                if let Some(v) = input.overrides.get(&d) {
                    let v = Self::datum(v)?;
                    return Ok(self.konst(v));
                }
                if let Some(s) = input.ir.def(d).std {
                    let a = values(self)?;
                    return self.std(s, &a);
                }
                if input.ir.def(d).recursive {
                    return Err("recursive operator".into());
                }
                let frame = self.frame(d, args, env, &lexical)?;
                self.value(input.ir.def(d).body, &frame)
            }
            _ => Err("operator reference".into()),
        }
    }

    /// Lowers a value in action position, substituting assigned variables.
    fn on_path(&mut self, id: ExprId, env: &Rc<Env>, path: &mut Path) -> R<TermId> {
        self.cond.clear();
        self.faults.clear();
        self.chosen = u32::try_from(path.choices.len()).map_err(|_| "too many choices")?;
        let t = self.value_subst(id, env, path)?;
        let faults = std::mem::take(&mut self.faults);
        for f in faults {
            let mut items = path.guard.clone();
            self.substituted.clear();
            let when = self.substitute(f.when, path)?;
            items.push(when);
            let when = self.and(items);
            path.faults.push(Fault { when, ..f });
        }
        Ok(t)
    }

    /// Lowers in `State` mode, then replaces reads by the path's assignments:
    /// next reads in `Next`, current reads in `Init`.
    fn value_subst(&mut self, id: ExprId, env: &Rc<Env>, path: &Path) -> R<TermId> {
        let mode = std::mem::replace(&mut self.mode, Mode::State);
        let t = self.value(id, env);
        self.mode = mode;
        let t = t?;
        self.substituted.clear();
        self.substitute(t, path)
    }

    fn substitute(&mut self, t: TermId, path: &Path) -> R<TermId> {
        if let Some(done) = self.substituted.get(&t) {
            return Ok(*done);
        }
        let out = self.substitute_term(t, path)?;
        self.substituted.insert(t, out);
        Ok(out)
    }

    fn substitute_term(&mut self, t: TermId, path: &Path) -> R<TermId> {
        let term = self.terms.get(t).cloned().ok_or("term")?;
        if let Term::Read { var, frame } = term {
            let target = match self.mode {
                Mode::Init => true,
                _ => frame == Frame::Next,
            };
            if !target {
                return Ok(t);
            }
            return match path.assigned.get(&var.0) {
                Some(Update::Assign(v)) => Ok(*v),
                Some(Update::Unchanged) => Ok(self.t(Term::Read {
                    var,
                    frame: Frame::Current,
                })),
                None => Err("a variable is read before the action assigns it".into()),
            };
        }
        let mut failed = None;
        let out = map_term(&term, &mut |c| match self.substitute(c, path) {
            Ok(v) => v,
            Err(e) => {
                failed = Some(e);
                c
            }
        });
        if let Some(e) = failed {
            return Err(e);
        }
        Ok(if out == term { t } else { self.t(out) })
    }

    /// The assignment target of `id`, when it is a variable of this mode.
    fn target(&self, id: ExprId) -> Option<VarId> {
        match self.input.ir.expr(id) {
            Expr::Var { var, primed } if *primed == (self.mode == Mode::Next) => Some(*var),
            _ => None,
        }
    }

    fn guard(&mut self, id: ExprId, env: &Rc<Env>, mut path: Path) -> R<Vec<Path>> {
        let g = self.on_path(id, env, &mut path)?;
        path.guard.push(g);
        Ok(vec![path])
    }

    fn assign(var: VarId, value: TermId, mut path: Path) -> Vec<Path> {
        path.assigned.insert(var.0, Update::Assign(value));
        vec![path]
    }

    fn unchanged(&mut self, id: ExprId, env: &Rc<Env>, mut path: Path) -> R<Vec<Path>> {
        let input = self.input;
        match input.ir.expr(id) {
            Expr::Var { var, .. } => {
                if let Some(u) = path.assigned.get(&var.0).copied() {
                    if let Update::Assign(v) = u {
                        let old = self.t(Term::Read {
                            var: *var,
                            frame: Frame::Current,
                        });
                        let eq = self.t(Term::Eq(v, old));
                        path.guard.push(eq);
                    }
                } else {
                    path.assigned.insert(var.0, Update::Unchanged);
                }
                Ok(vec![path])
            }
            Expr::Tuple(items) => {
                let mut paths = vec![path];
                for i in items {
                    let mut next = Vec::new();
                    for p in paths {
                        next.extend(self.unchanged(*i, env, p)?);
                    }
                    paths = next;
                }
                Ok(paths)
            }
            Expr::Def(d) if !input.overrides.contains_key(d) => {
                let frame = self.frame(*d, &[], env, env)?;
                self.unchanged(input.ir.def(*d).body, &frame, path)
            }
            _ => Err("UNCHANGED of a general expression".into()),
        }
    }

    /// The members a set term can have, where the configuration fixes a set
    /// that bounds them, and whether it has all of them.
    fn members_of(&self, set: TermId) -> Option<(Vec<Datum>, bool)> {
        Some(match self.terms.get(set)? {
            Term::Const(Datum::Set(items)) => (items.clone(), true),
            // `{1, 2}` written out, when every member is a constant.
            Term::Enumerate(items) => {
                let mut members = Vec::new();
                for (guard, item) in items {
                    match (self.terms.get(*guard)?, self.terms.get(*item)?) {
                        (Term::Const(Datum::Bool(true)), Term::Const(x)) => members.push(x.clone()),
                        _ => return None,
                    }
                }
                members.sort();
                members.dedup();
                (members, true)
            }
            Term::Interval(a, b) => match (self.terms.get(*a)?, self.terms.get(*b)?) {
                (Term::Const(Datum::Int(a)), Term::Const(Datum::Int(b))) => {
                    let count = usize::try_from(b - a + 1u32).unwrap_or(0);
                    if count > 1024 {
                        return None;
                    }
                    let members = std::iter::successors(Some(a.clone()), |x| Some(x + 1u32));
                    (members.take(count).map(Datum::Int).collect(), true)
                }
                _ => return None,
            },
            Term::SetOp(SetOp::Difference | SetOp::Intersect, a, _) => {
                (self.members_of(*a)?.0, false)
            }
            Term::SetOp(SetOp::Union, a, b) => {
                let (mut members, left) = self.members_of(*a)?;
                let (more, right) = self.members_of(*b)?;
                members.extend(more);
                members.sort();
                members.dedup();
                (members, left && right)
            }
            Term::Filter { domain, .. } => (self.members_of(*domain)?.0, false),
            _ => return None,
        })
    }

    /// `\A` in action position. TLC takes the conjunction of the body over
    /// the members, so a disjunction in the body splits once per member. Over
    /// a set that depends on the state, each possible member is one `\in` that
    /// guards the body.
    fn act_forall(
        &mut self,
        id: ExprId,
        bounds: &[(u32, ExprId)],
        body: ExprId,
        env: &Rc<Env>,
        mut path: Path,
    ) -> R<Vec<Path>> {
        let mut domains = Vec::new();
        for &(slot, d) in bounds {
            domains.push((slot, self.on_path(d, env, &mut path)?));
        }
        // The members read below need not evaluate a domain that is not a
        // constant, which TLC does even when it has none.
        let unread = domains
            .iter()
            .any(|&(_, d)| !matches!(self.terms.get(d), Some(Term::Const(_))));
        self.build_all_on(&domains, if unread { 1 } else { 2 }, &mut path)?;
        let mut envs = vec![(env.clone(), Vec::new())];
        for (slot, domain) in domains {
            let Some((members, exact)) = self.members_of(domain) else {
                return self.pure_guard(id, env, path);
            };
            let mut next = Vec::new();
            for (outer, conditions) in &envs {
                for member in &members {
                    let x = self.konst(member.clone());
                    let mut conditions = conditions.clone();
                    if !exact {
                        conditions.push(self.t(Term::Member(x, domain)));
                    }
                    next.push((Self::bind_slot(outer, slot, x), conditions));
                }
                if next.len() > 1024 {
                    return Err("\\A over too large a set in an action".into());
                }
            }
            envs = next;
        }
        // TLC reads the first member, then the others from last to first.
        if bounds.len() == 1 && envs.len() > 2 {
            envs[1..].reverse();
        }
        let mut paths = vec![path];
        for (inner, conditions) in envs {
            let mut next = Vec::new();
            for p in paths {
                if conditions.is_empty() {
                    next.extend(self.act(body, &inner, p)?);
                    continue;
                }
                let is_member = self.and(conditions.clone());
                let mut absent = p.clone();
                let not = self.not(is_member);
                absent.guard.push(not);
                next.push(absent);
                let mut present = p;
                present.guard.push(is_member);
                next.extend(self.act(body, &inner, present)?);
            }
            paths = next;
            if paths.len() > 4096 {
                return Err("too many action instances in one step".into());
            }
        }
        Ok(paths)
    }

    /// A `\A` over a set without a fixed bound is a guard when its body
    /// neither splits nor assigns.
    fn pure_guard(&mut self, id: ExprId, env: &Rc<Env>, path: Path) -> R<Vec<Path>> {
        let input = self.input;
        let Expr::Quant { bounds, body, .. } = input.ir.expr(id) else {
            return self.guard(id, env, path);
        };
        let mut inner = env.clone();
        for (slot, _) in Self::single(bounds)? {
            let bind = self.fresh();
            let x = self.t(Term::Bound(bind));
            inner = Self::bind_slot(&inner, slot, x);
        }
        let tried = self.act(*body, &inner, path.clone())?;
        match tried.as_slice() {
            [one] if one.assigned == path.assigned && one.choices == path.choices => {
                self.guard(id, env, path)
            }
            _ => Err("an action under \\A over a set without a fixed bound".into()),
        }
    }

    /// `CASE` in action position: the step takes the first arm that holds.
    fn act_case(
        &mut self,
        arms: &[(ExprId, ExprId)],
        other: Option<ExprId>,
        env: &Rc<Env>,
        mut path: Path,
    ) -> R<Vec<Path>> {
        let mut out = Vec::new();
        for &(guard, value) in arms {
            let g = self.on_path(guard, env, &mut path)?;
            let mut taken = path.clone();
            taken.guard.push(g);
            out.extend(self.act(value, env, taken)?);
            let not = self.not(g);
            path.guard.push(not);
        }
        if let Some(other) = other {
            out.extend(self.act(other, env, path)?);
        } else {
            // No arm holds: an evaluation error.
            let when = self.and(path.guard.clone());
            let fault = Fault {
                after: u32::try_from(path.choices.len()).map_err(|_| "too many choices")?,
                when,
                class: FaultClass::Evaluation,
                at: self.at,
            };
            match out.first_mut() {
                Some(first) => first.faults.push(fault),
                None => return Err("empty CASE".into()),
            }
        }
        Ok(out)
    }

    /// Configuration targets have no formal parameters. A replacement
    /// can still refer to itself through a constant in a branch that
    /// evaluation of its startup value never needed.
    fn replacement(
        &mut self,
        def: DefId,
        body: ExprId,
        key: Option<(u32, TermId)>,
        path: Path,
    ) -> R<Vec<Path>> {
        let target = self.input.ir.def(def);
        if !target.params.is_empty() || !matches!(target.scope, DefScope::TopLevel) {
            return Err("configured guard with parameters or local bindings".into());
        }
        if !self.replacements.insert(def) {
            return Err("recursive configured guard".into());
        }
        let mut frame = Env::root(def);
        if let Some((slot, key)) = key {
            frame = Self::bind_slot(&frame, slot, key);
        }
        let result = self.act(body, &frame, path);
        self.replacements.remove(&def);
        result
    }

    /// Walks the body of the function that `expr`, applied to `keys` with the
    /// innermost key last, selects by its form, with the last key bound. The
    /// bodies at other keys are never read, as in TLC. `None` when TLC reads
    /// one Boolean instead, or when the form does not show the function.
    #[allow(clippy::too_many_lines, reason = "one arm per IR form")]
    fn selected(
        &mut self,
        expr: ExprId,
        env: &Rc<Env>,
        keys: &mut Vec<TermId>,
        mut path: Path,
    ) -> R<Option<Vec<Path>>> {
        let input = self.input;
        let ir = &input.ir;
        if ir.walked(expr).is_some() {
            return Ok(None);
        }
        match ir.expr(expr) {
            Expr::RecordSelect { record, field } => {
                let key = self.konst(Datum::Str(field.to_string()));
                keys.push(key);
                self.selected(*record, env, keys, path)
            }
            Expr::FcnApply { fcn, arg } => {
                let key = self.on_path(*arg, env, &mut path)?;
                keys.push(key);
                self.selected(*fcn, env, keys, path)
            }
            Expr::Let { body, .. } | Expr::Label { body, .. } | Expr::Selected(body) => {
                self.selected(*body, env, keys, path)
            }
            Expr::Local(r) => {
                let (frame, binding) = Self::local(env, r.up, r.slot.0)?;
                let defined = ir.def(frame.def).frame.get(r.slot.0 as usize);
                match (binding, defined.map(|slot| &slot.kind)) {
                    (Some(Binding::Thunk(e, at)), _) => self.selected(e, &at, keys, path),
                    (None, Some(SlotKind::LetValue(d))) => {
                        self.selected(ir.def(*d).body, &frame, keys, path)
                    }
                    _ => Ok(None),
                }
            }
            Expr::Def(_) | Expr::Apply { .. } => {
                let (op, args, lexical) = match ir.expr(expr) {
                    Expr::Apply { callee, args } => {
                        let (op, lexical) = Self::resolve(callee, env)?;
                        (op, args.as_ref(), lexical)
                    }
                    Expr::Def(d) => (OpRef::Def(*d), &[][..], env.clone()),
                    _ => return Ok(None),
                };
                let OpRef::Def(d) = op else {
                    return Ok(None);
                };
                let def = ir.def(d);
                // A value computed at start-up holds Booleans already.
                let computed = ir.is_precomputed_function(d)
                    || (args.is_empty()
                        && def.level == dive_ir::Level::Constant
                        && !crate::branches::names_state(ir, d));
                if computed
                    || def.recursive
                    || def.std.is_some()
                    || input.overrides.contains_key(&d)
                {
                    return Ok(None);
                }
                let frame = self.frame(d, args, env, &lexical)?;
                self.selected(def.body, &frame, keys, path)
            }
            Expr::Record(fields) => {
                let Some(Term::Const(Datum::Str(name))) =
                    keys.last().and_then(|key| self.terms.get(*key)).cloned()
                else {
                    return Ok(None);
                };
                let Some(chosen) = fields.iter().position(|f| *f.name == *name) else {
                    return Ok(None);
                };
                keys.pop();
                for (_, f) in fields.iter().enumerate().filter(|(at, _)| *at != chosen) {
                    self.build_on(f.value, env, &mut path)?;
                }
                self.selected(fields[chosen].value, env, keys, path)
            }
            Expr::Tuple(items) => {
                let Some(key) = keys.pop() else {
                    return Ok(None);
                };
                for item in items {
                    self.build_on(*item, env, &mut path)?;
                }
                let mut out = Vec::new();
                let mut outside = Vec::new();
                for (item, at) in items.iter().zip(1..) {
                    let at = self.int(at);
                    let here = self.t(Term::Eq(key, at));
                    outside.push(self.not(here));
                    let mut taken = path.clone();
                    taken.guard.push(here);
                    let Some(paths) = self.selected(*item, env, &mut keys.clone(), taken)? else {
                        return Ok(None);
                    };
                    out.extend(paths);
                }
                let Some(first) = out.first_mut() else {
                    return Ok(None);
                };
                let bad = self.and(outside);
                self.fault_on(bad, &mut path)?;
                first.faults.extend(path.faults.last().copied());
                Ok(Some(out))
            }
            Expr::FcnCons { bounds, body } => {
                let [(slot, domain)] = Self::single(bounds)?[..] else {
                    return Ok(None);
                };
                let Some(key) = keys.pop() else {
                    return Ok(None);
                };
                let domain = self.on_path(domain, env, &mut path)?;
                let inside = self.t(Term::Member(key, domain));
                let bad = self.not(inside);
                self.fault_on(bad, &mut path)?;
                path.guard.push(inside);
                let env = Self::bind_slot(env, slot, key);
                if keys.is_empty() {
                    return Ok(Some(self.act(*body, &env, path)?));
                }
                self.selected(*body, &env, keys, path)
            }
            // The updated entry is one Boolean, any other is the base's.
            Expr::Except { base, updates } => {
                let [update] = updates.as_ref() else {
                    return Ok(None);
                };
                if update.path.len() != keys.len() {
                    return Ok(None);
                }
                let mut equal = Vec::new();
                for (step, key) in update.path.iter().zip(keys.iter().rev().copied()) {
                    let step = self.on_path(*step, env, &mut path)?;
                    equal.push(self.t(Term::Eq(key, step)));
                }
                let same = self.and(equal);
                let mut other = path.clone();
                other.guard.push(self.not(same));
                path.guard.push(same);
                let mut value = self.on_path(expr, env, &mut path)?;
                for key in keys.iter().rev().copied() {
                    let domain = self.t(Term::Domain(value));
                    let inside = self.t(Term::Member(key, domain));
                    let bad = self.not(inside);
                    self.fault_on(bad, &mut path)?;
                    path.guard.push(inside);
                    value = self.t(Term::Apply(value, key));
                }
                path.guard.push(value);
                let Some(mut out) = self.selected(*base, env, keys, other)? else {
                    return Ok(None);
                };
                out.push(path);
                Ok(Some(out))
            }
            _ => Ok(None),
        }
    }

    /// Raises the faults of building `expr` in action position. TLC builds a
    /// function's domains and leaves its body until it is applied.
    fn build_on(&mut self, expr: ExprId, env: &Rc<Env>, path: &mut Path) -> R<()> {
        let input = self.input;
        match input.ir.expr(expr) {
            Expr::FcnCons { bounds, .. } => {
                for (_, domain) in Self::single(bounds)? {
                    self.on_path(domain, env, path)?;
                }
            }
            Expr::Record(fields) => {
                for f in fields {
                    self.build_on(f.value, env, path)?;
                }
            }
            Expr::Tuple(items) => {
                for item in items {
                    self.build_on(*item, env, path)?;
                }
            }
            _ => {
                self.on_path(expr, env, path)?;
            }
        }
        Ok(())
    }

    /// Action position: every disjunction and existential splits, as TLC does.
    #[allow(clippy::too_many_lines, reason = "one arm per IR form")]
    fn act(&mut self, id: ExprId, env: &Rc<Env>, path: Path) -> R<Vec<Path>> {
        let input = self.input;
        let ir = &input.ir;
        // Once every variable is assigned TLC evaluates the rest of the action
        // as a predicate: a disjunction or `\E` no longer splits the step.
        if path.assigned.len() == ir.vars().len() {
            return self.guard(id, env, path);
        }
        // A configured name supplies its definition to the action walk.
        // Reading the precomputed value instead would lose witnesses.
        if let Some(def) = ir.walked(id) {
            return self.replacement(def, ir.def(def).body, None, path);
        }
        // Init reads a function entry as a value. Next walks the selected
        // entry with its key bound, even for a constant replacement.
        if self.mode == Mode::Next
            && let Expr::FcnApply { fcn, .. } = ir.expr(id)
            && let Some(def) = ir.walked(*fcn)
            && let Expr::FcnCons { bounds, body } = ir.expr(ir.def(def).body)
        {
            let [(slot, _)] = Self::single(bounds)?[..] else {
                return Err("function of several arguments".into());
            };
            // Keep the lookup's domain and argument faults, and use the
            // same key after substitution of earlier assignments.
            let mut path = path;
            let application = self.on_path(id, env, &mut path)?;
            let Some(Term::Apply(_, key)) = self.terms.get(application) else {
                return Err("indexed action guard".into());
            };
            return self.replacement(def, *body, Some((slot, *key)), path);
        }
        if self.mode == Mode::Next
            && matches!(ir.expr(id), Expr::FcnApply { .. })
            && let Some(paths) = self.selected(id, env, &mut Vec::new(), path.clone())?
        {
            return Ok(paths);
        }
        match ir.expr(id) {
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => {
                let mut paths = vec![path];
                for i in items {
                    let mut next = Vec::new();
                    for p in paths {
                        next.extend(self.act(*i, env, p)?);
                    }
                    paths = next;
                }
                Ok(paths)
            }
            Expr::Junction {
                kind: JunctionKind::Or,
                items,
                ..
            } => {
                let mut out = Vec::new();
                for i in items {
                    out.extend(self.act(*i, env, path.clone())?);
                }
                Ok(out)
            }
            Expr::Quant {
                kind: IrQuant::Exists,
                bounds,
                body,
            } => {
                let mut path = path;
                let mut domains = Vec::new();
                for (slot, d) in Self::single(bounds)? {
                    domains.push((slot, self.on_path(d, env, &mut path)?));
                }
                if !self.integer_bounds(&domains) {
                    self.build_all_on(&domains, 2, &mut path)?;
                }
                let mut env = env.clone();
                for (slot, domain) in domains {
                    let bind = self.fresh();
                    let x = self.t(Term::Bound(bind));
                    env = Self::bind_slot(&env, slot, x);
                    path.choices.push(Choice { bind, domain });
                }
                self.act(*body, &env, path)
            }
            Expr::If { cond, then, other } => {
                let mut path = path;
                let c = self.on_path(*cond, env, &mut path)?;
                let mut yes = path.clone();
                yes.guard.push(c);
                let mut no = path;
                let nc = self.not(c);
                no.guard.push(nc);
                let mut out = self.act(*then, env, yes)?;
                out.extend(self.act(*other, env, no)?);
                Ok(out)
            }
            Expr::Let { body, .. } | Expr::Label { body, .. } | Expr::Selected(body) => {
                self.act(*body, env, path)
            }
            Expr::Quant {
                kind: IrQuant::Forall,
                bounds,
                body,
            } => self.act_forall(id, &Self::single(bounds)?, *body, env, path),
            Expr::Implies(a, b) => {
                let mut path = path;
                let c = self.on_path(*a, env, &mut path)?;
                let mut no = path.clone();
                let nc = self.not(c);
                no.guard.push(nc);
                let mut yes = path;
                yes.guard.push(c);
                let mut out = vec![no];
                out.extend(self.act(*b, env, yes)?);
                Ok(out)
            }
            Expr::Case { arms, other } => {
                let arms: Vec<_> = arms.iter().map(|arm| (arm.guard, arm.value)).collect();
                self.act_case(&arms, *other, env, path)
            }
            // An argument or a `LET` definition without parameters used as
            // an action splits as it would written here.
            Expr::Local(r) => {
                let (frame, binding) = Self::local(env, r.up, r.slot.0)?;
                let defined = ir.def(frame.def).frame.get(r.slot.0 as usize);
                match (binding, defined.map(|slot| &slot.kind)) {
                    (Some(Binding::Thunk(e, at)), _) => self.act(e, &at, path),
                    (None, Some(SlotKind::LetValue(d))) => self.act(ir.def(*d).body, &frame, path),
                    _ => self.guard(id, env, path),
                }
            }
            // A module definition which TLC computed at startup is a
            // single Boolean test. Its witnesses do not generate branches.
            // Even an unused LET that reads state can prevent that startup
            // evaluation. An inline LET definition still splits as written.
            Expr::Def(d)
                if ir.node(id).level == dive_ir::Level::Constant
                    && !crate::branches::names_state(ir, *d) =>
            {
                self.guard(id, env, path)
            }
            Expr::Def(d) if ir.def(*d).std.is_none() && !input.overrides.contains_key(d) => {
                if ir.def(*d).recursive {
                    return Err("recursive action".into());
                }
                let frame = self.frame(*d, &[], env, env)?;
                self.act(ir.def(*d).body, &frame, path)
            }
            Expr::Apply { callee, args } => {
                let (op, lexical) = Self::resolve(callee, env)?;
                match op {
                    OpRef::Def(d)
                        if ir.def(d).std.is_none() && !input.overrides.contains_key(&d) =>
                    {
                        if ir.def(d).recursive {
                            return Err("recursive action".into());
                        }
                        let frame = self.frame(d, args, env, &lexical)?;
                        self.act(ir.def(d).body, &frame, path)
                    }
                    _ => self.guard(id, env, path),
                }
            }
            Expr::Unchanged(e) if self.mode == Mode::Next => self.unchanged(*e, env, path),
            Expr::Builtin {
                op: op @ (BuiltinOp::Eq | BuiltinOp::In),
                args,
            } => {
                let (lhs, rhs) = (args[0], args[1]);
                match self.target(lhs) {
                    Some(var) if !path.assigned.contains_key(&var.0) => {
                        let mut path = path;
                        let r = self.on_path(rhs, env, &mut path)?;
                        if *op == BuiltinOp::Eq {
                            Ok(Self::assign(var, r, path))
                        } else {
                            let bind = self.fresh();
                            let x = self.t(Term::Bound(bind));
                            path.choices.push(Choice { bind, domain: r });
                            Ok(Self::assign(var, x, path))
                        }
                    }
                    _ => self.guard(id, env, path),
                }
            }
            _ => self.guard(id, env, path),
        }
    }

    fn branches(&mut self, id: ExprId, env: &Rc<Env>, mode: Mode) -> R<Vec<Branch>> {
        self.mode = mode;
        let paths = self.act(id, env, Path::default())?;
        let mut out = Vec::new();
        for p in paths {
            let mut updates = Vec::new();
            for v in (0_u32..).take(self.input.ir.vars().len()) {
                updates.push(
                    *p.assigned
                        .get(&v)
                        .ok_or("variable not assigned by a branch")?,
                );
            }
            let guard = self.t(Term::And(p.guard));
            out.push(Branch {
                choices: p.choices,
                guard,
                updates,
                faults: p.faults,
            });
        }
        Ok(out)
    }

    fn predicate(&mut self, name: &str, id: ExprId, env: &Rc<Env>) -> R<Predicate> {
        self.mode = Mode::State;
        self.cond.clear();
        self.faults.clear();
        let holds = self.value(id, env)?;
        Ok(Predicate {
            name: name.to_owned(),
            holds,
            faults: std::mem::take(&mut self.faults),
        })
    }
}

/// `term` with every child replaced by `f(child)`.
fn map_term(term: &Term, f: &mut impl FnMut(TermId) -> TermId) -> Term {
    use Term as T;
    match term {
        T::Const(_) | T::Read { .. } | T::Bound(_) | T::Infinite(_) => term.clone(),
        T::Not(a) => T::Not(f(*a)),
        T::And(v) => T::And(v.iter().map(|x| f(*x)).collect()),
        T::Or(v) => T::Or(v.iter().map(|x| f(*x)).collect()),
        T::Ite(a, b, c) => T::Ite(f(*a), f(*b), f(*c)),
        T::Eq(a, b) => T::Eq(f(*a), f(*b)),
        T::Before(a, b) => T::Before(f(*a), f(*b)),
        T::SmallerInteger(a, b) => T::SmallerInteger(f(*a), f(*b)),
        T::Arith(o, v) => T::Arith(*o, v.iter().map(|x| f(*x)).collect()),
        T::Compare(o, a, b) => T::Compare(*o, f(*a), f(*b)),
        T::Tuple(v) => T::Tuple(v.iter().map(|x| f(*x)).collect()),
        T::Record(v) => T::Record(v.iter().map(|(n, x)| (n.clone(), f(*x))).collect()),
        T::Field(a, n) => T::Field(f(*a), n.clone()),
        T::Lambda { bind, domain, body } => T::Lambda {
            bind: *bind,
            domain: f(*domain),
            body: f(*body),
        },
        T::Apply(a, b) => T::Apply(f(*a), f(*b)),
        T::Except(a, b, c) => T::Except(f(*a), f(*b), f(*c)),
        T::Domain(a) => T::Domain(f(*a)),
        T::Enumerate(v) => T::Enumerate(v.iter().map(|(g, x)| (f(*g), f(*x))).collect()),
        T::Interval(a, b) => T::Interval(f(*a), f(*b)),
        T::PowerSet(a) => T::PowerSet(f(*a)),
        T::FunctionSet(a, b) => T::FunctionSet(f(*a), f(*b)),
        T::Filter { bind, domain, keep } => T::Filter {
            bind: *bind,
            domain: f(*domain),
            keep: f(*keep),
        },
        T::Map { binds, body } => T::Map {
            binds: binds.iter().map(|(b, d)| (*b, f(*d))).collect(),
            body: f(*body),
        },
        T::Product { binds, body } => T::Product {
            binds: binds.iter().map(|(b, d)| (*b, f(*d))).collect(),
            body: f(*body),
        },
        T::SetOp(o, a, b) => T::SetOp(*o, f(*a), f(*b)),
        T::BigUnion(a) => T::BigUnion(f(*a)),
        T::Member(a, b) => T::Member(f(*a), f(*b)),
        T::Subset(a, b) => T::Subset(f(*a), f(*b)),
        T::Cardinality(a) => T::Cardinality(f(*a)),
        T::Seq(o, v) => T::Seq(*o, v.iter().map(|x| f(*x)).collect()),
        T::Quant {
            kind,
            bind,
            domain,
            body,
        } => T::Quant {
            kind: *kind,
            bind: *bind,
            domain: f(*domain),
            body: f(*body),
        },
        T::Choose { bind, domain, body } => T::Choose {
            bind: *bind,
            domain: f(*domain),
            body: f(*body),
        },
        T::Fold {
            over,
            start,
            acc,
            item,
            step,
        } => T::Fold {
            over: f(*over),
            start: f(*start),
            acc: *acc,
            item: *item,
            step: f(*step),
        },
    }
}

/// Lowers a bound safety question.
///
/// # Errors
///
/// [`Unsupported`] naming the first construct outside the fragment.
pub fn lower(input: &SymbolicInput) -> Result<System, Unsupported> {
    build(input).map_err(|detail| Unsupported {
        feature: Feature::Construct("transition form"),
        detail,
        at: None,
    })
}

fn build(input: &SymbolicInput) -> R<System> {
    // The terms follow dive's own profile, which differs from TLC where the
    // TLC profile reproduces an error or a bounded integer.
    if input.profile == Profile::Tlc {
        return Err("the TLC-compatible profile".into());
    }
    if !input.action_constraints.is_empty() {
        return Err("ACTION_CONSTRAINT".into());
    }
    if let Some(property) = input
        .step_properties
        .as_ref()
        .and_then(|steps| steps.first())
    {
        return Err(format!("action property {}", property.name));
    }
    if let Some(property) = input.init_properties.first() {
        return Err(format!("initial property {}", property.name));
    }
    let ir = input.ir.clone();
    let root = |e: ExprId| -> Rc<Env> {
        let def = ir
            .defs()
            .iter()
            .position(|d| d.body == e)
            .and_then(|i| u32::try_from(i).ok())
            .map_or(DefId(0), DefId);
        Env::root(def)
    };
    let mut l = Lower {
        input,
        terms: Terms::default(),
        chosen: 0,
        substituted: BTreeMap::new(),
        binds: 0,
        limited: 0,
        depth: 0,
        replacements: BTreeSet::new(),
        mode: Mode::State,
        primed: false,
        atoms: BTreeSet::new(),
        at: input.init,
        cond: Vec::new(),
        faults: Vec::new(),
    };
    let mut vars = Vec::new();
    for (i, decl) in ir.vars().iter().enumerate() {
        vars.push(VarDecl {
            id: VarId(u32::try_from(i).map_err(|_| "too many variables")?),
            name: ir.decl(*decl).name.clone(),
        });
    }
    let init = l.branches(input.init, &root(input.init), Mode::Init)?;
    let next = l.branches(input.next, &root(input.next), Mode::Next)?;
    l.chosen = 0;
    let mut invariants = Vec::new();
    for named in &input.invariants {
        invariants.push(l.predicate(&named.name, named.expr, &root(named.expr))?);
    }
    let mut constraints = Vec::new();
    for expr in &input.constraints {
        constraints.push(l.predicate("CONSTRAINT", *expr, &root(*expr))?);
    }
    let mut assumptions = Vec::new();
    for named in &input.assumptions {
        assumptions.push(l.predicate(&named.name, named.expr, &root(named.expr))?);
    }
    Ok(System {
        terms: l.terms,
        vars,
        atom_order: std::mem::take(&mut l.atoms).into_iter().collect(),
        init,
        actions: vec![Action {
            name: "Next".to_owned(),
            location: input.next,
            branches: next,
        }],
        invariants,
        constraints,
        action_constraints: Vec::new(),
        assumptions,
        check_deadlock: input.check_deadlock,
        symmetry: input.symmetry.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::Lower;
    use serde_json::json;

    #[test]
    fn malformed_or_conflicting_configured_entries_are_refused() {
        for entries in [
            json!([true]),
            json!([[0]]),
            json!([[0, true, false]]),
            json!([[0, true], [0, false]]),
        ] {
            assert!(Lower::datum(&json!({"fcn": entries})).is_err(), "{entries}");
        }
    }
}
