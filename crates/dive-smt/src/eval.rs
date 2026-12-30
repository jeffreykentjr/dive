//! Evaluation of [`Term`]s over symbolic values.
//!
//! An operator applied outside its domain or type yields no value here and
//! records the condition in [`Eval::bad`], under the path condition at which
//! the operand is reached, so that a solver can be asked whether that ever
//! happens.

#![allow(
    clippy::many_single_char_names,
    reason = "two operands, their guards and their terms"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use dive_symbolic::datum::Datum;
use dive_symbolic::ops::model_type;
use dive_symbolic::system::System;
use dive_symbolic::term::{
    ArithOp, BindId, CmpOp, Frame, Infinite, QuantKind, SeqOp, SetOp, Term, TermId,
};
use num_bigint::BigInt;

use crate::script::{Name, Script};
use crate::value::{Elem, Entries, Product, Value};

/// The most members of a set whose subsets are expanded.
const POWERSET_LIMIT: usize = 12;
/// The most functions of a function set that are expanded.
const FUNCTION_LIMIT: usize = 4096;
/// The most integers of an interval that are expanded.
const INTERVAL_LIMIT: usize = 4096;

pub(crate) type Outcome<T> = Result<T, String>;

/// Whether TLC compares the two constants without an error.
fn datums_comparable(a: &Datum, b: &Datum) -> bool {
    use Datum as D;
    let graph = |d: &Datum| -> Option<Vec<(Datum, Datum)>> {
        Some(match d {
            D::Tuple(items) => items
                .iter()
                .zip(1_u64..)
                .map(|(x, at)| (D::Int(BigInt::from(at)), x.clone()))
                .collect(),
            D::Record(fields) => fields
                .iter()
                .map(|(k, x)| (D::Str(k.clone()), x.clone()))
                .collect(),
            D::Function(pairs) => pairs.clone(),
            _ => return None,
        })
    };
    match (a, b) {
        (D::Model(x), D::Model(y)) => match (model_type(x), model_type(y)) {
            (Some(x), Some(y)) => x == y,
            _ => true,
        },
        // A typed model value compares with model values only.
        (D::Model(x), _) | (_, D::Model(x)) => model_type(x).is_none(),
        (D::Bool(_), D::Bool(_)) | (D::Int(_), D::Int(_)) | (D::Str(_), D::Str(_)) => true,
        (D::Set(x), D::Set(y)) => x.iter().all(|a| y.iter().all(|b| datums_comparable(a, b))),
        _ => {
            let (Some(x), Some(y)) = (graph(a), graph(b)) else {
                return false;
            };
            let keys = x
                .iter()
                .all(|(k, _)| y.iter().all(|(j, _)| datums_comparable(k, j)));
            let domains = x.len() == y.len() && x.iter().zip(&y).all(|(a, b)| a.0 == b.0);
            keys && (!domains || x.iter().zip(&y).all(|(a, b)| datums_comparable(&a.1, &b.1)))
        }
    }
}

pub(crate) struct Eval<'a> {
    pub(crate) system: &'a System,
    pub(crate) script: Script,
    /// The state that reads see, one value per variable.
    pub(crate) state: Vec<Rc<Value>>,
    pub(crate) binds: BTreeMap<BindId, Rc<Value>>,
    /// The condition under which the term now evaluated is reached.
    pub(crate) path: Name,
    /// Whether some operator was applied outside its domain or type.
    pub(crate) bad: Name,
    /// The integers an integer term can take, where a bound is known.
    pub(crate) ranges: BTreeMap<Name, BTreeSet<BigInt>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Bool,
    Int,
    Str,
    /// A model value, with its type if it has one.
    Model(Option<u16>),
    Fun,
    Set,
}

impl<'a> Eval<'a> {
    pub(crate) fn new(system: &'a System) -> Self {
        Self {
            system,
            script: Script::default(),
            state: Vec::new(),
            binds: BTreeMap::new(),
            path: Script::truth(true),
            bad: Script::truth(false),
            ranges: BTreeMap::new(),
        }
    }

    fn term(&self, id: TermId) -> Outcome<&'a Term> {
        let system = self.system;
        system
            .terms
            .get(id)
            .ok_or_else(|| "a dangling term".to_owned())
    }

    /// Records that `ok` must hold wherever the current term is reached.
    pub(crate) fn require(&mut self, ok: &str) {
        let not = self.script.not(ok);
        let here = self.script.and(&self.path, &not);
        self.bad = self.script.or(&self.bad, &here);
    }

    /// Runs `body` with the path narrowed by `condition`.
    pub(crate) fn under<T>(
        &mut self,
        condition: &str,
        body: impl FnOnce(&mut Self) -> Outcome<T>,
    ) -> Outcome<T> {
        let outer = self.path.clone();
        self.path = self.script.and(&outer, condition);
        let out = body(self);
        self.path = outer;
        out
    }

    pub(crate) fn with<T>(
        &mut self,
        bind: BindId,
        value: Rc<Value>,
        body: impl FnOnce(&mut Self) -> Outcome<T>,
    ) -> Outcome<T> {
        let old = self.binds.insert(bind, value);
        let out = body(self);
        match old {
            Some(old) => self.binds.insert(bind, old),
            None => self.binds.remove(&bind),
        };
        out
    }

    /// The SMT integer quantifier used by state predicates and action
    /// enabledness. Undefinedness is always existential. In particular
    /// a true instance does not hide a fault in another instance.
    pub(crate) fn integer_quantifier(
        &mut self,
        bind: BindId,
        domain: Infinite,
        all: bool,
        body: impl FnOnce(&mut Self) -> Outcome<Name>,
    ) -> Outcome<Name> {
        let variable = self.script.begin_integer();
        let valid = if domain == Infinite::Nat {
            let zero = self.script.int(&BigInt::from(0));
            self.script.compare(Some(CmpOp::Ge), &variable, &zero)
        } else {
            Script::truth(true)
        };
        let outer = std::mem::replace(&mut self.bad, Script::truth(false));
        let value = Rc::new(Value::int(variable.clone()));
        let answer = self.under(&valid, |e| e.with(bind, value, body));
        let fault = std::mem::replace(&mut self.bad, outer);
        let guarded = answer.map(|holds| {
            if all {
                let outside = self.script.not(&valid);
                self.script.or(&outside, &holds)
            } else {
                self.script.and(&valid, &holds)
            }
        });
        self.script.end_integer();
        let fault = self.script.quantify(&variable, false, &fault);
        self.bad = self.script.or(&self.bad, &fault);
        Ok(self.script.quantify(&variable, all, &guarded?))
    }

    /// A quantifier over the members of a finite set. TLC takes them in
    /// ascending order and stops at the first one that decides, so an error
    /// counts only where no smaller member decides without one.
    fn finite_quantifier(
        &mut self,
        bind: BindId,
        domain: TermId,
        body: TermId,
        kind: QuantKind,
    ) -> Outcome<Name> {
        let all = kind == QuantKind::Forall;
        let members = self.members(domain)?;
        // `\E y, z \in S` is a quantifier directly inside another one. TLC
        // varies the first variable fastest, so the members of the outer set
        // are not finished one after the other.
        let grouped = matches!(self.term(body)?, Term::Quant { kind: inner, .. } if *inner == kind);
        let order = if !grouped && self.system.terms.ascending(domain) {
            members.iter().map(|e| e.value.integer_only()).collect()
        } else {
            None::<Vec<Name>>
        };
        let mut out = Script::truth(all);
        let mut read = Vec::new();
        for elem in members {
            let outer = std::mem::replace(&mut self.bad, Script::truth(false));
            let holds = self.under(&elem.guard, |e| {
                e.with(bind, elem.value.clone(), |e| e.truth(body))
            });
            let fault = std::mem::replace(&mut self.bad, outer);
            let holds = holds?;
            let absent = self.script.not(&elem.guard);
            let (decides, joined) = if all {
                let fails = self.script.not(&holds);
                let here = self.script.or(&absent, &holds);
                (fails, self.script.and(&out, &here))
            } else {
                let here = self.script.and(&elem.guard, &holds);
                (holds, self.script.or(&out, &here))
            };
            out = joined;
            read.push((elem.guard, decides, fault));
        }
        for (at, (_, _, fault)) in read.iter().enumerate() {
            let mut reached = fault.clone();
            if let Some(order) = &order
                && Script::known(fault) != Some(false)
            {
                for (other, (guard, decides, failed)) in read.iter().enumerate() {
                    if other == at || Script::known(&reached) == Some(false) {
                        continue;
                    }
                    let before = self
                        .script
                        .compare(Some(CmpOp::Lt), &order[other], &order[at]);
                    let sound = self.script.not(failed);
                    let stops = self.script.and(guard, decides);
                    let stops = self.script.and(&stops, &sound);
                    let stops = self.script.and(&stops, &before);
                    let goes_on = self.script.not(&stops);
                    reached = self.script.and(&reached, &goes_on);
                }
            }
            self.bad = self.script.or(&self.bad, &reached);
        }
        Ok(out)
    }

    pub(crate) fn truth(&mut self, id: TermId) -> Outcome<Name> {
        let value = self.eval(id)?;
        Ok(if let Some((guard, truth)) = &value.boolean {
            self.require(guard);
            self.script.and(guard, truth)
        } else {
            self.require("false");
            Script::truth(false)
        })
    }

    fn integer(&mut self, value: &Value) -> Name {
        if let Some((guard, term)) = &value.int {
            self.require(guard);
            term.clone()
        } else {
            self.require("false");
            self.script.int(&BigInt::from(0))
        }
    }

    fn entries(&mut self, value: &Value) -> Rc<Entries> {
        if let Some((guard, entries)) = &value.fun {
            self.require(guard);
            entries.clone()
        } else {
            self.require("false");
            Rc::default()
        }
    }

    fn kinds(value: &Value) -> Vec<(Kind, Name)> {
        let mut out = Vec::new();
        if let Some((guard, _)) = &value.boolean {
            out.push((Kind::Bool, guard.clone()));
        }
        if let Some((guard, _)) = &value.int {
            out.push((Kind::Int, guard.clone()));
        }
        for (atom, guard) in &value.atoms {
            let kind = match atom {
                Datum::Model(name) => Kind::Model(model_type(name)),
                _ => Kind::Str,
            };
            out.push((kind, guard.clone()));
        }
        if let Some((guard, _)) = &value.fun {
            out.push((Kind::Fun, guard.clone()));
        }
        if let Some((guard, _)) = &value.set {
            out.push((Kind::Set, guard.clone()));
        }
        out
    }

    // Every comparison TLA+ makes (`=`, `#`, `\in`, building a set, applying
    // a function) goes through `equal`, `compared` or `holds_member`, which
    // record where TLC would raise an error. `same`, `among` and `included`
    // only give the truth and are not asked directly by a term.

    /// `x = y`.
    pub(crate) fn equal(&mut self, x: &Value, y: &Value) -> Name {
        let always = Script::truth(true);
        self.compared(x, y, &always);
        self.same(x, y)
    }

    /// Records that TLC must compare `x` with `y` without an error wherever
    /// the current term is reached and `when` holds.
    fn compared(&mut self, x: &Value, y: &Value, when: &str) {
        let ok = self.comparable(x, y);
        let not = self.script.not(when);
        let ok = self.script.or(&not, &ok);
        self.require(&ok);
    }

    /// `ok` and, where `when` holds, `then`.
    fn also(&mut self, ok: &str, when: &str, then: &str) -> Name {
        let not = self.script.not(when);
        let here = self.script.or(&not, then);
        self.script.and(ok, &here)
    }

    /// The condition under which TLC compares `x` with `y` without an error:
    /// values of different kinds do not compare unless one is an untyped model
    /// value;
    /// functions compare their domains and, for equal domains, their values;
    /// sets compare their members.
    fn comparable(&mut self, x: &Value, y: &Value) -> Name {
        let no = Script::truth(false);
        let mut ok = Script::truth(true);
        for (a, g) in Self::kinds(x) {
            for (b, h) in Self::kinds(y) {
                if a != b && a != Kind::Model(None) && b != Kind::Model(None) {
                    let both = self.script.and(&g, &h);
                    ok = self.also(&ok, &both, &no);
                }
            }
        }
        if let (Some((g, m)), Some((h, n))) = (&x.fun, &y.fun) {
            let guards = self.script.and(g, h);
            for (k, (p, _)) in m.iter() {
                for (j, (q, _)) in n.iter() {
                    if !datums_comparable(k, j) {
                        let present = self.script.and(p, q);
                        let here = self.script.and(&guards, &present);
                        ok = self.also(&ok, &here, &no);
                    }
                }
            }
            let mut domains = guards;
            let keys: BTreeSet<&Datum> = m.keys().chain(n.keys()).collect();
            for key in &keys {
                let p = m.get(key).map_or(&no, |e| &e.0);
                let q = n.get(key).map_or(&no, |e| &e.0);
                let both = self.script.and(p, q);
                let np = self.script.not(p);
                let nq = self.script.not(q);
                let neither = self.script.and(&np, &nq);
                let agree = self.script.or(&both, &neither);
                domains = self.script.and(&domains, &agree);
            }
            // TLC stops at the first position of two sequences that differs.
            // The order of other keys is not modeled, so all are compared.
            let ordered = keys.iter().all(|key| matches!(key, Datum::Int(_)));
            let mut reached = domains;
            for key in &keys {
                if let (Some((p, a)), Some((_, b))) = (m.get(key), n.get(key)) {
                    let values = self.comparable(a, b);
                    let here = self.script.and(&reached, p);
                    ok = self.also(&ok, &here, &values);
                    if ordered {
                        let same = self.same(a, b);
                        reached = self.script.and(&reached, &same);
                    }
                }
            }
        }
        if let (Some((g, m)), Some((h, n))) = (&x.set, &y.set) {
            let guards = self.script.and(g, h);
            for a in m.iter() {
                for b in n.iter() {
                    if let (Some(k), Some(j)) = (&a.datum, &b.datum)
                        && datums_comparable(k, j)
                    {
                        continue;
                    }
                    let members = self.comparable(&a.value, &b.value);
                    let present = self.script.and(&a.guard, &b.guard);
                    let here = self.script.and(&guards, &present);
                    ok = self.also(&ok, &here, &members);
                }
            }
        }
        ok
    }

    /// Whether `x` and `y` are the same value.
    fn same(&mut self, x: &Value, y: &Value) -> Name {
        let mut out = Script::truth(false);
        if let (Some((g, a)), Some((h, b))) = (&x.boolean, &y.boolean) {
            let both = self.script.and(a, b);
            let na = self.script.not(a);
            let nb = self.script.not(b);
            let neither = self.script.and(&na, &nb);
            let same = self.script.or(&both, &neither);
            let guards = self.script.and(g, h);
            let here = self.script.and(&guards, &same);
            out = self.script.or(&out, &here);
        }
        if let (Some((g, a)), Some((h, b))) = (&x.int, &y.int) {
            let same = self.script.compare(None, a, b);
            let guards = self.script.and(g, h);
            let here = self.script.and(&guards, &same);
            out = self.script.or(&out, &here);
        }
        for (atom, g) in &x.atoms {
            if let Some(h) = y.atoms.get(atom) {
                let here = self.script.and(g, h);
                out = self.script.or(&out, &here);
            }
        }
        if let (Some((g, m)), Some((h, n))) = (&x.fun, &y.fun) {
            let mut all = self.script.and(g, h);
            let keys: BTreeSet<&Datum> = m.keys().chain(n.keys()).collect();
            for key in keys {
                if Script::known(&all) == Some(false) {
                    break;
                }
                let here = match (m.get(key), n.get(key)) {
                    (Some((p, a)), Some((q, b))) => {
                        let same = self.same(a, b);
                        let both = self.script.and(p, q);
                        let both = self.script.and(&both, &same);
                        let np = self.script.not(p);
                        let nq = self.script.not(q);
                        let neither = self.script.and(&np, &nq);
                        self.script.or(&both, &neither)
                    }
                    (Some((p, _)), None) | (None, Some((p, _))) => self.script.not(p),
                    (None, None) => Script::truth(true),
                };
                all = self.script.and(&all, &here);
            }
            out = self.script.or(&out, &all);
        }
        if let (Some((g, m)), Some((h, n))) = (&x.set, &y.set) {
            let left = self.included(m, n);
            let right = self.included(n, m);
            let guards = self.script.and(g, h);
            let both = self.script.and(&left, &right);
            let here = self.script.and(&guards, &both);
            out = self.script.or(&out, &here);
        }
        out
    }

    /// `x \in set`, comparing `x` with each member.
    fn holds_member(&mut self, set: &[Elem], x: &Value, datum: Option<&Datum>) -> Name {
        for elem in set {
            if let (Some(a), Some(b)) = (datum, elem.datum.as_ref())
                && datums_comparable(a, b)
            {
                continue;
            }
            self.compared(x, &elem.value, &elem.guard);
        }
        self.among(set, x, datum)
    }

    fn among(&mut self, set: &[Elem], x: &Value, datum: Option<&Datum>) -> Name {
        let mut out = Script::truth(false);
        for elem in set {
            let same = match (datum, elem.datum.as_ref()) {
                (Some(a), Some(b)) => Script::truth(a == b),
                _ => self.same(x, &elem.value),
            };
            let here = self.script.and(&elem.guard, &same);
            out = self.script.or(&out, &here);
        }
        out
    }

    fn included(&mut self, m: &[Elem], n: &[Elem]) -> Name {
        let mut out = Script::truth(true);
        for elem in m {
            let there = self.among(n, &elem.value, elem.datum.as_ref());
            let absent = self.script.not(&elem.guard);
            let here = self.script.or(&absent, &there);
            out = self.script.and(&out, &here);
        }
        out
    }

    /// `x \in set`, structurally where `set` is large or infinite.
    /// Records the faults of building the set `set`. TLC builds a set it is
    /// given even when nothing is looked up in it.
    fn build(&mut self, set: TermId) -> Outcome<()> {
        match self.term(set)? {
            Term::Infinite(_) => {}
            Term::PowerSet(base) => self.build(*base)?,
            Term::FunctionSet(a, b) => {
                self.build(*a)?;
                self.build(*b)?;
            }
            // The operator itself compares elements of one operand with those
            // of the other.
            Term::SetOp(op, a, b) => {
                self.build(*a)?;
                self.build(*b)?;
                let (left, right) = (self.finite(*a)?, self.finite(*b)?);
                if left && right {
                    self.eval(set)?;
                } else if *op != SetOp::Union {
                    // The members of a finite operand are looked up in the
                    // other.
                    if left {
                        self.look_up(*a, *b)?;
                    } else if right && *op == SetOp::Intersect {
                        self.look_up(*b, *a)?;
                    }
                }
            }
            _ => {
                self.eval(set)?;
            }
        }
        Ok(())
    }

    /// Whether `set` is built without an infinite set.
    fn finite(&self, set: TermId) -> Outcome<bool> {
        Ok(match self.term(set)? {
            Term::Infinite(_) => false,
            Term::PowerSet(base) => self.finite(*base)?,
            Term::FunctionSet(a, b) | Term::SetOp(_, a, b) => {
                self.finite(*a)? && self.finite(*b)?
            }
            _ => true,
        })
    }

    /// Whether TLC holds `set` enumerated, where its form settles that. TLC
    /// asks an enumerated operand of a union for a member first. A written
    /// set and an interval are; `Nat`, `SUBSET` and `[S -> T]` are not. A
    /// record set and a Cartesian product are not. The configuration may
    /// substitute a set for a constant without preserving its form.
    fn enumerated(&self, set: TermId) -> Outcome<Option<bool>> {
        Ok(match self.term(set)? {
            Term::Enumerate(_) | Term::Interval(..) => Some(true),
            Term::Infinite(_)
            | Term::PowerSet(_)
            | Term::FunctionSet(..)
            | Term::Product { .. } => Some(false),
            Term::SetOp(op, a, b) => {
                let (a, b) = (self.enumerated(*a)?, self.enumerated(*b)?);
                match (op, a, b) {
                    (SetOp::Union, Some(true), Some(true))
                    | (SetOp::Intersect, Some(true), _)
                    | (SetOp::Intersect, _, Some(true)) => Some(true),
                    (SetOp::Union, Some(false), _)
                    | (SetOp::Union, _, Some(false))
                    | (SetOp::Intersect, Some(false), Some(false)) => Some(false),
                    (SetOp::Difference, a, _) => a,
                    _ => None,
                }
            }
            _ => None,
        })
    }

    /// Whether membership in `set` asks a `SUBSET`, which TLC cannot do for
    /// every value: asking about a model value is an error there.
    fn asks_powerset(&self, set: TermId) -> Outcome<bool> {
        Ok(match self.term(set)? {
            Term::PowerSet(_) => true,
            Term::SetOp(_, a, b) => self.asks_powerset(*a)? || self.asks_powerset(*b)?,
            _ => false,
        })
    }

    /// Records the faults of looking each member of `set` up in `other`.
    fn look_up(&mut self, set: TermId, other: TermId) -> Outcome<()> {
        for elem in self.members(set)? {
            self.under(&elem.guard, |e| e.member(&elem.value, other))?;
        }
        Ok(())
    }

    /// TLC checks the shape before looking at any components. An untyped
    /// model value is comparable with any product and never belongs to it.
    fn product_shape(&mut self, record: bool, x: &Value) -> Name {
        let mut valid = Script::truth(false);
        if let Some((guard, entries)) = &x.fun {
            valid.clone_from(guard);
            for (key, (present, _)) in entries.iter() {
                // A missing tuple index is a domain mismatch. A string
                // where a tuple index is expected is a type error.
                if !matches!(
                    (record, key),
                    (true, Datum::Str(_)) | (false, Datum::Int(_))
                ) {
                    valid = self.also(&valid, present, "false");
                }
            }
        }
        for (atom, guard) in &x.atoms {
            if matches!(atom, Datum::Model(name) if model_type(name).is_none()) {
                valid = self.script.or(&valid, guard);
            }
        }
        valid
    }

    /// Compare components even when no complete tuple can be enumerated.
    /// The first mismatched component ends the membership test.
    fn product_argument(&mut self, set: &Value, x: &Value) -> Outcome<()> {
        for product in &set.products {
            let valid = self.product_shape(product.record, x);
            let ok = self.also("true", &product.guard, &valid);
            self.require(&ok);
            let Some((guard, entries)) = &x.fun else {
                continue;
            };
            let mut reached = self.script.and(&product.guard, guard);
            for (key, (present, _)) in entries.iter() {
                if !product.fields.iter().any(|(k, _)| k == key) {
                    let absent = self.script.not(present);
                    reached = self.script.and(&reached, &absent);
                }
            }
            for (key, _) in product.fields.iter() {
                let present = entries.get(key).map_or("false", |e| e.0.as_str());
                reached = self.script.and(&reached, present);
            }
            for (key, domain) in product.fields.iter() {
                let (Some((_, item)), Some(domain)) = (entries.get(key), domain) else {
                    break;
                };
                let member = self.under(&reached, |e| {
                    e.product_argument(domain, item)?;
                    let members = e.elements(domain)?;
                    Ok(e.holds_member(&members, item, None))
                })?;
                reached = self.script.and(&reached, &member);
            }
        }
        Ok(())
    }

    fn union_member(&mut self, x: &Value, sets: TermId) -> Outcome<Name> {
        let mut found = Script::truth(false);
        for outer in self.members(sets)? {
            let unseen = self.script.not(&found);
            let reached = self.script.and(&unseen, &outer.guard);
            let member = self.under(&reached, |e| {
                e.product_argument(&outer.value, x)?;
                let members = e.elements(&outer.value)?;
                Ok(e.holds_member(&members, x, None))
            })?;
            let here = self.script.and(&reached, &member);
            found = self.script.or(&found, &here);
        }
        Ok(found)
    }

    pub(crate) fn member(&mut self, x: &Value, set: TermId) -> Outcome<Name> {
        Ok(match self.term(set)? {
            Term::BigUnion(sets) => self.union_member(x, *sets)?,
            Term::Infinite(infinite @ (Infinite::Nat | Infinite::Int)) => {
                let term = self.integer(x);
                let guard = x
                    .int
                    .as_ref()
                    .map_or_else(|| Script::truth(false), |i| i.0.clone());
                if *infinite == Infinite::Nat {
                    let zero = self.script.int(&BigInt::from(0));
                    let natural = self.script.compare(Some(CmpOp::Ge), &term, &zero);
                    self.script.and(&guard, &natural)
                } else {
                    guard
                }
            }
            Term::PowerSet(base) => {
                let base = self.members(*base)?;
                let Some((guard, members)) = x.set.clone() else {
                    self.require("false");
                    return Ok(Script::truth(false));
                };
                self.require(&guard);
                for elem in members.iter() {
                    let present = elem.guard.clone();
                    self.under(&present, |e| {
                        e.holds_member(&base, &elem.value, elem.datum.as_ref());
                        Ok(())
                    })?;
                }
                let included = self.included(&members, &base);
                self.script.and(&guard, &included)
            }
            Term::FunctionSet(domain, range) => {
                let keys = self.members(*domain)?;
                self.build(*range)?;
                let Some((guard, entries)) = &x.fun else {
                    self.require("false");
                    return Ok(Script::truth(false));
                };
                self.require(guard);
                let mut all = guard.clone();
                for (key, (present, value)) in entries.iter() {
                    let at = Value::constant(&mut self.script, key);
                    let inside =
                        self.under(present, |e| Ok(e.holds_member(&keys, &at, Some(key))))?;
                    let in_range = self.under(present, |e| e.member(value, *range))?;
                    let both = self.script.and(&inside, &in_range);
                    let yes = self.script.and(present, &both);
                    let np = self.script.not(present);
                    let outside = self.script.not(&inside);
                    let no = self.script.and(&np, &outside);
                    let here = self.script.or(&yes, &no);
                    all = self.script.and(&all, &here);
                }
                for key in &keys {
                    let datum = key.datum.as_ref().ok_or("a symbolic function domain")?;
                    if !entries.contains_key(datum) {
                        let absent = self.script.not(&key.guard);
                        all = self.script.and(&all, &absent);
                    }
                }
                all
            }
            Term::SetOp(op, a, b) => {
                // A union asks its second operand first where only that one
                // is enumerated. Where that is not settled, ask both.
                let (mut first, mut second, mut both) = (*a, *b, false);
                if *op == SetOp::Union {
                    match (self.enumerated(*a)?, self.enumerated(*b)?) {
                        (Some(true), _) | (Some(false), Some(false)) => {}
                        (Some(false), Some(true)) => (first, second) = (second, first),
                        _ => both = true,
                    }
                }
                let left = self.member(x, first)?;
                // The right operand is asked only when the left does not
                // settle the answer.
                let reached = match op {
                    SetOp::Union if both => Script::truth(true),
                    SetOp::Union => self.script.not(&left),
                    SetOp::Intersect | SetOp::Difference => left.clone(),
                };
                self.build(set)?;
                let right = self.under(&reached, |e| e.member(x, second))?;
                match op {
                    SetOp::Union => self.script.or(&left, &right),
                    SetOp::Intersect => self.script.and(&left, &right),
                    SetOp::Difference => {
                        let not = self.script.not(&right);
                        self.script.and(&left, &not)
                    }
                }
            }
            _ => {
                let value = self.eval(set)?;
                self.product_argument(&value, x)?;
                let members = self.elements(&value)?;
                let datum = x.datum(&self.script);
                self.holds_member(&members, x, datum.as_ref())
            }
        })
    }

    #[allow(clippy::too_many_lines, reason = "one block per kind of value")]
    pub(crate) fn ite(&mut self, c: &str, x: &Value, y: &Value) -> Value {
        match Script::known(c) {
            Some(true) => return x.clone(),
            Some(false) => return y.clone(),
            None => {}
        }
        let nc = self.script.not(c);
        let pick = |script: &mut Script, a: Option<&Name>, b: Option<&Name>| {
            let no = Script::truth(false);
            let left = script.and(c, a.unwrap_or(&no));
            let right = script.and(&nc, b.unwrap_or(&no));
            script.or(&left, &right)
        };
        let mut out = Value::default();
        if x.boolean.is_some() || y.boolean.is_some() {
            let guard = pick(
                &mut self.script,
                x.boolean.as_ref().map(|p| &p.0),
                y.boolean.as_ref().map(|p| &p.0),
            );
            let truth = pick(
                &mut self.script,
                x.boolean.as_ref().map(|p| &p.1),
                y.boolean.as_ref().map(|p| &p.1),
            );
            out.boolean = Some((guard, truth));
        }
        let term = match (&x.int, &y.int) {
            (Some((_, a)), Some((_, b))) => Some(self.script.ite_int(c, a, b)),
            (Some((_, a)), None) | (None, Some((_, a))) => Some(a.clone()),
            (None, None) => None,
        };
        if let Some(term) = term {
            let guard = pick(
                &mut self.script,
                x.int.as_ref().map(|p| &p.0),
                y.int.as_ref().map(|p| &p.0),
            );
            if let (Some((_, a)), Some((_, b))) = (&x.int, &y.int) {
                let range = self.range(a).zip(self.range(b)).map(|(mut r, s)| {
                    r.extend(s);
                    r
                });
                if let Some(range) = range {
                    self.ranges.insert(term.clone(), range);
                }
            } else if let Some((_, one)) = x.int.as_ref().or(y.int.as_ref())
                && let Some(range) = self.range(one)
            {
                self.ranges.insert(term.clone(), range);
            }
            out.int = Some((guard, term));
        }
        let atoms: BTreeSet<&Datum> = x.atoms.keys().chain(y.atoms.keys()).collect();
        for atom in atoms {
            let guard = pick(&mut self.script, x.atoms.get(atom), y.atoms.get(atom));
            out.atoms.insert(atom.clone(), guard);
        }
        if x.fun.is_some() || y.fun.is_some() {
            let guard = pick(
                &mut self.script,
                x.fun.as_ref().map(|p| &p.0),
                y.fun.as_ref().map(|p| &p.0),
            );
            let empty = Rc::default();
            let m: &Rc<Entries> = x.fun.as_ref().map_or(&empty, |p| &p.1);
            let n: &Rc<Entries> = y.fun.as_ref().map_or(&empty, |p| &p.1);
            let keys: BTreeSet<&Datum> = m.keys().chain(n.keys()).collect();
            let mut entries = Entries::new();
            for key in keys {
                let present = pick(
                    &mut self.script,
                    m.get(key).map(|e| &e.0),
                    n.get(key).map(|e| &e.0),
                );
                let value = match (m.get(key), n.get(key)) {
                    (Some((_, a)), Some((_, b))) => Rc::new(self.ite(c, a, b)),
                    (Some((_, a)), None) | (None, Some((_, a))) => a.clone(),
                    (None, None) => continue,
                };
                entries.insert(key.clone(), (present, value));
            }
            out.fun = Some((guard, Rc::new(entries)));
        }
        if x.set.is_some() || y.set.is_some() {
            let guard = pick(
                &mut self.script,
                x.set.as_ref().map(|p| &p.0),
                y.set.as_ref().map(|p| &p.0),
            );
            let mut elems = Vec::new();
            for (side, set) in [(c, &x.set), (nc.as_str(), &y.set)] {
                if let Some((_, members)) = set {
                    for elem in members.iter() {
                        let guard = self.script.and(side, &elem.guard);
                        self.push(
                            &mut elems,
                            Elem {
                                guard,
                                ..elem.clone()
                            },
                        );
                    }
                }
            }
            out.set = Some((guard, Rc::new(elems)));
            for (condition, value) in [(c, x), (nc.as_str(), y)] {
                for product in &value.products {
                    out.products.push(Product {
                        guard: self.script.and(condition, &product.guard),
                        ..product.clone()
                    });
                }
            }
        }
        out
    }

    fn range(&self, term: &str) -> Option<BTreeSet<BigInt>> {
        match self.script.literal(term) {
            Some(value) => Some(BTreeSet::from([value.clone()])),
            None => self.ranges.get(term).cloned(),
        }
    }

    /// The integers a sum, difference or negation can take.
    fn combine_ranges(&mut self, op: ArithOp, terms: &[Name], out: &str) {
        let ranges: Option<Vec<_>> = terms.iter().map(|term| self.range(term)).collect();
        let Some(ranges) = ranges else { return };
        let combined: BTreeSet<BigInt> = match (op, ranges.as_slice()) {
            (ArithOp::Neg, [a]) => a.iter().map(|a| -a).collect(),
            (ArithOp::Add | ArithOp::Sub, [a, b]) if a.len() * b.len() <= INTERVAL_LIMIT => a
                .iter()
                .flat_map(|a| {
                    b.iter()
                        .map(move |b| if op == ArithOp::Add { a + b } else { a - b })
                })
                .collect(),
            _ => return,
        };
        self.ranges.insert(out.to_owned(), combined);
    }

    fn push(&mut self, out: &mut Vec<Elem>, elem: Elem) {
        if Script::known(&elem.guard) == Some(false) {
            return;
        }
        // TLC sorts a set's members, so they must compare.
        for old in out.iter() {
            if let (Some(a), Some(b)) = (&old.datum, &elem.datum)
                && datums_comparable(a, b)
            {
                continue;
            }
            let both = self.script.and(&old.guard, &elem.guard);
            self.compared(&old.value, &elem.value, &both);
        }
        // Members written as the same terms are one member. Without this a
        // set carried through many steps doubles at each.
        if let Some(old) = out.iter_mut().find(|old| {
            old.datum == elem.datum && (elem.datum.is_some() || old.value == elem.value)
        }) {
            old.guard = self.script.or(&old.guard, &elem.guard);
            return;
        }
        out.push(elem);
    }

    /// The members of a finite set term, each with its guard, without
    /// repeats.
    pub(crate) fn members(&mut self, id: TermId) -> Outcome<Vec<Elem>> {
        let value = self.eval(id)?;
        self.elements(&value)
    }

    pub(crate) fn elements(&mut self, value: &Value) -> Outcome<Vec<Elem>> {
        let Some((guard, members)) = &value.set else {
            return Err("enumeration of a non-set or an infinite set".to_owned());
        };
        self.require(guard);
        let mut out = Vec::new();
        for (at, elem) in members.iter().enumerate() {
            let mut present = self.script.and(guard, &elem.guard);
            for earlier in &members[..at] {
                if let (Some(a), Some(b)) = (&elem.datum, &earlier.datum)
                    && datums_comparable(a, b)
                {
                    continue;
                }
                let both = self.script.and(&present, &earlier.guard);
                self.compared(&elem.value, &earlier.value, &both);
                let same = self.same(&elem.value, &earlier.value);
                let both = self.script.and(&earlier.guard, &same);
                let not = self.script.not(&both);
                present = self.script.and(&present, &not);
            }
            if Script::known(&present) != Some(false) {
                out.push(Elem {
                    guard: present,
                    ..elem.clone()
                });
            }
        }
        Ok(out)
    }

    fn apply(&mut self, function: &Value, x: &Value) -> Value {
        let entries = self.entries(function);
        let constant = x.datum(&self.script);
        let mut out = Value::default();
        let mut found = Script::truth(false);
        for (key, (present, value)) in entries.iter() {
            let same = if let Some(datum) = &constant
                && datums_comparable(datum, key)
            {
                Script::truth(datum == key)
            } else {
                let at = Value::constant(&mut self.script, key);
                self.compared(x, &at, present);
                self.same(x, &at)
            };
            let here = self.script.and(&same, present);
            found = self.script.or(&found, &here);
            if Script::known(&here) != Some(false) {
                out = self.ite(&here, value, &out);
            }
        }
        self.require(&found);
        out
    }

    fn length(&mut self, entries: &Entries) -> Outcome<Name> {
        let zero = self.script.int(&BigInt::from(0));
        let one = self.script.int(&BigInt::from(1));
        let mut length = zero.clone();
        for (present, _) in entries.values() {
            let add = self.script.ite_int(present, &one, &zero);
            length = self.script.arith(ArithOp::Add, &[length, add])?;
        }
        let range = (0..=entries.len()).map(BigInt::from).collect();
        self.ranges.insert(length.clone(), range);
        Ok(length)
    }

    fn sequence(&mut self, op: SeqOp, args: &[TermId]) -> Outcome<Value> {
        let (Some(&first), rest) = (args.first(), args.get(1..).unwrap_or_default()) else {
            return Err("a sequence operator without arguments".to_owned());
        };
        let sequence = self.eval(first)?;
        let entries = self.entries(&sequence);
        let key = |at: usize| Datum::Int(BigInt::from(at));
        let present = |at: usize| {
            entries
                .get(&key(at))
                .map_or_else(|| Script::truth(false), |e| e.0.clone())
        };
        // A sequence's domain is 1..n.
        let mut positions = 0;
        for at in 1..=entries.len() {
            if at > 1 {
                let before = self.script.not(&present(at - 1));
                let gap = self.script.and(&before, &present(at));
                let no_gap = self.script.not(&gap);
                self.require(&no_gap);
            }
            positions += usize::from(entries.contains_key(&key(at)));
        }
        if positions != entries.len() {
            return Err("a sequence operator on a function that is not a sequence".to_owned());
        }
        Ok(match op {
            SeqOp::Len => Value::int(self.length(&entries)?),
            SeqOp::Head => {
                self.require(&present(1));
                entries
                    .get(&key(1))
                    .map_or_else(Value::default, |e| (*e.1).clone())
            }
            SeqOp::Tail => {
                self.require(&present(1));
                Value::fun(
                    (2..=entries.len())
                        .filter_map(|at| entries.get(&key(at)).map(|e| (key(at - 1), e.clone())))
                        .collect(),
                )
            }
            SeqOp::Append => {
                let &[item] = rest else {
                    return Err("Append without an element".to_owned());
                };
                let item = Rc::new(self.eval(item)?);
                let mut out = Entries::new();
                for at in 1..=entries.len() + 1 {
                    let before = if at == 1 {
                        Script::truth(true)
                    } else {
                        present(at - 1)
                    };
                    let is = present(at);
                    let free = self.script.not(&is);
                    let here = self.script.and(&before, &free);
                    let holds = self.script.or(&is, &here);
                    if Script::known(&holds) == Some(false) {
                        continue;
                    }
                    let value = match entries.get(&key(at)) {
                        Some(old) => Rc::new(self.ite(&here, &item, &old.1)),
                        None => item.clone(),
                    };
                    out.insert(key(at), (holds, value));
                }
                Value::fun(out)
            }
            SeqOp::Concat | SeqOp::SubSeq | SeqOp::SelectSeq => {
                return Err(format!("the sequence operator {op:?}"));
            }
        })
    }

    fn record<'t>(&mut self, fields: impl Iterator<Item = (Datum, &'t TermId)>) -> Outcome<Value> {
        let mut entries = Entries::new();
        for (key, term) in fields {
            let value = self.eval(*term)?;
            entries.insert(key, (Script::truth(true), Rc::new(value)));
        }
        Ok(Value::fun(entries))
    }

    #[allow(clippy::too_many_lines, reason = "one arm per term")]
    pub(crate) fn eval(&mut self, id: TermId) -> Outcome<Value> {
        let term = self.term(id)?;
        Ok(match term {
            Term::Const(datum) => Value::constant(&mut self.script, datum),
            Term::Read {
                var,
                frame: Frame::Current,
            } => usize::try_from(var.0)
                .ok()
                .and_then(|at| self.state.get(at))
                .map(|value| (**value).clone())
                .ok_or("a read of a variable without a value")?,
            Term::Read { .. } => return Err("a next-state read".to_owned()),
            Term::Bound(bind) => self
                .binds
                .get(bind)
                .map(|value| (**value).clone())
                .ok_or("an unbound name")?,
            Term::Infinite(set) => return Err(format!("the infinite set {set:?} as a value")),
            Term::Not(a) => {
                let a = self.truth(*a)?;
                Value::boolean(self.script.not(&a))
            }
            Term::And(items) => Value::boolean(self.junction(items, true)?),
            Term::Or(items) => Value::boolean(self.junction(items, false)?),
            Term::Ite(c, x, y) => {
                let c = self.truth(*c)?;
                match Script::known(&c) {
                    Some(true) => self.eval(*x)?,
                    Some(false) => self.eval(*y)?,
                    None => {
                        let x = self.under(&c, |e| e.eval(*x))?;
                        let not = self.script.not(&c);
                        let y = self.under(&not, |e| e.eval(*y))?;
                        self.ite(&c, &x, &y)
                    }
                }
            }
            Term::Eq(x, y) => {
                let x = self.eval(*x)?;
                let y = self.eval(*y)?;
                Value::boolean(self.equal(&x, &y))
            }
            Term::Arith(op, args) => {
                let mut terms = Vec::new();
                for arg in args {
                    let value = self.eval(*arg)?;
                    terms.push(self.integer(&value));
                }
                if let (ArithOp::Div | ArithOp::Mod, Some(divisor)) = (op, terms.get(1)) {
                    // TLC divides by a negative number but takes no remainder.
                    let zero = self.script.int(&BigInt::from(0));
                    let allowed = if *op == ArithOp::Div {
                        let is_zero = self.script.compare(None, divisor, &zero);
                        self.script.not(&is_zero)
                    } else {
                        self.script.compare(Some(CmpOp::Gt), divisor, &zero)
                    };
                    self.require(&allowed);
                }
                let out = self.script.arith(*op, &terms)?;
                self.combine_ranges(*op, &terms, &out);
                Value::int(out)
            }
            Term::Compare(op, x, y) => {
                let x = self.eval(*x)?;
                let x = self.integer(&x);
                let y = self.eval(*y)?;
                let y = self.integer(&y);
                Value::boolean(self.script.compare(Some(*op), &x, &y))
            }
            Term::SmallerInteger(x, y) => {
                let (x, y) = (self.eval(*x)?, self.eval(*y)?);
                let smaller = match (&x.int, &y.int) {
                    (Some((a, x)), Some((b, y))) => {
                        let both = self.script.and(a, b);
                        let less = self.script.compare(Some(CmpOp::Lt), x, y);
                        self.script.and(&both, &less)
                    }
                    _ => Script::truth(false),
                };
                Value::boolean(smaller)
            }
            Term::Tuple(items) => self.record(
                items
                    .iter()
                    .zip(1_u64..)
                    .map(|(term, at)| (Datum::Int(BigInt::from(at)), term)),
            )?,
            Term::Record(fields) => self.record(
                fields
                    .iter()
                    .map(|(name, term)| (Datum::Str(name.clone()), term)),
            )?,
            Term::Field(record, name) => {
                let record = self.eval(*record)?;
                let entries = self.entries(&record);
                if let Some((present, value)) = entries.get(&Datum::Str(name.clone())) {
                    self.require(present);
                    (**value).clone()
                } else {
                    self.require("false");
                    Value::default()
                }
            }
            Term::Lambda { bind, domain, body } => {
                let mut entries = Entries::new();
                for elem in self.members(*domain)? {
                    let key = elem.datum.ok_or("a symbolic function domain")?;
                    let present = elem.guard.clone();
                    let value = self.under(&present, |e| {
                        e.with(*bind, elem.value.clone(), |e| e.eval(*body))
                    })?;
                    entries.insert(key, (elem.guard, Rc::new(value)));
                }
                Value::fun(entries)
            }
            Term::Apply(function, x) => {
                let function = self.eval(*function)?;
                let x = self.eval(*x)?;
                self.apply(&function, &x)
            }
            Term::Except(function, key, x) => self.except(*function, *key, *x)?,
            Term::Domain(function) => {
                let function = self.eval(*function)?;
                let entries = self.entries(&function);
                let mut elems = Vec::new();
                for (key, (present, _)) in entries.iter() {
                    let value = Rc::new(Value::constant(&mut self.script, key));
                    self.push(
                        &mut elems,
                        Elem {
                            guard: present.clone(),
                            value,
                            datum: Some(key.clone()),
                        },
                    );
                }
                Value::set(elems)
            }
            Term::Enumerate(items) => {
                let mut elems: Vec<Elem> = Vec::new();
                for (guard, item) in items {
                    let guard = self.truth(*guard)?;
                    let value = self.under(&guard, |e| e.eval(*item))?;
                    let datum = value.datum(&self.script);
                    self.push(
                        &mut elems,
                        Elem {
                            guard,
                            value: Rc::new(value),
                            datum,
                        },
                    );
                }
                Value::set(elems)
            }
            Term::Interval(a, b) => self.interval(*a, *b)?,
            Term::PowerSet(base) => self.powerset(*base)?,
            Term::FunctionSet(domain, range) => self.functions(*domain, *range)?,
            Term::Filter { bind, domain, keep } => {
                let mut elems = Vec::new();
                for elem in self.members(*domain)? {
                    let present = elem.guard.clone();
                    let kept = self.under(&present, |e| {
                        e.with(*bind, elem.value.clone(), |e| e.truth(*keep))
                    })?;
                    let guard = self.script.and(&elem.guard, &kept);
                    self.push(&mut elems, Elem { guard, ..elem });
                }
                Value::set(elems)
            }
            Term::Map { binds, body } | Term::Product { binds, body } => {
                // TLC builds every domain before it binds any.
                for &(_, domain) in binds {
                    self.build(domain)?;
                }
                let mut elems = Vec::new();
                self.map(binds, *body, &Script::truth(true), &mut elems)?;
                let mut value = Value::set(elems);
                if matches!(term, Term::Product { .. }) {
                    let (record, keys): (bool, Vec<_>) = match self.term(*body)? {
                        Term::Record(fields) => (
                            true,
                            fields.iter().map(|(k, _)| Datum::Str(k.clone())).collect(),
                        ),
                        Term::Tuple(items) => (
                            false,
                            (1..=items.len()).map(|i| Datum::Int(i.into())).collect(),
                        ),
                        _ => return Err("a product without a record or tuple".to_owned()),
                    };
                    let mut fields = Vec::new();
                    let mut empty = false;
                    for (key, &(_, domain)) in keys.into_iter().zip(binds) {
                        let component = if empty {
                            None
                        } else {
                            let set = self.eval(domain)?;
                            empty = self.elements(&set)?.is_empty();
                            Some(set)
                        };
                        fields.push((key, component));
                    }
                    value.products.push(Product {
                        guard: Script::truth(true),
                        record,
                        fields: Rc::new(fields),
                    });
                }
                value
            }
            Term::SetOp(op, x, y) => self.set_op(*op, *x, *y)?,
            Term::BigUnion(sets) => {
                let mut elems = Vec::new();
                for outer in self.members(*sets)? {
                    let Some((_, inner)) = &outer.value.set else {
                        return Err("UNION of a non-set".to_owned());
                    };
                    for elem in inner.iter() {
                        let guard = self.script.and(&outer.guard, &elem.guard);
                        self.push(
                            &mut elems,
                            Elem {
                                guard,
                                ..elem.clone()
                            },
                        );
                    }
                }
                Value::set(elems)
            }
            Term::Member(x, set) => {
                let x = self.eval(*x)?;
                Value::boolean(self.member(&x, *set)?)
            }
            Term::Subset(x, set) => {
                self.build(*set)?;
                let mut out = Script::truth(true);
                for elem in self.members(*x)? {
                    let present = elem.guard.clone();
                    let there = self.under(&present, |e| e.member(&elem.value, *set))?;
                    let absent = self.script.not(&elem.guard);
                    let here = self.script.or(&absent, &there);
                    out = self.script.and(&out, &here);
                }
                Value::boolean(out)
            }
            Term::Cardinality(set) => {
                let members = self.members(*set)?;
                let entries: Entries = members
                    .into_iter()
                    .zip(1_u64..)
                    .map(|(elem, at)| (Datum::Int(BigInt::from(at)), (elem.guard, elem.value)))
                    .collect();
                Value::int(self.length(&entries)?)
            }
            Term::Seq(op, args) => self.sequence(*op, args)?,
            Term::Quant {
                kind,
                bind,
                domain,
                body,
            } => {
                let all = *kind == QuantKind::Forall;
                if let Term::Infinite(set @ (Infinite::Nat | Infinite::Int)) = self.term(*domain)? {
                    let holds = self.integer_quantifier(*bind, *set, all, |e| e.truth(*body))?;
                    return Ok(Value::boolean(holds));
                }
                Value::boolean(self.finite_quantifier(*bind, *domain, *body, *kind)?)
            }
            Term::Choose { bind, domain, body } => self.choose(*bind, *domain, *body)?,
            Term::Before(..) => return Err("an ordering of model values".to_owned()),
            Term::Fold { .. } => return Err("a fold".to_owned()),
        })
    }

    fn junction(&mut self, items: &[TermId], and: bool) -> Outcome<Name> {
        let outer = self.path.clone();
        let mut out = Script::truth(and);
        for item in items {
            if Script::known(&out) == Some(!and) {
                break;
            }
            let value = self.truth(*item);
            let value = match value {
                Ok(value) => value,
                Err(error) => {
                    self.path = outer;
                    return Err(error);
                }
            };
            let reached = if and {
                value.clone()
            } else {
                self.script.not(&value)
            };
            self.path = self.script.and(&self.path, &reached);
            out = if and {
                self.script.and(&out, &value)
            } else {
                self.script.or(&out, &value)
            };
        }
        self.path = outer;
        Ok(out)
    }

    fn except(&mut self, function: TermId, key: TermId, x: TermId) -> Outcome<Value> {
        let function = self.eval(function)?;
        let key = self.eval(key)?;
        let entries = self.entries(&function);
        let mut inside = Script::truth(false);
        let mut same_as = Vec::new();
        for (at, (present, _)) in entries.iter() {
            let at = Value::constant(&mut self.script, at);
            // A key that does not compare with the domain is an error.
            let same = self.under(present, |e| Ok(e.equal(&key, &at)))?;
            let here = self.script.and(present, &same);
            inside = self.script.or(&inside, &here);
            same_as.push(same);
        }
        // TLC does not evaluate the value of an update outside the domain.
        if Script::known(&inside) == Some(false) {
            return Ok(Value::fun((*entries).clone()));
        }
        let x = Rc::new(self.under(&inside, |e| e.eval(x))?);
        let mut out = Entries::new();
        for ((at, (present, old)), same) in entries.iter().zip(same_as) {
            let value = match Script::known(&same) {
                Some(true) => x.clone(),
                Some(false) => old.clone(),
                None => Rc::new(self.ite(&same, &x, old)),
            };
            out.insert(at.clone(), (present.clone(), value));
        }
        Ok(Value::fun(out))
    }

    fn interval(&mut self, a: TermId, b: TermId) -> Outcome<Value> {
        let a = self.eval(a)?;
        let a = self.integer(&a);
        let b = self.eval(b)?;
        let b = self.integer(&b);
        let unbounded = || "an interval with an unbounded end".to_owned();
        let low = self
            .range(&a)
            .and_then(|r| r.first().cloned())
            .ok_or_else(unbounded)?;
        let high = self
            .range(&b)
            .and_then(|r| r.last().cloned())
            .ok_or_else(unbounded)?;
        let mut elems = Vec::new();
        let mut at = low;
        while at <= high {
            if elems.len() >= INTERVAL_LIMIT {
                return Err("an interval too large to expand".to_owned());
            }
            let term = self.script.int(&at);
            let above = self.script.compare(Some(CmpOp::Le), &a, &term);
            let below = self.script.compare(Some(CmpOp::Le), &term, &b);
            let guard = self.script.and(&above, &below);
            self.push(
                &mut elems,
                Elem {
                    guard,
                    value: Rc::new(Value::int(term)),
                    datum: Some(Datum::Int(at.clone())),
                },
            );
            at += 1;
        }
        Ok(Value::set(elems))
    }

    fn constant_elem(&mut self, guard: Name, datum: Datum) -> Elem {
        Elem {
            guard,
            value: Rc::new(Value::constant(&mut self.script, &datum)),
            datum: Some(datum),
        }
    }

    fn powerset(&mut self, base: TermId) -> Outcome<Value> {
        let base = self.members(base)?;
        if base.len() > POWERSET_LIMIT {
            return Err("SUBSET of a set too large to expand".to_owned());
        }
        let mut elems = Vec::new();
        for mask in 0_u32..1 << base.len() {
            let mut guard = Script::truth(true);
            let mut members = Vec::new();
            for (at, elem) in base.iter().enumerate() {
                if mask >> at & 1 == 1 {
                    guard = self.script.and(&guard, &elem.guard);
                    members.push(elem.datum.clone().ok_or("SUBSET of symbolic members")?);
                }
            }
            let elem = self.constant_elem(guard, Datum::set(members));
            self.push(&mut elems, elem);
        }
        Ok(Value::set(elems))
    }

    fn functions(&mut self, domain: TermId, range: TermId) -> Outcome<Value> {
        let domain = self.members(domain)?;
        let range = self.members(range)?;
        let mut all: Vec<(Name, Vec<(Datum, Datum)>)> = vec![(Script::truth(true), Vec::new())];
        for key in &domain {
            if Script::known(&key.guard) != Some(true) {
                return Err("a function set over a symbolic domain".to_owned());
            }
            let key = key.datum.clone().ok_or("a symbolic function domain")?;
            let mut next = Vec::new();
            for (guard, pairs) in &all {
                for x in &range {
                    let guard = self.script.and(guard, &x.guard);
                    let mut pairs = pairs.clone();
                    pairs.push((
                        key.clone(),
                        x.datum.clone().ok_or("a function set of symbolic values")?,
                    ));
                    next.push((guard, pairs));
                }
            }
            all = next;
            if all.len() > FUNCTION_LIMIT {
                return Err("a function set too large to expand".to_owned());
            }
        }
        let mut elems = Vec::new();
        for (guard, pairs) in all {
            let datum = Datum::function(pairs).ok_or("a repeated function argument")?;
            let elem = self.constant_elem(guard, datum);
            self.push(&mut elems, elem);
        }
        Ok(Value::set(elems))
    }

    fn map(
        &mut self,
        binds: &[(BindId, TermId)],
        body: TermId,
        guard: &str,
        out: &mut Vec<Elem>,
    ) -> Outcome<()> {
        let Some((&(bind, domain), rest)) = binds.split_first() else {
            let value = self.under(guard, |e| e.eval(body))?;
            let datum = value.datum(&self.script);
            self.push(
                out,
                Elem {
                    guard: guard.to_owned(),
                    value: Rc::new(value),
                    datum,
                },
            );
            return Ok(());
        };
        for elem in self.members(domain)? {
            let guard = self.script.and(guard, &elem.guard);
            self.with(bind, elem.value.clone(), |e| e.map(rest, body, &guard, out))?;
        }
        Ok(())
    }

    fn set_op(&mut self, op: SetOp, x: TermId, y: TermId) -> Outcome<Value> {
        let left = self.eval(x)?;
        let m = self.elements(&left)?;
        let right = self.eval(y)?;
        let n = self.elements(&right)?;
        let mut elems = Vec::new();
        if op == SetOp::Union {
            for elem in m.into_iter().chain(n) {
                self.push(&mut elems, elem);
            }
        } else {
            // TLC filters one operand by membership in the other.
            if self.asks_powerset(y)? {
                self.look_up(x, y)?;
            } else if op == SetOp::Intersect && self.asks_powerset(x)? {
                self.look_up(y, x)?;
            }
            if op == SetOp::Intersect && !left.products.is_empty() {
                for elem in &n {
                    self.under(&elem.guard, |e| e.product_argument(&left, &elem.value))?;
                }
            }
            for elem in m {
                let mut there = self.under(&elem.guard, |e| {
                    e.product_argument(&right, &elem.value)?;
                    Ok(e.holds_member(&n, &elem.value, elem.datum.as_ref()))
                })?;
                if op == SetOp::Difference {
                    there = self.script.not(&there);
                }
                let guard = self.script.and(&elem.guard, &there);
                self.push(&mut elems, Elem { guard, ..elem });
            }
        }
        Ok(Value::set(elems))
    }

    /// `CHOOSE`. Over integers the least witness is chosen; over anything
    /// else the choice order is not modeled, so two witnesses count as an
    /// error.
    fn choose(&mut self, bind: BindId, domain: TermId, body: TermId) -> Outcome<Value> {
        let mut members = self.members(domain)?;
        if members.iter().any(|elem| elem.datum.is_none()) {
            return Err("CHOOSE over symbolic members".to_owned());
        }
        members.sort_by(|a, b| a.datum.cmp(&b.datum));
        let ordered = members
            .iter()
            .all(|elem| matches!(elem.datum, Some(Datum::Int(_))));
        let mut found = Script::truth(false);
        let mut out = Value::default();
        let mut witnesses = Vec::new();
        for elem in members {
            let present = elem.guard.clone();
            let holds = self.under(&present, |e| {
                e.with(bind, elem.value.clone(), |e| e.truth(body))
            })?;
            let witness = self.script.and(&elem.guard, &holds);
            if !ordered {
                let second = self.script.and(&found, &witness);
                let unique = self.script.not(&second);
                self.require(&unique);
            }
            found = self.script.or(&found, &witness);
            witnesses.push((witness, elem.value));
        }
        self.require(&found);
        for (witness, value) in witnesses.into_iter().rev() {
            out = self.ite(&witness, &value, &out);
        }
        Ok(out)
    }
}
