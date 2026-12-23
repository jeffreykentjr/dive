//! Evaluates `Term`s to guarded values over a Boolean and integer algebra.
//! The algebra is all a backend supplies; there is one walk over terms.
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use num_bigint::BigInt;

use crate::datum::Datum;
use crate::term::{ArithOp, BindId, CmpOp, Frame, QuantKind, SeqOp, SetOp, Term, TermId, Terms};

/// What a backend supplies.
pub trait Alg {
    type B: Clone;
    type I: Clone;
    fn truth(&mut self, v: bool) -> Self::B;
    fn known(&self, b: &Self::B) -> Option<bool>;
    fn not(&mut self, a: &Self::B) -> Self::B;
    fn and(&mut self, a: &Self::B, b: &Self::B) -> Self::B;
    fn or(&mut self, a: &Self::B, b: &Self::B) -> Self::B;
    fn int(&mut self, v: &BigInt) -> Self::I;
    fn arith(&mut self, op: ArithOp, a: &[Self::I]) -> Self::I;
    fn compare(&mut self, op: Option<CmpOp>, a: &Self::I, b: &Self::I) -> Self::B;
    fn ite_int(&mut self, c: &Self::B, a: &Self::I, b: &Self::I) -> Self::I;
    /// The values `a` can take, when the algebra knows them.
    fn int_values(&mut self, a: &Self::I) -> Option<Vec<BigInt>>;
}

/// A value: one guarded alternative per kind.
pub struct V<A: Alg> {
    pub boolean: Option<(A::B, A::B)>,
    pub int: Option<(A::B, A::I)>,
    /// Strings and model values.
    pub atoms: BTreeMap<Datum, A::B>,
    /// Functions, records, tuples and sequences.
    pub fun: Option<(A::B, BTreeMap<Datum, (A::B, Rc<V<A>>)>)>,
    pub set: Option<(A::B, Rc<Vec<Elem<A>>>)>,
    /// `Nat`.
    pub naturals: bool,
}

pub struct Elem<A: Alg> {
    pub g: A::B,
    pub v: Rc<V<A>>,
    pub d: Option<Datum>,
}

impl<A: Alg> Clone for Elem<A> {
    fn clone(&self) -> Self {
        Self { g: self.g.clone(), v: self.v.clone(), d: self.d.clone() }
    }
}

impl<A: Alg> Clone for V<A> {
    fn clone(&self) -> Self {
        Self {
            boolean: self.boolean.clone(),
            int: self.int.clone(),
            atoms: self.atoms.clone(),
            fun: self.fun.clone(),
            set: self.set.clone(),
            naturals: self.naturals,
        }
    }
}

impl<A: Alg> V<A> {
    pub fn none() -> Self {
        Self { boolean: None, int: None, atoms: BTreeMap::new(), fun: None, set: None, naturals: false }
    }
}

pub type R<T> = Result<T, String>;

pub struct Ground<'a, A: Alg> {
    pub a: &'a mut A,
    pub terms: &'a Terms,
    pub current: &'a [Rc<V<A>>],
    pub binds: BTreeMap<BindId, Rc<V<A>>>,
}

impl<A: Alg> Ground<'_, A> {
    pub fn and_all(&mut self, items: &[A::B]) -> A::B {
        let mut out = self.a.truth(true);
        for i in items {
            out = self.a.and(&out, i);
        }
        out
    }

    pub fn from_datum(&mut self, d: &Datum) -> V<A> {
        let t = self.a.truth(true);
        let mut v = V::none();
        match d {
            Datum::Bool(b) => v.boolean = Some((t, self.a.truth(*b))),
            Datum::Int(i) => v.int = Some((t, self.a.int(i))),
            Datum::Str(_) | Datum::Model(_) => {
                v.atoms.insert(d.clone(), t);
            }
            Datum::Tuple(items) => {
                let m = items
                    .iter()
                    .enumerate()
                    .map(|(i, x)| (Datum::Int(BigInt::from(i + 1)), (t.clone(), Rc::new(self.from_datum(x)))))
                    .collect();
                v.fun = Some((t, m));
            }
            Datum::Record(fields) => {
                let m = fields
                    .iter()
                    .map(|(k, x)| (Datum::Str(k.clone()), (t.clone(), Rc::new(self.from_datum(x)))))
                    .collect();
                v.fun = Some((t, m));
            }
            Datum::Function(pairs) => {
                let m = pairs.iter().map(|(k, x)| (k.clone(), (t.clone(), Rc::new(self.from_datum(x))))).collect();
                v.fun = Some((t, m));
            }
            Datum::Set(items) => {
                let e = items
                    .iter()
                    .map(|x| Elem { g: t.clone(), v: Rc::new(self.from_datum(x)), d: Some(x.clone()) })
                    .collect();
                v.set = Some((t, Rc::new(e)));
            }
        }
        v
    }

    /// The value, when it does not depend on anything.
    pub fn constant(&mut self, v: &V<A>) -> Option<Datum> {
        let mut out = None;
        let mut kinds = 0;
        if let Some((g, b)) = &v.boolean {
            if self.a.known(g) != Some(false) {
                out = Some(Datum::Bool(self.a.known(b)?));
                kinds += u8::from(self.a.known(g)?);
            }
        }
        if let Some((g, i)) = &v.int {
            if self.a.known(g) != Some(false) {
                let all = self.a.int_values(i)?;
                let [x] = &all[..] else { return None };
                out = Some(Datum::Int(x.clone()));
                kinds += u8::from(self.a.known(g)?);
            }
        }
        for (d, g) in &v.atoms {
            if self.a.known(g)? {
                out = Some(d.clone());
                kinds += 1;
            }
        }
        if let Some((g, m)) = &v.fun {
            if self.a.known(g)? {
                let mut pairs = Vec::new();
                for (k, (p, x)) in m {
                    if self.a.known(p)? {
                        pairs.push((k.clone(), self.constant(x)?));
                    }
                }
                out = Datum::function(pairs);
                kinds += 1;
            }
        }
        if let Some((g, e)) = &v.set {
            if self.a.known(g)? {
                let mut items = Vec::new();
                for x in e.iter() {
                    if self.a.known(&x.g)? {
                        items.push(self.constant(&x.v)?);
                    }
                }
                out = Some(Datum::set(items));
                kinds += 1;
            }
        }
        if kinds == 1 { out } else { None }
    }

    pub fn boolean(&mut self, b: A::B) -> V<A> {
        let mut v = V::none();
        v.boolean = Some((self.a.truth(true), b));
        v
    }

    fn integer(&mut self, i: A::I) -> V<A> {
        let mut v = V::none();
        v.int = Some((self.a.truth(true), i));
        v
    }

    fn set_of(&mut self, elems: Vec<Elem<A>>) -> V<A> {
        let mut v = V::none();
        v.set = Some((self.a.truth(true), Rc::new(elems)));
        v
    }

    fn push(&mut self, out: &mut Vec<Elem<A>>, e: Elem<A>) {
        if self.a.known(&e.g) == Some(false) {
            return;
        }
        if e.d.is_some() {
            if let Some(old) = out.iter_mut().find(|o| o.d == e.d) {
                old.g = self.a.or(&old.g, &e.g);
                return;
            }
        }
        out.push(e);
    }

    pub fn truth_of(&mut self, v: &V<A>) -> R<A::B> {
        match &v.boolean {
            Some((g, b)) => Ok(self.a.and(g, b)),
            None => Ok(self.a.truth(false)),
        }
    }

    pub fn eval_bool(&mut self, t: TermId) -> R<A::B> {
        let v = self.eval(t)?;
        self.truth_of(&v)
    }

    pub fn eq(&mut self, x: &V<A>, y: &V<A>) -> R<A::B> {
        let mut out = self.a.truth(false);
        if let (Some((g, a)), Some((h, b))) = (&x.boolean, &y.boolean) {
            let both = self.a.and(a, b);
            let na = self.a.not(a);
            let nb = self.a.not(b);
            let neither = self.a.and(&na, &nb);
            let same = self.a.or(&both, &neither);
            let gg = self.a.and(g, h);
            let c = self.a.and(&gg, &same);
            out = self.a.or(&out, &c);
        }
        if let (Some((g, a)), Some((h, b))) = (&x.int, &y.int) {
            let same = self.a.compare(None, a, b);
            let gg = self.a.and(g, h);
            let c = self.a.and(&gg, &same);
            out = self.a.or(&out, &c);
        }
        for (d, g) in &x.atoms {
            if let Some(h) = y.atoms.get(d) {
                let c = self.a.and(g, h);
                out = self.a.or(&out, &c);
            }
        }
        if let (Some((g, m)), Some((h, n))) = (&x.fun, &y.fun) {
            let mut all = self.a.and(g, h);
            let keys: BTreeSet<&Datum> = m.keys().chain(n.keys()).collect();
            for k in keys {
                if self.a.known(&all) == Some(false) {
                    break;
                }
                let c = match (m.get(k), n.get(k)) {
                    (Some((p, a)), Some((q, b))) => {
                        let same = self.eq(a, b)?;
                        let both = self.a.and(p, q);
                        let both = self.a.and(&both, &same);
                        let np = self.a.not(p);
                        let nq = self.a.not(q);
                        let neither = self.a.and(&np, &nq);
                        self.a.or(&both, &neither)
                    }
                    (Some((p, _)), None) | (None, Some((p, _))) => self.a.not(p),
                    (None, None) => self.a.truth(true),
                };
                all = self.a.and(&all, &c);
            }
            out = self.a.or(&out, &all);
        }
        if let (Some((g, m)), Some((h, n))) = (&x.set, &y.set) {
            let l = self.subset(m, n)?;
            let r = self.subset(n, m)?;
            let gg = self.a.and(g, h);
            let c = self.a.and(&l, &r);
            let c = self.a.and(&gg, &c);
            out = self.a.or(&out, &c);
        }
        Ok(out)
    }

    fn has(&mut self, set: &[Elem<A>], x: &V<A>, d: Option<&Datum>) -> R<A::B> {
        let mut out = self.a.truth(false);
        for e in set {
            let same = match (d, e.d.as_ref()) {
                (Some(a), Some(b)) => self.a.truth(a == b),
                _ => self.eq(x, &e.v)?,
            };
            let c = self.a.and(&e.g, &same);
            out = self.a.or(&out, &c);
        }
        Ok(out)
    }

    fn subset(&mut self, m: &[Elem<A>], n: &[Elem<A>]) -> R<A::B> {
        let mut out = self.a.truth(true);
        for e in m {
            let there = self.has(n, &e.v, e.d.as_ref())?;
            let ng = self.a.not(&e.g);
            let c = self.a.or(&ng, &there);
            out = self.a.and(&out, &c);
        }
        Ok(out)
    }

    /// `x \in s`, structurally where `s` is a large set.
    fn member(&mut self, x: &V<A>, s: TermId) -> R<A::B> {
        let terms = self.terms;
        Ok(match terms.get(s).ok_or("term")? {
            Term::Naturals => match &x.int {
                Some((g, i)) => {
                    let zero = self.a.int(&BigInt::from(0));
                    let c = self.a.compare(Some(CmpOp::Ge), i, &zero);
                    self.a.and(g, &c)
                }
                None => self.a.truth(false),
            },
            Term::PowerSet(base) => {
                let base = self.eval(*base)?;
                let (g, m) = x.set.clone().ok_or("membership of a non-set in SUBSET")?;
                let (h, n) = base.set.ok_or("SUBSET of a non-set")?;
                let c = self.subset(&m, &n)?;
                let gg = self.a.and(&g, &h);
                self.a.and(&gg, &c)
            }
            Term::FunctionSet(d, r) => {
                let dom = self.eval(*d)?;
                let (_, keys) = dom.set.ok_or("domain of a function set")?;
                let Some((g, m)) = &x.fun else { return Ok(self.a.truth(false)) };
                let mut all = g.clone();
                for (k, (p, v)) in m {
                    let kv = self.from_datum(k);
                    let inside = self.has(&keys, &kv, Some(k))?;
                    let range = self.member(v, *r)?;
                    let present = self.a.and(&inside, &range);
                    let np = self.a.not(p);
                    let ni = self.a.not(&inside);
                    let absent = self.a.and(&np, &ni);
                    let yes = self.a.and(p, &present);
                    let c = self.a.or(&yes, &absent);
                    all = self.a.and(&all, &c);
                }
                for e in keys.iter() {
                    let d = e.d.clone().ok_or("symbolic function domain")?;
                    if !m.contains_key(&d) {
                        let n = self.a.not(&e.g);
                        all = self.a.and(&all, &n);
                    }
                }
                all
            }
            _ => {
                let set = self.eval(s)?;
                let mut out = self.a.truth(false);
                if let Some((g, m)) = &set.set {
                    let d = self.constant(x);
                    let c = self.has(m, x, d.as_ref())?;
                    out = self.a.and(g, &c);
                }
                if set.naturals {
                    return Err("Nat as a value".into());
                }
                out
            }
        })
    }

    pub fn ite(&mut self, c: &A::B, x: &V<A>, y: &V<A>) -> V<A> {
        match self.a.known(c) {
            Some(true) => return x.clone(),
            Some(false) => return y.clone(),
            None => {}
        }
        let nc = self.a.not(c);
        let guard = |s: &mut Self, a: Option<&A::B>, b: Option<&A::B>| {
            let f = s.a.truth(false);
            let l = s.a.and(c, a.unwrap_or(&f));
            let r = s.a.and(&nc, b.unwrap_or(&f));
            s.a.or(&l, &r)
        };
        let mut out = V::none();
        if x.boolean.is_some() || y.boolean.is_some() {
            let g = guard(self, x.boolean.as_ref().map(|p| &p.0), y.boolean.as_ref().map(|p| &p.0));
            let v = guard(self, x.boolean.as_ref().map(|p| &p.1), y.boolean.as_ref().map(|p| &p.1));
            out.boolean = Some((g, v));
        }
        if x.int.is_some() || y.int.is_some() {
            let g = guard(self, x.int.as_ref().map(|p| &p.0), y.int.as_ref().map(|p| &p.0));
            let v = match (&x.int, &y.int) {
                (Some((_, a)), Some((_, b))) => self.a.ite_int(c, a, b),
                (Some((_, a)), None) => a.clone(),
                (None, Some((_, b))) => b.clone(),
                (None, None) => unreachable!(),
            };
            out.int = Some((g, v));
        }
        let atoms: BTreeSet<&Datum> = x.atoms.keys().chain(y.atoms.keys()).collect();
        for d in atoms {
            let g = guard(self, x.atoms.get(d), y.atoms.get(d));
            out.atoms.insert(d.clone(), g);
        }
        if x.fun.is_some() || y.fun.is_some() {
            let g = guard(self, x.fun.as_ref().map(|p| &p.0), y.fun.as_ref().map(|p| &p.0));
            let empty = BTreeMap::new();
            let m = x.fun.as_ref().map_or(&empty, |p| &p.1);
            let n = y.fun.as_ref().map_or(&empty, |p| &p.1);
            let keys: BTreeSet<&Datum> = m.keys().chain(n.keys()).collect();
            let mut map = BTreeMap::new();
            for k in keys {
                let p = guard(self, m.get(k).map(|e| &e.0), n.get(k).map(|e| &e.0));
                let v = match (m.get(k), n.get(k)) {
                    (Some((_, a)), Some((_, b))) => Rc::new(self.ite(c, a, b)),
                    (Some((_, a)), None) => a.clone(),
                    (None, Some((_, b))) => b.clone(),
                    (None, None) => unreachable!(),
                };
                map.insert(k.clone(), (p, v));
            }
            out.fun = Some((g, map));
        }
        if x.set.is_some() || y.set.is_some() {
            let g = guard(self, x.set.as_ref().map(|p| &p.0), y.set.as_ref().map(|p| &p.0));
            let mut elems = Vec::new();
            for (side, set) in [(c.clone(), &x.set), (nc.clone(), &y.set)] {
                if let Some((_, m)) = set {
                    for e in m.iter() {
                        let gg = self.a.and(&side, &e.g);
                        self.push(&mut elems, Elem { g: gg, v: e.v.clone(), d: e.d.clone() });
                    }
                }
            }
            out.set = Some((g, Rc::new(elems)));
        }
        out
    }

    /// The members of a set term, each with its guard, without repeats.
    pub fn members(&mut self, t: TermId) -> R<Vec<Elem<A>>> {
        let v = self.eval(t)?;
        let (g, m) = v.set.ok_or("enumeration of a non-set or infinite set")?;
        let mut out: Vec<Elem<A>> = Vec::new();
        for (i, e) in m.iter().enumerate() {
            let mut gg = self.a.and(&g, &e.g);
            for earlier in &m[..i] {
                if e.d.is_some() && earlier.d.is_some() {
                    continue;
                }
                let same = self.eq(&e.v, &earlier.v)?;
                let both = self.a.and(&earlier.g, &same);
                let n = self.a.not(&both);
                gg = self.a.and(&gg, &n);
            }
            if self.a.known(&gg) != Some(false) {
                out.push(Elem { g: gg, v: e.v.clone(), d: e.d.clone() });
            }
        }
        Ok(out)
    }

    fn with<T>(&mut self, bind: BindId, v: Rc<V<A>>, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let old = self.binds.insert(bind, v);
        let out = f(self);
        match old {
            Some(o) => self.binds.insert(bind, o),
            None => self.binds.remove(&bind),
        };
        out
    }

    fn apply(&mut self, f: &V<A>, x: &V<A>) -> R<V<A>> {
        let Some((_, m)) = &f.fun else { return Ok(V::none()) };
        let mut out = V::none();
        let constant = self.constant(x);
        for (k, (_, v)) in m {
            let same = match &constant {
                Some(d) => self.a.truth(d == k),
                None => {
                    let kv = self.from_datum(k);
                    self.eq(x, &kv)?
                }
            };
            if self.a.known(&same) != Some(false) {
                out = self.ite(&same, v, &out);
            }
        }
        Ok(out)
    }

    fn len(&mut self, s: &V<A>) -> A::I {
        let zero = self.a.int(&BigInt::from(0));
        let one = self.a.int(&BigInt::from(1));
        let mut n = zero.clone();
        if let Some((_, m)) = &s.fun {
            for (_, (p, _)) in m {
                let add = self.a.ite_int(p, &one, &zero);
                n = self.a.arith(ArithOp::Add, &[n, add]);
            }
        }
        n
    }

    fn sequence(&mut self, op: SeqOp, args: &[TermId]) -> R<V<A>> {
        let s = self.eval(args[0])?;
        let entries: BTreeMap<Datum, (A::B, Rc<V<A>>)> = s.fun.as_ref().map(|p| p.1.clone()).unwrap_or_default();
        let key = |i: usize| Datum::Int(BigInt::from(i));
        let seq = |g: &mut Self, m: BTreeMap<Datum, (A::B, Rc<V<A>>)>| {
            let mut v = V::none();
            v.fun = Some((g.a.truth(true), m));
            v
        };
        Ok(match op {
            SeqOp::Len => {
                let n = self.len(&s);
                self.integer(n)
            }
            SeqOp::Head => entries.get(&key(1)).map_or_else(V::none, |e| (*e.1).clone()),
            SeqOp::Tail => {
                let mut m = BTreeMap::new();
                for i in 1..entries.len() {
                    if let Some(e) = entries.get(&key(i + 1)) {
                        m.insert(key(i), e.clone());
                    }
                }
                seq(self, m)
            }
            SeqOp::Append => {
                let x = Rc::new(self.eval(args[1])?);
                let mut m = BTreeMap::new();
                for i in 1..=entries.len() + 1 {
                    let was = if i == 1 { self.a.truth(true) } else {
                        entries.get(&key(i - 1)).map_or_else(|| self.a.truth(false), |e| e.0.clone())
                    };
                    let is = entries.get(&key(i)).map_or_else(|| self.a.truth(false), |e| e.0.clone());
                    let not_is = self.a.not(&is);
                    let here = self.a.and(&was, &not_is);
                    let present = self.a.or(&is, &here);
                    if self.a.known(&present) == Some(false) {
                        continue;
                    }
                    let v = match entries.get(&key(i)) {
                        Some(e) => Rc::new(self.ite(&here, &x, &e.1)),
                        None => x.clone(),
                    };
                    m.insert(key(i), (present, v));
                }
                seq(self, m)
            }
            _ => return Err("sequence operator".into()),
        })
    }

    pub fn eval(&mut self, t: TermId) -> R<V<A>> {
        let terms = self.terms;
        let term = terms.get(t).ok_or("term")?;
        Ok(match term {
            Term::Const(d) => self.from_datum(d),
            Term::Read { var, frame: Frame::Current } => (*self.current[var.0 as usize]).clone(),
            Term::Read { .. } => return Err("next-state read".into()),
            Term::Bound(b) => (**self.binds.get(b).ok_or("unbound")?).clone(),
            Term::Naturals => {
                let mut v = V::none();
                v.naturals = true;
                v
            }
            Term::Not(a) => {
                let a = self.eval_bool(*a)?;
                let n = self.a.not(&a);
                self.boolean(n)
            }
            Term::And(items) | Term::Or(items) => {
                let and = matches!(term, Term::And(_));
                let mut out = self.a.truth(and);
                for i in items {
                    if self.a.known(&out) == Some(!and) {
                        break;
                    }
                    let v = self.eval_bool(*i)?;
                    out = if and { self.a.and(&out, &v) } else { self.a.or(&out, &v) };
                }
                self.boolean(out)
            }
            Term::Ite(c, x, y) => {
                let c = self.eval_bool(*c)?;
                match self.a.known(&c) {
                    Some(true) => self.eval(*x)?,
                    Some(false) => self.eval(*y)?,
                    None => {
                        let x = self.eval(*x)?;
                        let y = self.eval(*y)?;
                        self.ite(&c, &x, &y)
                    }
                }
            }
            Term::Eq(x, y) => {
                let x = self.eval(*x)?;
                let y = self.eval(*y)?;
                let e = self.eq(&x, &y)?;
                self.boolean(e)
            }
            Term::Arith(op, args) => {
                let mut ints = Vec::new();
                let mut g = self.a.truth(true);
                for a in args {
                    let (h, i) = self.eval(*a)?.int.ok_or("arithmetic on a non-integer")?;
                    g = self.a.and(&g, &h);
                    ints.push(i);
                }
                let i = self.a.arith(*op, &ints);
                let mut v = V::none();
                v.int = Some((g, i));
                v
            }
            Term::Compare(op, x, y) => {
                let x = self.eval(*x)?.int;
                let y = self.eval(*y)?.int;
                let b = match (x, y) {
                    (Some((g, a)), Some((h, b))) => {
                        let c = self.a.compare(Some(*op), &a, &b);
                        let gg = self.a.and(&g, &h);
                        self.a.and(&gg, &c)
                    }
                    _ => self.a.truth(false),
                };
                self.boolean(b)
            }
            Term::Tuple(items) => {
                let yes = self.a.truth(true);
                let mut m = BTreeMap::new();
                for (i, x) in items.iter().enumerate() {
                    m.insert(Datum::Int(BigInt::from(i + 1)), (yes.clone(), Rc::new(self.eval(*x)?)));
                }
                let mut v = V::none();
                v.fun = Some((yes, m));
                v
            }
            Term::Record(fields) => {
                let yes = self.a.truth(true);
                let mut m = BTreeMap::new();
                for (k, x) in fields {
                    m.insert(Datum::Str(k.clone()), (yes.clone(), Rc::new(self.eval(*x)?)));
                }
                let mut v = V::none();
                v.fun = Some((yes, m));
                v
            }
            Term::Field(r, name) => {
                let r = self.eval(*r)?;
                r.fun
                    .as_ref()
                    .and_then(|(_, m)| m.get(&Datum::Str(name.clone())))
                    .map_or_else(V::none, |e| (*e.1).clone())
            }
            Term::Lambda { bind, domain, body } => {
                let dom = self.members(*domain)?;
                let mut m = BTreeMap::new();
                for e in dom {
                    let d = e.d.clone().ok_or("symbolic function domain")?;
                    let v = self.with(*bind, e.v.clone(), |s| s.eval(*body))?;
                    m.insert(d, (e.g.clone(), Rc::new(v)));
                }
                let mut v = V::none();
                v.fun = Some((self.a.truth(true), m));
                v
            }
            Term::Apply(f, x) => {
                let f = self.eval(*f)?;
                let x = self.eval(*x)?;
                self.apply(&f, &x)?
            }
            Term::Except(f, k, x) => {
                let f = self.eval(*f)?;
                let k = self.eval(*k)?;
                let x = Rc::new(self.eval(*x)?);
                let Some((g, m)) = &f.fun else { return Ok(V::none()) };
                let constant = self.constant(&k);
                let mut out = BTreeMap::new();
                for (key, (p, old)) in m {
                    let same = match &constant {
                        Some(d) => self.a.truth(d == key),
                        None => {
                            let kv = self.from_datum(key);
                            self.eq(&k, &kv)?
                        }
                    };
                    let v = match self.a.known(&same) {
                        Some(true) => x.clone(),
                        Some(false) => old.clone(),
                        None => Rc::new(self.ite(&same, &x, old)),
                    };
                    out.insert(key.clone(), (p.clone(), v));
                }
                let mut v = V::none();
                v.fun = Some((g.clone(), out));
                v
            }
            Term::Domain(f) => {
                let f = self.eval(*f)?;
                let mut elems = Vec::new();
                if let Some((_, m)) = &f.fun {
                    for (k, (p, _)) in m {
                        let kv = Rc::new(self.from_datum(k));
                        self.push(&mut elems, Elem { g: p.clone(), v: kv, d: Some(k.clone()) });
                    }
                }
                self.set_of(elems)
            }
            Term::Enumerate(items) => {
                let mut elems = Vec::new();
                for (g, x) in items {
                    let g = self.eval_bool(*g)?;
                    let v = self.eval(*x)?;
                    let d = self.constant(&v);
                    self.push(&mut elems, Elem { g, v: Rc::new(v), d });
                }
                self.set_of(elems)
            }
            Term::Interval(a, b) => {
                let (_, a) = self.eval(*a)?.int.ok_or("interval end")?;
                let (_, b) = self.eval(*b)?.int.ok_or("interval end")?;
                let lows = self.a.int_values(&a).ok_or("interval with an unbounded end")?;
                let highs = self.a.int_values(&b).ok_or("interval with an unbounded end")?;
                let mut elems = Vec::new();
                if let (Some(low), Some(high)) = (lows.iter().min(), highs.iter().max()) {
                    let mut i = low.clone();
                    while i <= *high {
                        let x = self.a.int(&i);
                        let l = self.a.compare(Some(CmpOp::Le), &a, &x);
                        let h = self.a.compare(Some(CmpOp::Le), &x, &b);
                        let g = self.a.and(&l, &h);
                        let d = Datum::Int(i.clone());
                        let v = Rc::new(self.from_datum(&d));
                        self.push(&mut elems, Elem { g, v, d: Some(d) });
                        i += 1;
                    }
                }
                self.set_of(elems)
            }
            Term::PowerSet(s) => {
                let base = self.members(*s)?;
                if base.len() > 12 {
                    return Err("powerset too large to expand".into());
                }
                let mut elems = Vec::new();
                for mask in 0_u32..1 << base.len() {
                    let mut g = self.a.truth(true);
                    let mut ds = Vec::new();
                    for (i, e) in base.iter().enumerate() {
                        if mask >> i & 1 == 1 {
                            g = self.a.and(&g, &e.g);
                            ds.push(e.d.clone().ok_or("symbolic powerset member")?);
                        }
                    }
                    let d = Datum::set(ds);
                    let v = Rc::new(self.from_datum(&d));
                    self.push(&mut elems, Elem { g, v, d: Some(d) });
                }
                self.set_of(elems)
            }
            Term::FunctionSet(d, r) => {
                let dom = self.members(*d)?;
                let range = self.members(*r)?;
                type Partial<A> = (<A as Alg>::B, Vec<(Datum, Datum)>);
                let mut all: Vec<Partial<A>> = vec![(self.a.truth(true), Vec::new())];
                for key in &dom {
                    let k = key.d.clone().ok_or("symbolic function domain")?;
                    let mut next = Vec::new();
                    for (g, pairs) in &all {
                        for x in &range {
                            let gg = self.a.and(g, &x.g);
                            let mut pairs = pairs.clone();
                            pairs.push((k.clone(), x.d.clone().ok_or("symbolic range")?));
                            next.push((gg, pairs));
                        }
                    }
                    all = next;
                    if all.len() > 4096 {
                        return Err("function set too large to expand".into());
                    }
                }
                let mut elems = Vec::new();
                for (g, pairs) in all {
                    let d = Datum::function(pairs).ok_or("function")?;
                    let v = Rc::new(self.from_datum(&d));
                    self.push(&mut elems, Elem { g, v, d: Some(d) });
                }
                self.set_of(elems)
            }
            Term::Filter { bind, domain, keep } => {
                let dom = self.members(*domain)?;
                let mut elems = Vec::new();
                for e in dom {
                    let k = self.with(*bind, e.v.clone(), |s| s.eval_bool(*keep))?;
                    let g = self.a.and(&e.g, &k);
                    self.push(&mut elems, Elem { g, v: e.v.clone(), d: e.d.clone() });
                }
                self.set_of(elems)
            }
            Term::Map { binds, body } => {
                let mut elems = Vec::new();
                let yes = self.a.truth(true);
                self.map(binds, *body, yes, &mut elems)?;
                self.set_of(elems)
            }
            Term::SetOp(op, x, y) => {
                let m = self.members(*x)?;
                let n = self.members(*y)?;
                let mut elems = Vec::new();
                match op {
                    SetOp::Union => {
                        for e in m.into_iter().chain(n) {
                            self.push(&mut elems, e);
                        }
                    }
                    SetOp::Intersect | SetOp::Difference => {
                        for e in &m {
                            let mut there = self.has(&n, &e.v, e.d.as_ref())?;
                            if *op == SetOp::Difference {
                                there = self.a.not(&there);
                            }
                            let g = self.a.and(&e.g, &there);
                            self.push(&mut elems, Elem { g, v: e.v.clone(), d: e.d.clone() });
                        }
                    }
                }
                self.set_of(elems)
            }
            Term::BigUnion(s) => {
                let outer = self.members(*s)?;
                let mut elems = Vec::new();
                for o in outer {
                    let (_, inner) = o.v.set.clone().ok_or("UNION of a non-set")?;
                    for e in inner.iter() {
                        let g = self.a.and(&o.g, &e.g);
                        self.push(&mut elems, Elem { g, v: e.v.clone(), d: e.d.clone() });
                    }
                }
                self.set_of(elems)
            }
            Term::Member(x, s) => {
                let x = self.eval(*x)?;
                let b = self.member(&x, *s)?;
                self.boolean(b)
            }
            Term::Subset(x, y) => {
                let m = self.members(*x)?;
                let mut out = self.a.truth(true);
                for e in m {
                    let there = self.member(&e.v, *y)?;
                    let n = self.a.not(&e.g);
                    let c = self.a.or(&n, &there);
                    out = self.a.and(&out, &c);
                }
                self.boolean(out)
            }
            Term::Cardinality(s) => {
                let m = self.members(*s)?;
                let zero = self.a.int(&BigInt::from(0));
                let one = self.a.int(&BigInt::from(1));
                let mut n = zero.clone();
                for e in m {
                    let add = self.a.ite_int(&e.g, &one, &zero);
                    n = self.a.arith(ArithOp::Add, &[n, add]);
                }
                self.integer(n)
            }
            Term::Seq(op, args) => self.sequence(*op, args)?,
            Term::Quant { kind, bind, domain, body } => {
                let dom = self.members(*domain)?;
                let all = *kind == QuantKind::Forall;
                let mut out = self.a.truth(all);
                for e in dom {
                    let p = self.with(*bind, e.v.clone(), |s| s.eval_bool(*body))?;
                    out = if all {
                        let n = self.a.not(&e.g);
                        let c = self.a.or(&n, &p);
                        self.a.and(&out, &c)
                    } else {
                        let c = self.a.and(&e.g, &p);
                        self.a.or(&out, &c)
                    };
                }
                self.boolean(out)
            }
            Term::Choose { bind, domain, body } => {
                let mut dom = self.members(*domain)?;
                if dom.iter().any(|e| e.d.is_none()) {
                    return Err("CHOOSE over symbolic members".into());
                }
                dom.sort_by(|a, b| a.d.cmp(&b.d));
                let mut out = V::none();
                for e in dom.into_iter().rev() {
                    let p = self.with(*bind, e.v.clone(), |s| s.eval_bool(*body))?;
                    let g = self.a.and(&e.g, &p);
                    out = self.ite(&g, &e.v, &out);
                }
                out
            }
            Term::Fold { .. } => return Err("fold".into()),
        })
    }

    fn map(&mut self, binds: &[(BindId, TermId)], body: TermId, g: A::B, out: &mut Vec<Elem<A>>) -> R<()> {
        let Some((&(bind, domain), rest)) = binds.split_first() else {
            let v = self.eval(body)?;
            let d = self.constant(&v);
            self.push(out, Elem { g, v: Rc::new(v), d });
            return Ok(());
        };
        for e in self.members(domain)? {
            let gg = self.a.and(&g, &e.g);
            self.with(bind, e.v.clone(), |s| s.map(rest, body, gg, out))?;
        }
        Ok(())
    }
}
