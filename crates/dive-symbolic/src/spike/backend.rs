//! The algebras (concrete, BDD, SMT-LIB), the layout shapes and the two
//! drivers. Nothing here reads TLA+ or walks terms.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::rc::Rc;

use dive_bdd::{BddManager, Config, NativeBdd, NativeManager, Var};
use num_bigint::{BigInt, BigUint};
use num_traits::{ToPrimitive, Zero};

use super::ground::{Alg, Elem, Ground, R, V};
use crate::datum::Datum;
use crate::system::{Branch, Predicate, System, Update};
use crate::term::{ArithOp, CmpOp};

fn div_mod(a: &BigInt, b: &BigInt) -> (BigInt, BigInt) {
    if b.is_zero() {
        return (BigInt::zero(), BigInt::zero());
    }
    let mut q = a / b;
    let mut m = a % b;
    if m < BigInt::zero() {
        m += b;
        q -= 1;
    }
    (q, m)
}

fn fold_arith(op: ArithOp, a: &[BigInt]) -> BigInt {
    match op {
        ArithOp::Add => &a[0] + &a[1],
        ArithOp::Sub => &a[0] - &a[1],
        ArithOp::Neg => -&a[0],
        ArithOp::Mul => &a[0] * &a[1],
        ArithOp::Div => div_mod(&a[0], &a[1]).0,
        ArithOp::Mod => div_mod(&a[0], &a[1]).1,
        ArithOp::Pow => a[0].pow(a[1].to_u32().unwrap_or(0)),
    }
}

fn fold_compare(op: Option<CmpOp>, a: &BigInt, b: &BigInt) -> bool {
    match op {
        None => a == b,
        Some(CmpOp::Lt) => a < b,
        Some(CmpOp::Le) => a <= b,
        Some(CmpOp::Gt) => a > b,
        Some(CmpOp::Ge) => a >= b,
    }
}

pub struct Concrete;
impl Alg for Concrete {
    type B = bool;
    type I = BigInt;
    fn truth(&mut self, v: bool) -> bool {
        v
    }
    fn known(&self, b: &bool) -> Option<bool> {
        Some(*b)
    }
    fn not(&mut self, a: &bool) -> bool {
        !a
    }
    fn and(&mut self, a: &bool, b: &bool) -> bool {
        *a && *b
    }
    fn or(&mut self, a: &bool, b: &bool) -> bool {
        *a || *b
    }
    fn int(&mut self, v: &BigInt) -> BigInt {
        v.clone()
    }
    fn arith(&mut self, op: ArithOp, a: &[BigInt]) -> BigInt {
        fold_arith(op, a)
    }
    fn compare(&mut self, op: Option<CmpOp>, a: &BigInt, b: &BigInt) -> bool {
        fold_compare(op, a, b)
    }
    fn ite_int(&mut self, c: &bool, a: &BigInt, b: &BigInt) -> BigInt {
        if *c { a.clone() } else { b.clone() }
    }
    fn int_values(&mut self, a: &BigInt) -> Option<Vec<BigInt>> {
        Some(vec![a.clone()])
    }
}

pub struct Bdds(pub NativeManager);
impl Alg for Bdds {
    type B = NativeBdd;
    /// Guarded cases with disjoint guards.
    type I = Rc<BTreeMap<BigInt, NativeBdd>>;
    fn truth(&mut self, v: bool) -> NativeBdd {
        self.0.constant(v)
    }
    fn known(&self, b: &NativeBdd) -> Option<bool> {
        if self.0.is_true(b) {
            Some(true)
        } else if self.0.is_false(b) {
            Some(false)
        } else {
            None
        }
    }
    fn not(&mut self, a: &NativeBdd) -> NativeBdd {
        self.0.not(a).expect("bdd")
    }
    fn and(&mut self, a: &NativeBdd, b: &NativeBdd) -> NativeBdd {
        self.0.and(a, b).expect("bdd")
    }
    fn or(&mut self, a: &NativeBdd, b: &NativeBdd) -> NativeBdd {
        self.0.or(a, b).expect("bdd")
    }
    fn int(&mut self, v: &BigInt) -> Self::I {
        Rc::new(BTreeMap::from([(v.clone(), self.0.constant(true))]))
    }
    fn arith(&mut self, op: ArithOp, a: &[Self::I]) -> Self::I {
        let mut acc: Vec<(Vec<BigInt>, NativeBdd)> = vec![(Vec::new(), self.0.constant(true))];
        for x in a {
            let mut next = Vec::new();
            for (vals, g) in &acc {
                for (v, h) in x.iter() {
                    let gg = self.and(g, h);
                    if self.known(&gg) != Some(false) {
                        let mut vals = vals.clone();
                        vals.push(v.clone());
                        next.push((vals, gg));
                    }
                }
            }
            acc = next;
        }
        let mut out: BTreeMap<BigInt, NativeBdd> = BTreeMap::new();
        for (vals, g) in acc {
            let r = fold_arith(op, &vals);
            let new = match out.get(&r) {
                Some(old) => self.or(&old.clone(), &g),
                None => g,
            };
            out.insert(r, new);
        }
        Rc::new(out)
    }
    fn compare(&mut self, op: Option<CmpOp>, a: &Self::I, b: &Self::I) -> NativeBdd {
        let mut out = self.0.constant(false);
        for (x, g) in a.iter() {
            for (y, h) in b.iter() {
                if fold_compare(op, x, y) {
                    let gg = self.and(g, h);
                    out = self.or(&out, &gg);
                }
            }
        }
        out
    }
    fn ite_int(&mut self, c: &NativeBdd, a: &Self::I, b: &Self::I) -> Self::I {
        let nc = self.not(c);
        let mut out: BTreeMap<BigInt, NativeBdd> = BTreeMap::new();
        for (side, x) in [(c.clone(), a), (nc, b)] {
            for (v, g) in x.iter() {
                let gg = self.and(&side, g);
                if self.known(&gg) == Some(false) {
                    continue;
                }
                let new = match out.get(v) {
                    Some(old) => self.or(&old.clone(), &gg),
                    None => gg,
                };
                out.insert(v.clone(), new);
            }
        }
        Rc::new(out)
    }
    fn int_values(&mut self, a: &Self::I) -> Option<Vec<BigInt>> {
        Some(a.keys().cloned().collect())
    }
}

/// SMT-LIB text, one `define-fun` per distinct node.
#[derive(Default)]
pub struct Smt {
    pub script: String,
    nodes: HashMap<String, String>,
    values: HashMap<String, BigInt>,
}
impl Smt {
    fn node(&mut self, sort: &str, expr: String) -> String {
        if let Some(n) = self.nodes.get(&expr) {
            return n.clone();
        }
        let name = format!("n{}", self.nodes.len());
        let _ = writeln!(self.script, "(define-fun {name} () {sort} {expr})");
        self.nodes.insert(expr, name.clone());
        name
    }
    pub fn declare(&mut self, sort: &str, name: &str) -> String {
        let _ = writeln!(self.script, "(declare-const {name} {sort})");
        name.to_owned()
    }
    fn lit(v: &BigInt) -> String {
        if *v < BigInt::zero() { format!("(- {})", -v) } else { v.to_string() }
    }
}
impl Alg for Smt {
    type B = String;
    type I = String;
    fn truth(&mut self, v: bool) -> String {
        v.to_string()
    }
    fn known(&self, b: &String) -> Option<bool> {
        match b.as_str() {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        }
    }
    fn not(&mut self, a: &String) -> String {
        match self.known(a) {
            Some(v) => (!v).to_string(),
            None => self.node("Bool", format!("(not {a})")),
        }
    }
    fn and(&mut self, a: &String, b: &String) -> String {
        match (self.known(a), self.known(b)) {
            (Some(false), _) | (_, Some(false)) => "false".into(),
            (Some(true), _) => b.clone(),
            (_, Some(true)) => a.clone(),
            _ if a == b => a.clone(),
            _ => self.node("Bool", format!("(and {a} {b})")),
        }
    }
    fn or(&mut self, a: &String, b: &String) -> String {
        match (self.known(a), self.known(b)) {
            (Some(true), _) | (_, Some(true)) => "true".into(),
            (Some(false), _) => b.clone(),
            (_, Some(false)) => a.clone(),
            _ if a == b => a.clone(),
            _ => self.node("Bool", format!("(or {a} {b})")),
        }
    }
    fn int(&mut self, v: &BigInt) -> String {
        let s = Self::lit(v);
        self.values.insert(s.clone(), v.clone());
        s
    }
    fn arith(&mut self, op: ArithOp, a: &[String]) -> String {
        let consts: Option<Vec<BigInt>> = a.iter().map(|x| self.values.get(x).cloned()).collect();
        if let Some(c) = consts {
            let v = fold_arith(op, &c);
            return self.int(&v);
        }
        let name = match op {
            ArithOp::Add => "+",
            ArithOp::Sub | ArithOp::Neg => "-",
            ArithOp::Mul => "*",
            ArithOp::Div => "div",
            ArithOp::Mod => "mod",
            ArithOp::Pow => "^",
        };
        self.node("Int", format!("({name} {})", a.join(" ")))
    }
    fn compare(&mut self, op: Option<CmpOp>, a: &String, b: &String) -> String {
        if let (Some(x), Some(y)) = (self.values.get(a), self.values.get(b)) {
            return fold_compare(op, x, y).to_string();
        }
        let name = match op {
            None => "=",
            Some(CmpOp::Lt) => "<",
            Some(CmpOp::Le) => "<=",
            Some(CmpOp::Gt) => ">",
            Some(CmpOp::Ge) => ">=",
        };
        self.node("Bool", format!("({name} {a} {b})"))
    }
    fn ite_int(&mut self, c: &String, a: &String, b: &String) -> String {
        match self.known(c) {
            Some(true) => a.clone(),
            Some(false) => b.clone(),
            None if a == b => a.clone(),
            None => self.node("Int", format!("(ite {c} {a} {b})")),
        }
    }
    fn int_values(&mut self, a: &String) -> Option<Vec<BigInt>> {
        self.values.get(a).map(|v| vec![v.clone()])
    }
}

/// The layout of one value: what each kind can hold.
#[derive(Clone, Default, Debug)]
pub struct Shape {
    boolean: bool,
    ints: BTreeSet<BigInt>,
    atoms: BTreeSet<Datum>,
    /// Keys with "may be absent", when functions occur.
    fun: Option<BTreeMap<Datum, (bool, Shape)>>,
    set: Option<BTreeSet<Datum>>,
}

impl Shape {
    pub fn add(&mut self, d: &Datum) {
        match d {
            Datum::Bool(_) => self.boolean = true,
            Datum::Int(i) => {
                self.ints.insert(i.clone());
            }
            Datum::Str(_) | Datum::Model(_) => {
                self.atoms.insert(d.clone());
            }
            Datum::Set(items) => {
                self.set.get_or_insert_with(BTreeSet::new).extend(items.iter().cloned());
            }
            Datum::Tuple(items) => {
                let pairs = items.iter().enumerate().map(|(i, v)| (Datum::Int(BigInt::from(i + 1)), v)).collect();
                self.add_fun(pairs);
            }
            Datum::Record(f) => self.add_fun(f.iter().map(|(k, v)| (Datum::Str(k.clone()), v)).collect()),
            Datum::Function(p) => self.add_fun(p.iter().map(|(k, v)| (k.clone(), v)).collect()),
        }
    }
    fn add_fun(&mut self, pairs: Vec<(Datum, &Datum)>) {
        let first = self.fun.is_none();
        let m = self.fun.get_or_insert_with(BTreeMap::new);
        let present: BTreeSet<&Datum> = pairs.iter().map(|p| &p.0).collect();
        for (k, e) in m.iter_mut() {
            if !present.contains(k) {
                e.0 = true;
            }
        }
        for (k, v) in &pairs {
            let e = m.entry(k.clone()).or_insert_with(|| (!first, Shape::default()));
            e.1.add(v);
        }
    }
    fn kinds(&self) -> usize {
        usize::from(self.boolean)
            + usize::from(!self.ints.is_empty())
            + usize::from(!self.atoms.is_empty())
            + usize::from(self.fun.is_some())
            + usize::from(self.set.is_some())
    }
}

#[derive(Clone)]
pub enum Slot<A: Alg> {
    B(A::B),
    I(A::I),
}

/// Where the state's slots come from.
pub trait Slots<A: Alg> {
    fn bit(&mut self, g: &mut Ground<'_, A>) -> A::B;
    /// An integer leaf with these layout values.
    fn int(&mut self, g: &mut Ground<'_, A>, values: &BTreeSet<BigInt>) -> A::I;
}

/// The symbolic value a state variable of `shape` holds.
pub fn instantiate<A: Alg>(g: &mut Ground<'_, A>, s: &Shape, src: &mut dyn Slots<A>) -> V<A> {
    let tagged = s.kinds() > 1;
    let mut v = V::none();
    let tag = |g: &mut Ground<'_, A>, src: &mut dyn Slots<A>| if tagged { src.bit(g) } else { g.a.truth(true) };
    if s.boolean {
        let t = tag(g, src);
        let b = src.bit(g);
        v.boolean = Some((t, b));
    }
    if !s.ints.is_empty() {
        let t = tag(g, src);
        let i = src.int(g, &s.ints);
        v.int = Some((t, i));
    }
    for d in &s.atoms {
        let b = src.bit(g);
        v.atoms.insert(d.clone(), b);
    }
    if let Some(m) = &s.fun {
        let t = tag(g, src);
        let mut out = BTreeMap::new();
        for (k, (optional, sub)) in m {
            let p = if *optional { src.bit(g) } else { t.clone() };
            let x = instantiate(g, sub, src);
            out.insert(k.clone(), (p, Rc::new(x)));
        }
        v.fun = Some((t, out));
    }
    if let Some(u) = &s.set {
        let t = tag(g, src);
        let mut elems = Vec::new();
        for d in u {
            let b = src.bit(g);
            let x = Rc::new(g.from_datum(d));
            elems.push(Elem { g: b, v: x, d: Some(d.clone()) });
        }
        v.set = Some((t, Rc::new(elems)));
    }
    v
}

/// The slots of `v` under `shape`, in `instantiate`'s order, all zero unless
/// `under`. Adds to `escape` when `v` can fall outside the shape. `exact_ints`
/// keeps integers as integers (SMT) rather than one bit per layout value.
pub fn encode<A: Alg>(
    g: &mut Ground<'_, A>,
    s: &Shape,
    v: Option<&V<A>>,
    under: A::B,
    exact_ints: bool,
    out: &mut Vec<Slot<A>>,
    escape: &mut A::B,
) -> R<()> {
    let tagged = s.kinds() > 1;
    let empty = V::none();
    let v = v.unwrap_or(&empty);
    let no = g.a.truth(false);
    let outside = |g: &mut Ground<'_, A>, escape: &mut A::B, when: &A::B| {
        let c = g.a.and(&under, when);
        *escape = g.a.or(escape, &c);
    };
    let kind = |g: &mut Ground<'_, A>, guard: Option<&A::B>| g.a.and(&under, guard.unwrap_or(&no));
    if s.boolean {
        let t = kind(g, v.boolean.as_ref().map(|p| &p.0));
        if tagged {
            out.push(Slot::B(t.clone()));
        }
        let b = v.boolean.as_ref().map(|p| p.1.clone()).unwrap_or_else(|| no.clone());
        out.push(Slot::B(g.a.and(&t, &b)));
    } else if let Some((t, _)) = &v.boolean {
        outside(g, escape, t);
    }
    if !s.ints.is_empty() {
        let t = kind(g, v.int.as_ref().map(|p| &p.0));
        if tagged {
            out.push(Slot::B(t.clone()));
        }
        let zero = g.a.int(&BigInt::zero());
        let i = v.int.as_ref().map(|p| p.1.clone()).unwrap_or_else(|| zero.clone());
        if exact_ints {
            out.push(Slot::I(g.a.ite_int(&t, &i, &zero)));
        } else {
            let mut any = no.clone();
            for value in &s.ints {
                let c = g.a.int(value);
                let eq = g.a.compare(None, &i, &c);
                any = g.a.or(&any, &eq);
                out.push(Slot::B(g.a.and(&t, &eq)));
            }
            let n = g.a.not(&any);
            let bad = g.a.and(&t, &n);
            outside(g, escape, &bad);
        }
    } else if let Some((t, _)) = &v.int {
        outside(g, escape, t);
    }
    for d in &s.atoms {
        let b = kind(g, v.atoms.get(d));
        out.push(Slot::B(b));
    }
    for (d, t) in &v.atoms {
        if !s.atoms.contains(d) {
            outside(g, escape, t);
        }
    }
    if let Some(m) = &s.fun {
        let t = kind(g, v.fun.as_ref().map(|p| &p.0));
        if tagged {
            out.push(Slot::B(t.clone()));
        }
        let none = BTreeMap::new();
        let have = v.fun.as_ref().map_or(&none, |p| &p.1);
        for (k, (optional, sub)) in m {
            let e = have.get(k);
            let p = e.map_or_else(|| no.clone(), |e| e.0.clone());
            let present = g.a.and(&t, &p);
            if *optional {
                out.push(Slot::B(present.clone()));
            } else {
                let n = g.a.not(&p);
                let bad = g.a.and(&t, &n);
                outside(g, escape, &bad);
            }
            encode(g, sub, e.map(|e| &*e.1), present, exact_ints, out, escape)?;
        }
        for (k, (p, _)) in have {
            if !m.contains_key(k) {
                let bad = g.a.and(&t, p);
                outside(g, escape, &bad);
            }
        }
    } else if let Some((t, _)) = &v.fun {
        outside(g, escape, t);
    }
    if let Some(u) = &s.set {
        let t = kind(g, v.set.as_ref().map(|p| &p.0));
        if tagged {
            out.push(Slot::B(t.clone()));
        }
        let none = Vec::new();
        let have: &Vec<Elem<A>> = v.set.as_ref().map_or(&none, |p| &p.1);
        let mut covered = vec![no.clone(); have.len()];
        for d in u {
            let dv = g.from_datum(d);
            let mut bit = no.clone();
            for (i, e) in have.iter().enumerate() {
                let same = match &e.d {
                    Some(x) => g.a.truth(x == d),
                    None => g.eq(&e.v, &dv)?,
                };
                let c = g.a.and(&e.g, &same);
                bit = g.a.or(&bit, &c);
                covered[i] = g.a.or(&covered[i], &same);
            }
            out.push(Slot::B(g.a.and(&t, &bit)));
        }
        for (e, c) in have.iter().zip(covered) {
            let n = g.a.not(&c);
            let bad = g.a.and(&e.g, &n);
            let bad = g.a.and(&t, &bad);
            outside(g, escape, &bad);
        }
    } else if let Some((t, _)) = &v.set {
        outside(g, escape, t);
    }
    Ok(())
}

/// Calls `f` for each choice tuple of `branch` with its guard.
pub fn witnesses<A: Alg>(
    g: &mut Ground<'_, A>,
    branch: &Branch,
    k: usize,
    guard: A::B,
    f: &mut dyn FnMut(&mut Ground<'_, A>, A::B) -> R<()>,
) -> R<()> {
    let Some(c) = branch.choices.get(k) else {
        let own = g.eval_bool(branch.guard)?;
        let all = g.a.and(&guard, &own);
        if g.a.known(&all) != Some(false) {
            f(g, all)?;
        }
        return Ok(());
    };
    for e in g.members(c.domain)? {
        let gg = g.a.and(&guard, &e.g);
        let old = g.binds.insert(c.bind, e.v.clone());
        witnesses(g, branch, k + 1, gg, f)?;
        match old {
            Some(o) => g.binds.insert(c.bind, o),
            None => g.binds.remove(&c.bind),
        };
    }
    Ok(())
}

/// The next value of each variable under the current bindings.
fn successor<A: Alg>(g: &mut Ground<'_, A>, b: &Branch) -> R<Vec<V<A>>> {
    b.updates
        .iter()
        .enumerate()
        .map(|(i, u)| match u {
            Update::Unchanged => Ok((*g.current[i]).clone()),
            Update::Assign(t) => g.eval(*t),
        })
        .collect()
}

fn initial_states(sys: &System) -> R<(Vec<Vec<Datum>>, u64)> {
    let mut states = Vec::new();
    let mut generated = 0;
    for b in &sys.init {
        let mut a = Concrete;
        let mut g = Ground { a: &mut a, terms: &sys.terms, current: &[], binds: BTreeMap::new() };
        for f in &b.faults {
            if b.choices.is_empty() && g.eval_bool(f.when)? {
                return Err("fault in Init".into());
            }
        }
        witnesses(&mut g, b, 0, true, &mut |g, _| {
            let mut s = Vec::new();
            for v in successor(g, b)? {
                s.push(g.constant(&v).ok_or("initial value is not concrete")?);
            }
            generated += 1;
            states.push(s);
            Ok(())
        })?;
    }
    Ok((states, generated))
}

#[derive(Debug, Clone)]
pub struct Verdict {
    pub verdict: String,
    pub distinct: BigUint,
    pub generated: BigUint,
    pub depth: u32,
    pub rounds: u32,
}

struct BddSlots {
    at: u32,
}
impl Slots<Bdds> for BddSlots {
    fn bit(&mut self, g: &mut Ground<'_, Bdds>) -> NativeBdd {
        let v = g.a.0.var(Var::new(2 * self.at)).expect("var");
        self.at += 1;
        v
    }
    fn int(&mut self, g: &mut Ground<'_, Bdds>, values: &BTreeSet<BigInt>) -> Rc<BTreeMap<BigInt, NativeBdd>> {
        Rc::new(values.iter().map(|x| (x.clone(), self.bit(g))).collect())
    }
}

struct Counting(u32);
impl Slots<Concrete> for Counting {
    fn bit(&mut self, _: &mut Ground<'_, Concrete>) -> bool {
        self.0 += 1;
        false
    }
    fn int(&mut self, _: &mut Ground<'_, Concrete>, v: &BTreeSet<BigInt>) -> BigInt {
        self.0 += v.len() as u32;
        BigInt::zero()
    }
}

fn state_bits(sys: &System, shapes: &[Shape], s: &[Datum]) -> R<Vec<bool>> {
    let mut a = Concrete;
    let mut g = Ground { a: &mut a, terms: &sys.terms, current: &[], binds: BTreeMap::new() };
    let mut out = Vec::new();
    let mut escape = false;
    for (shape, d) in shapes.iter().zip(s) {
        let v = g.from_datum(d);
        encode(&mut g, shape, Some(&v), true, false, &mut out, &mut escape)?;
    }
    if escape {
        return Err("state outside layout".into());
    }
    Ok(out.into_iter().map(|s| match s { Slot::B(b) => b, Slot::I(_) => false }).collect())
}

struct Pick<'a> {
    at: u32,
    bits: &'a [bool],
}
impl Slots<Concrete> for Pick<'_> {
    fn bit(&mut self, _: &mut Ground<'_, Concrete>) -> bool {
        let b = self.bits[self.at as usize];
        self.at += 1;
        b
    }
    fn int(&mut self, g: &mut Ground<'_, Concrete>, v: &BTreeSet<BigInt>) -> BigInt {
        let mut out = BigInt::zero();
        for x in v {
            if self.bit(g) {
                out = x.clone();
            }
        }
        out
    }
}

/// The successor of a concrete state by the first choice tuple of `branch`
/// that leaves the layout, merged into the shapes.
fn grow(sys: &System, shapes: &mut Vec<Shape>, branch: &Branch, state: &[bool]) -> R<()> {
    let mut a = Concrete;
    let empty: Vec<Rc<V<Concrete>>> = Vec::new();
    let mut g = Ground { a: &mut a, terms: &sys.terms, current: &empty, binds: BTreeMap::new() };
    let mut pick = Pick { at: 0, bits: state };
    let current: Vec<Rc<V<Concrete>>> =
        shapes.iter().map(|s| Rc::new(instantiate(&mut g, s, &mut pick))).collect();
    let mut a = Concrete;
    let mut g = Ground { a: &mut a, terms: &sys.terms, current: &current, binds: BTreeMap::new() };
    witnesses(&mut g, branch, 0, true, &mut |g, _| {
        for (i, v) in successor(g, branch)?.iter().enumerate() {
            let d = g.constant(v).ok_or("successor is not concrete")?;
            shapes[i].add(&d);
        }
        Ok(())
    })
}

enum Round {
    Done(Verdict, Vec<Shape>),
    Grow,
}

fn round(sys: &System, shapes: &mut Vec<Shape>, init: &[Vec<Datum>], init_generated: u64) -> R<Round> {
    let mut count = Counting(0);
    {
        let mut a = Concrete;
        let mut g = Ground { a: &mut a, terms: &sys.terms, current: &[], binds: BTreeMap::new() };
        for s in shapes.iter() {
            instantiate(&mut g, s, &mut count);
        }
    }
    let n = count.0;
    let names: Vec<String> = (0..n).flat_map(|i| [format!("b{i}"), format!("b{i}_next")]).collect();
    let manager = NativeManager::from_order(names, Config::default()).map_err(|e| e.to_string())?;
    let mut a = Bdds(manager);
    let cur: Vec<Var> = (0..n).map(|i| Var::new(2 * i)).collect();

    let empty: Vec<Rc<V<Bdds>>> = Vec::new();
    let current: Vec<Rc<V<Bdds>>> = {
        let mut g = Ground { a: &mut a, terms: &sys.terms, current: &empty, binds: BTreeMap::new() };
        let mut slots = BddSlots { at: 0 };
        shapes.iter().map(|s| Rc::new(instantiate(&mut g, s, &mut slots))).collect()
    };
    let mut g = Ground { a: &mut a, terms: &sys.terms, current: &current, binds: BTreeMap::new() };

    let mut init_set = g.a.truth(false);
    for s in init {
        let bits = state_bits(sys, shapes, s)?;
        let mut cube = g.a.truth(true);
        for (i, b) in bits.iter().enumerate().rev() {
            let v = g.a.0.var(Var::new(2 * i as u32)).map_err(|e| e.to_string())?;
            let lit = if *b { v } else { g.a.not(&v) };
            cube = g.a.and(&lit, &cube);
        }
        init_set = g.a.or(&init_set, &cube);
    }

    // Predicates over current bits.
    let mut bad = g.a.truth(false);
    let mut fault = g.a.truth(false);
    let mut inside = g.a.truth(true);
    for p in &sys.invariants {
        let h = g.eval_bool(p.holds)?;
        let nh = g.a.not(&h);
        bad = g.a.or(&bad, &nh);
        for f in &p.faults {
            let w = g.eval_bool(f.when)?;
            fault = g.a.or(&fault, &w);
        }
    }
    for p in &sys.constraints {
        let h = g.eval_bool(p.holds)?;
        inside = g.a.and(&inside, &h);
    }

    struct Step {
        guard: NativeBdd,
        relation: NativeBdd,
        quantify: Vec<Var>,
        rename: Vec<(Var, Var)>,
        escape: NativeBdd,
        branch: usize,
    }
    let branches = &sys.actions[0].branches;
    let mut steps: Vec<Step> = Vec::new();
    let mut action_fault = g.a.truth(false);
    for (bi, b) in branches.iter().enumerate() {
        let yes = g.a.truth(true);
        // A fault reading a choice is checked under every choice tuple.
        fault_of(&mut g, b, 0, yes.clone(), &mut action_fault)?;
        witnesses(&mut g, b, 0, yes, &mut |g, guard| {
            let next = successor(g, b)?;
            let mut relation = guard.clone();
            let mut quantify = Vec::new();
            let mut rename = Vec::new();
            let mut escape = g.a.truth(false);
            let mut at = 0_u32;
            for (i, u) in b.updates.iter().enumerate() {
                let mut slots = Vec::new();
                let yes = g.a.truth(true);
                encode(g, &shapes[i], Some(&next[i]), yes, false, &mut slots, &mut escape)?;
                for s in &slots {
                    if matches!(u, Update::Assign(_)) {
                        let Slot::B(f) = s else { return Err("integer slot".into()) };
                        let nv = g.a.0.var(Var::new(2 * at + 1)).map_err(|e| e.to_string())?;
                        let same = g.a.0.equiv(&nv, f).map_err(|e| e.to_string())?;
                        relation = g.a.and(&relation, &same);
                        quantify.push(Var::new(2 * at));
                        rename.push((Var::new(2 * at + 1), Var::new(2 * at)));
                    }
                    at += 1;
                }
            }
            let escape = g.a.and(&guard, &escape);
            steps.push(Step { guard, relation, quantify, rename, escape, branch: bi });
            Ok(())
        })?;
    }

    let mut reach = g.a.and(&init_set, &inside);
    let mut frontier = reach.clone();
    let mut generated = BigUint::from(init_generated);
    let mut depth = 1_u32;
    let done = |g: &mut Ground<'_, Bdds>, name: &str, reach: &NativeBdd, generated: &BigUint, depth: u32, cur: &[Var]| {
        let distinct = g.a.0.sat_count(reach, cur).map_err(|e| e.to_string())?;
        Ok::<_, String>(Round::Done(
            Verdict { verdict: name.into(), distinct, generated: generated.clone(), depth, rounds: 0 },
            Vec::new(),
        ))
    };
    loop {
        let hit = g.a.and(&frontier, &fault);
        if g.a.known(&hit) != Some(false) {
            return done(&mut g, "error", &reach, &generated, depth, &cur);
        }
        let hit = g.a.and(&frontier, &bad);
        if g.a.known(&hit) != Some(false) {
            return done(&mut g, "invariant", &reach, &generated, depth, &cur);
        }
        let hit = g.a.and(&frontier, &action_fault);
        if g.a.known(&hit) != Some(false) {
            return done(&mut g, "error", &reach, &generated, depth, &cur);
        }
        let mut enabled = g.a.truth(false);
        let mut successors = g.a.truth(false);
        for s in &steps {
            enabled = g.a.or(&enabled, &s.guard);
            let out = g.a.and(&frontier, &s.escape);
            if g.a.known(&out) != Some(false) {
                let picked = g.a.0.pick(&out, &cur).map_err(|e| e.to_string())?.ok_or("pick")?;
                let mut bits = vec![false; n as usize];
                for (v, b) in picked {
                    bits[(v.index() / 2) as usize] = b;
                }
                grow(sys, shapes, &branches[s.branch], &bits)?;
                return Ok(Round::Grow);
            }
            let from = g.a.and(&frontier, &s.guard);
            if g.a.known(&from) == Some(false) {
                continue;
            }
            generated += g.a.0.sat_count(&from, &cur).map_err(|e| e.to_string())?;
            let img = g.a.0.and_exists(&from, &s.relation, &s.quantify).map_err(|e| e.to_string())?;
            let img = g.a.0.rename(&img, &s.rename).map_err(|e| e.to_string())?;
            successors = g.a.or(&successors, &img);
        }
        if sys.check_deadlock {
            let ne = g.a.not(&enabled);
            let dead = g.a.and(&frontier, &ne);
            if g.a.known(&dead) != Some(false) {
                return done(&mut g, "deadlock", &reach, &generated, depth, &cur);
            }
        }
        let kept = g.a.and(&successors, &inside);
        let old = g.a.not(&reach);
        frontier = g.a.and(&kept, &old);
        if g.a.known(&frontier) == Some(false) {
            return done(&mut g, "ok", &reach, &generated, depth, &cur);
        }
        reach = g.a.or(&reach, &frontier);
        depth += 1;
    }
}

/// The disjunction over choice tuples of the branch's faults.
fn fault_of<A: Alg>(g: &mut Ground<'_, A>, b: &Branch, k: usize, guard: A::B, out: &mut A::B) -> R<()> {
    let Some(c) = b.choices.get(k) else {
        for f in &b.faults {
            let w = g.eval_bool(f.when)?;
            let w = g.a.and(&guard, &w);
            *out = g.a.or(out, &w);
        }
        return Ok(());
    };
    if b.faults.is_empty() {
        return Ok(());
    }
    // A fault of a domain holds before the choice is made.
    for f in &b.faults {
        if let Ok(w) = g.eval_bool(f.when) {
            let w = g.a.and(&guard, &w);
            *out = g.a.or(out, &w);
        }
    }
    for e in g.members(c.domain)? {
        let gg = g.a.and(&guard, &e.g);
        let old = g.binds.insert(c.bind, e.v.clone());
        fault_of(g, b, k + 1, gg, out)?;
        match old {
            Some(o) => g.binds.insert(c.bind, o),
            None => g.binds.remove(&c.bind),
        };
    }
    Ok(())
}

/// Reachability with a layout grown from the initial states.
pub fn check_bdd(sys: &System) -> R<(Verdict, Vec<Shape>)> {
    let (init, generated) = initial_states(sys)?;
    let mut shapes: Vec<Shape> = vec![Shape::default(); sys.vars.len()];
    for s in &init {
        for (shape, d) in shapes.iter_mut().zip(s) {
            shape.add(d);
        }
    }
    for rounds in 0..2000 {
        match round(sys, &mut shapes, &init, generated)? {
            Round::Done(mut v, _) => {
                v.rounds = rounds;
                return Ok((v, shapes));
            }
            Round::Grow => {}
        }
    }
    Err("layout does not converge".into())
}

struct SmtSlots {
    frame: u32,
    at: u32,
}
impl Slots<Smt> for SmtSlots {
    fn bit(&mut self, g: &mut Ground<'_, Smt>) -> String {
        self.at += 1;
        g.a.declare("Bool", &format!("s{}_{}", self.frame, self.at))
    }
    fn int(&mut self, g: &mut Ground<'_, Smt>, _: &BTreeSet<BigInt>) -> String {
        self.at += 1;
        g.a.declare("Int", &format!("s{}_{}", self.frame, self.at))
    }
}

fn text(s: &Slot<Smt>) -> &str {
    match s {
        Slot::B(x) | Slot::I(x) => x,
    }
}

/// A bounded script: one `check-sat` each for escape, fault, invariant and
/// deadlock at every depth up to `bound`. Integers are SMT integers with no
/// layout. `labels[i]` names the i-th `check-sat`.
pub fn smt_script(sys: &System, shapes: &[Shape], bound: u32) -> R<(String, Vec<(u32, &'static str)>)> {
    let mut a = Smt::default();
    let mut labels = Vec::new();
    let empty: Vec<Rc<V<Smt>>> = Vec::new();
    let frame = |a: &mut Smt, k: u32| -> Vec<Rc<V<Smt>>> {
        let mut g = Ground { a, terms: &sys.terms, current: &empty, binds: BTreeMap::new() };
        let mut slots = SmtSlots { frame: k, at: 0 };
        shapes.iter().map(|s| Rc::new(instantiate(&mut g, s, &mut slots))).collect()
    };
    let mut current = frame(&mut a, 0);
    // Init.
    let mut any = String::from("false");
    {
        let mut g = Ground { a: &mut a, terms: &sys.terms, current: &current, binds: BTreeMap::new() };
        let mut now = Vec::new();
        let mut escape = String::from("false");
        for (s, v) in shapes.iter().zip(&current) {
            let yes = g.a.truth(true);
            encode(&mut g, s, Some(v), yes, true, &mut now, &mut escape)?;
        }
        for b in &sys.init {
            let yes = g.a.truth(true);
            witnesses(&mut g, b, 0, yes, &mut |g, guard| {
                let next = successor(g, b)?;
                let mut slots = Vec::new();
                for (s, v) in shapes.iter().zip(&next) {
                    let yes = g.a.truth(true);
                    encode(g, s, Some(v), yes, true, &mut slots, &mut escape)?;
                }
                let mut same = guard;
                for (x, y) in now.iter().zip(&slots) {
                    let eq = g.a.node("Bool", format!("(= {} {})", text(x), text(y)));
                    same = g.a.and(&same, &eq);
                }
                any = g.a.or(&any, &same);
                Ok(())
            })?;
        }
    }
    let _ = writeln!(a.script, "(assert {any})");
    for k in 0..bound {
        let next_values = frame(&mut a, k + 1);
        let mut g = Ground { a: &mut a, terms: &sys.terms, current: &current, binds: BTreeMap::new() };
        let mut bad = g.a.truth(false);
        let mut fault = g.a.truth(false);
        let mut inside = g.a.truth(true);
        for p in &sys.invariants {
            let h = g.eval_bool(p.holds)?;
            let nh = g.a.not(&h);
            bad = g.a.or(&bad, &nh);
            for f in &p.faults {
                let w = g.eval_bool(f.when)?;
                fault = g.a.or(&fault, &w);
            }
        }
        let mut target = Vec::new();
        let mut unused = g.a.truth(false);
        for (s, v) in shapes.iter().zip(&next_values) {
            let yes = g.a.truth(true);
            encode(&mut g, s, Some(v), yes, true, &mut target, &mut unused)?;
        }
        let mut transition = g.a.truth(false);
        let mut enabled = g.a.truth(false);
        let mut escape = g.a.truth(false);
        let mut action_fault = g.a.truth(false);
        for b in &sys.actions[0].branches {
            let yes = g.a.truth(true);
            fault_of(&mut g, b, 0, yes.clone(), &mut action_fault)?;
            witnesses(&mut g, b, 0, yes, &mut |g, guard| {
                let next = successor(g, b)?;
                let mut slots = Vec::new();
                let mut out = g.a.truth(false);
                for (s, v) in shapes.iter().zip(&next) {
                    let yes = g.a.truth(true);
                    encode(g, s, Some(v), yes, true, &mut slots, &mut out)?;
                }
                let out = g.a.and(&guard, &out);
                escape = g.a.or(&escape, &out);
                enabled = g.a.or(&enabled, &guard);
                let mut same = guard;
                for (x, y) in target.iter().zip(&slots) {
                    let eq = g.a.node("Bool", format!("(= {} {})", text(x), text(y)));
                    same = g.a.and(&same, &eq);
                }
                transition = g.a.or(&transition, &same);
                Ok(())
            })?;
        }
        for p in &sys.constraints {
            let h = g.eval_bool(p.holds)?;
            inside = g.a.and(&inside, &h);
        }
        let _ = writeln!(a.script, "(assert {inside})");
        let dead = if sys.check_deadlock { a.not(&enabled) } else { "false".into() };
        // Same order as the BDD search at one depth.
        let mut fault_all = a.or(&fault, &action_fault);
        fault_all = fault_all.clone();
        for (name, q) in [("error", fault_all), ("invariant", bad), ("deadlock", dead), ("escape", escape)] {
            labels.push((k + 1, name));
            let _ = writeln!(a.script, "(push 1)\n(assert {q})\n(check-sat)\n(pop 1)");
        }
        let _ = writeln!(a.script, "(assert {transition})");
        current = next_values;
    }
    Ok((a.script, labels))
}

#[allow(dead_code)]
fn unused(_: &Predicate) {}
