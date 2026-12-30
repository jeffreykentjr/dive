//! Checks a model by running its lowered transition form on concrete values.
//!
//! `scripts/symbolic/lowering-differential.py` compares the answer with the
//! TLC goldens, which tests the lowering apart from any solver. Terms are
//! typed as TLC types them (see `dive_symbolic::system`).
//!
//! ```text
//! cargo run --release -p dive-api --example symbolic_lowering -- M.tla M.cfg
//! ```
//!
//! The last line of the output is `R ` followed by one of `ok distinct=..
//! generated=.. depth=..`, `invariant NAME`, `deadlock`, `eval-error`,
//! `assume-false`, `budget` or `refused DETAIL`.

#![allow(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "one arm per term; operands"
)]

use std::collections::{BTreeMap, HashSet, VecDeque};

use dive_api::symbolic::{self, InputFormat, Profile};
use dive_symbolic::datum::Datum;
use dive_symbolic::system::{Branch, Predicate, System, Update};
use dive_symbolic::term::{
    ArithOp, BindId, CmpOp, Frame, Infinite, QuantKind, SeqOp, SetOp, Term, TermId,
};

/// The most evaluation steps spent on one branch of one state.
const STEPS: u64 = 3_000_000;
/// The most distinct states explored.
const STATES: usize = 3_000;
/// The most states generated.
const GENERATED: u64 = 100_000;
/// The most members an expanded set may have.
const MEMBERS: usize = 5_000;

/// Why a run ends without a value.
enum Stop {
    /// TLC would raise an error here.
    Error,
    /// The interpreter's limits.
    Budget,
    /// The interpreter does not cover the term.
    Term(&'static str),
}

type R<T> = Result<T, Stop>;
type Binds = BTreeMap<BindId, Datum>;

struct Run<'a> {
    system: &'a System,
    current: Vec<Datum>,
    steps: u64,
    /// The innermost term that raised the first error.
    failed: Option<TermId>,
}

fn int(value: i64) -> Datum {
    Datum::Int(value.into())
}

fn number(datum: &Datum) -> R<i64> {
    match datum {
        Datum::Int(n) => n.to_string().parse().map_err(|_| Stop::Budget),
        _ => Err(Stop::Error),
    }
}

fn boolean(datum: &Datum) -> R<bool> {
    match datum {
        Datum::Bool(b) => Ok(*b),
        _ => Err(Stop::Error),
    }
}

fn members(datum: Datum) -> R<Vec<Datum>> {
    match datum {
        Datum::Set(items) => Ok(items),
        _ => Err(Stop::Error),
    }
}

/// The graph of a function, record or tuple.
fn graph(datum: &Datum) -> R<Vec<(Datum, Datum)>> {
    Ok(match datum {
        Datum::Tuple(items) => items
            .iter()
            .zip(1..)
            .map(|(x, at)| (int(at), x.clone()))
            .collect(),
        Datum::Record(fields) => fields
            .iter()
            .map(|(k, x)| (Datum::Str(k.clone()), x.clone()))
            .collect(),
        Datum::Function(pairs) => pairs.clone(),
        _ => return Err(Stop::Error),
    })
}

/// `a = b` as TLC compares: values of different kinds raise an error unless
/// one of them is a model value.
fn equal(a: &Datum, b: &Datum) -> R<bool> {
    use Datum as D;
    Ok(match (a, b) {
        (D::Model(_), _) | (_, D::Model(_)) => a == b,
        (D::Bool(x), D::Bool(y)) => x == y,
        (D::Int(x), D::Int(y)) => x == y,
        (D::Str(x), D::Str(y)) => x == y,
        (D::Set(x), D::Set(y)) => x.len() == y.len() && included(x, y)? && included(y, x)?,
        (
            D::Tuple(_) | D::Record(_) | D::Function(_),
            D::Tuple(_) | D::Record(_) | D::Function(_),
        ) => {
            let (x, y) = (graph(a)?, graph(b)?);
            if x.len() != y.len() {
                return Ok(false);
            }
            // Keys of different kinds do not compare.
            for ((key, _), (other, _)) in x.iter().zip(&y) {
                if !equal(key, other)? {
                    return Ok(false);
                }
            }
            for (key, value) in &x {
                let Some(other) = at(&y, key)? else {
                    return Ok(false);
                };
                if !equal(value, &y[other].1)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => return Err(Stop::Error),
    })
}

/// The position of `key` in a function's graph.
fn at(pairs: &[(Datum, Datum)], key: &Datum) -> R<Option<usize>> {
    if let Some(found) = pairs.iter().position(|p| p.0 == *key) {
        return Ok(Some(found));
    }
    for (other, _) in pairs {
        if equal(key, other)? {
            return Ok(None);
        }
    }
    Ok(None)
}

/// The value of a function at `key`.
fn apply(function: &Datum, key: &Datum) -> R<Datum> {
    let mut pairs = graph(function)?;
    let found = at(&pairs, key)?.ok_or(Stop::Error)?;
    Ok(pairs.swap_remove(found).1)
}

/// The set of `items`. TLC sorts a set's members, so they must compare.
fn set_of(items: Vec<Datum>) -> R<Datum> {
    for pair in items.windows(2) {
        equal(&pair[0], &pair[1])?;
    }
    let set = Datum::set(items);
    if let Datum::Set(sorted) = &set {
        for pair in sorted.windows(2) {
            equal(&pair[0], &pair[1])?;
        }
    }
    Ok(set)
}

/// Whether `x` is one of `set`.
fn among(x: &Datum, set: &[Datum]) -> R<bool> {
    if set.contains(x) {
        return Ok(true);
    }
    for y in set {
        if equal(x, y)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn included(x: &[Datum], y: &[Datum]) -> R<bool> {
    for item in x {
        if !among(item, y)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn function(pairs: Vec<(Datum, Datum)>) -> R<Datum> {
    Datum::function(pairs).ok_or(Stop::Error)
}

impl Run<'_> {
    fn term(&self, id: TermId) -> R<Term> {
        self.system
            .terms
            .get(id)
            .cloned()
            .ok_or(Stop::Term("dangling term"))
    }

    fn truth(&mut self, id: TermId, env: &Binds) -> R<bool> {
        let value = self.eval(id, env)?;
        self.note(id, boolean(&value))
    }

    fn integer(&mut self, id: TermId, env: &Binds) -> R<i64> {
        let value = self.eval(id, env)?;
        self.note(id, number(&value))
    }

    fn set(&mut self, id: TermId, env: &Binds) -> R<Vec<Datum>> {
        let value = self.eval(id, env)?;
        self.note(id, members(value))
    }

    /// Records `id` as the term of the first error.
    fn note<T>(&mut self, id: TermId, outcome: R<T>) -> R<T> {
        if matches!(outcome, Err(Stop::Error)) {
            self.failed.get_or_insert(id);
        }
        outcome
    }

    fn all(&mut self, ids: &[TermId], env: &Binds) -> R<Vec<Datum>> {
        ids.iter().map(|id| self.eval(*id, env)).collect()
    }

    fn member(&mut self, x: &Datum, set: TermId, env: &Binds) -> R<bool> {
        Ok(match self.term(set)? {
            Term::Infinite(Infinite::Nat) => !matches!(x, Datum::Model(_)) && number(x)? >= 0,
            Term::Infinite(Infinite::Int) => {
                if matches!(x, Datum::Model(_)) {
                    false
                } else {
                    number(x)?;
                    true
                }
            }
            Term::Infinite(Infinite::Str) => matches!(x, Datum::Str(_)),
            Term::Infinite(Infinite::Seq(of)) => match x {
                Datum::Tuple(items) => {
                    let of = self.set(of, env)?;
                    included(items, &of)?
                }
                _ => false,
            },
            _ => among(x, &self.set(set, env)?)?,
        })
    }

    fn with(&mut self, id: TermId, env: &Binds, bind: BindId, value: Datum) -> R<Datum> {
        let mut inner = env.clone();
        inner.insert(bind, value);
        self.eval(id, &inner)
    }

    fn eval(&mut self, id: TermId, env: &Binds) -> R<Datum> {
        let value = self.eval_term(id, env);
        self.note(id, value)
    }

    fn eval_term(&mut self, id: TermId, env: &Binds) -> R<Datum> {
        self.steps += 1;
        if self.steps > STEPS {
            return Err(Stop::Budget);
        }
        Ok(match self.term(id)? {
            Term::Const(datum) => datum,
            Term::Read {
                var,
                frame: Frame::Current,
            } => usize::try_from(var.0)
                .ok()
                .and_then(|at| self.current.get(at))
                .cloned()
                .ok_or(Stop::Term("read without a state"))?,
            Term::Read { .. } => return Err(Stop::Term("next-state read")),
            Term::Bound(bind) => env.get(&bind).cloned().ok_or(Stop::Term("unbound name"))?,
            Term::Not(a) => Datum::Bool(!self.truth(a, env)?),
            Term::And(items) => {
                for item in items {
                    if !self.truth(item, env)? {
                        return Ok(Datum::Bool(false));
                    }
                }
                Datum::Bool(true)
            }
            Term::Or(items) => {
                for item in items {
                    if self.truth(item, env)? {
                        return Ok(Datum::Bool(true));
                    }
                }
                Datum::Bool(false)
            }
            Term::Ite(c, a, b) => {
                let at = if self.truth(c, env)? { a } else { b };
                self.eval(at, env)?
            }
            Term::Eq(a, b) => {
                let (a, b) = (self.eval(a, env)?, self.eval(b, env)?);
                Datum::Bool(equal(&a, &b)?)
            }
            Term::Arith(op, args) => {
                let args = self.all(&args, env)?;
                let v = args.iter().map(number).collect::<R<Vec<_>>>()?;
                let out = match (op, v.as_slice()) {
                    (ArithOp::Add, &[a, b]) => a.checked_add(b),
                    (ArithOp::Sub, &[a, b]) => a.checked_sub(b),
                    (ArithOp::Mul, &[a, b]) => a.checked_mul(b),
                    (ArithOp::Neg, &[a]) => a.checked_neg(),
                    (ArithOp::Div, &[a, b]) => {
                        if b == 0 {
                            return Err(Stop::Error);
                        }
                        let down = a.checked_rem(b) != Some(0) && (a < 0) != (b < 0);
                        a.checked_div(b).map(|q| q - i64::from(down))
                    }
                    (ArithOp::Mod, &[a, b]) => {
                        if b <= 0 {
                            return Err(Stop::Error);
                        }
                        a.checked_rem_euclid(b)
                    }
                    _ => return Err(Stop::Term("arithmetic")),
                };
                int(out.ok_or(Stop::Budget)?)
            }
            Term::SmallerInteger(a, b) => match (self.eval(a, env)?, self.eval(b, env)?) {
                (Datum::Int(a), Datum::Int(b)) => Datum::Bool(a < b),
                _ => Datum::Bool(false),
            },
            Term::Compare(op, a, b) => {
                let (a, b) = (self.integer(a, env)?, self.integer(b, env)?);
                Datum::Bool(match op {
                    CmpOp::Lt => a < b,
                    CmpOp::Le => a <= b,
                    CmpOp::Gt => a > b,
                    CmpOp::Ge => a >= b,
                })
            }
            Term::Tuple(items) => Datum::Tuple(self.all(&items, env)?),
            Term::Record(fields) => {
                let mut out = Vec::new();
                for (name, x) in fields {
                    out.push((name, self.eval(x, env)?));
                }
                Datum::record(out).ok_or(Stop::Error)?
            }
            Term::Field(record, name) => {
                let record = self.eval(record, env)?;
                apply(&record, &Datum::Str(name))?
            }
            Term::Lambda { bind, domain, body } => {
                let mut pairs = Vec::new();
                for x in self.set(domain, env)? {
                    pairs.push((x.clone(), self.with(body, env, bind, x)?));
                }
                function(pairs)?
            }
            Term::Apply(f, x) => {
                let (f, x) = (self.eval(f, env)?, self.eval(x, env)?);
                apply(&f, &x)?
            }
            Term::Except(f, x, value) => {
                let (f, x) = (self.eval(f, env)?, self.eval(x, env)?);
                let mut pairs = graph(&f)?;
                if let Some(found) = at(&pairs, &x)? {
                    pairs[found].1 = self.eval(value, env)?;
                }
                function(pairs)?
            }
            Term::Domain(f) => {
                let f = self.eval(f, env)?;
                Datum::set(graph(&f)?.into_iter().map(|p| p.0).collect())
            }
            Term::Enumerate(items) => {
                let mut out = Vec::new();
                for (guard, x) in items {
                    if self.truth(guard, env)? {
                        out.push(self.eval(x, env)?);
                    }
                }
                set_of(out)?
            }
            Term::Interval(a, b) => {
                let (a, b) = (self.integer(a, env)?, self.integer(b, env)?);
                if b.saturating_sub(a) > 5_000 {
                    return Err(Stop::Budget);
                }
                Datum::set((a..=b).map(int).collect())
            }
            Term::PowerSet(base) => {
                let base = self.set(base, env)?;
                if base.len() > 12 {
                    return Err(Stop::Budget);
                }
                Datum::set(
                    (0..1_u32 << base.len())
                        .map(|mask| {
                            Datum::set(
                                base.iter()
                                    .enumerate()
                                    .filter(|(at, _)| mask >> at & 1 == 1)
                                    .map(|(_, x)| x.clone())
                                    .collect(),
                            )
                        })
                        .collect(),
                )
            }
            Term::FunctionSet(domain, range) => {
                let (keys, values) = (self.set(domain, env)?, self.set(range, env)?);
                let mut all = vec![Vec::new()];
                for key in &keys {
                    let mut next = Vec::new();
                    for f in &all {
                        for value in &values {
                            let mut g: Vec<(Datum, Datum)> = Vec::clone(f);
                            g.push((key.clone(), value.clone()));
                            next.push(g);
                        }
                        if next.len() > MEMBERS {
                            return Err(Stop::Budget);
                        }
                    }
                    all = next;
                }
                Datum::set(all.into_iter().map(function).collect::<R<_>>()?)
            }
            Term::Filter { bind, domain, keep } => {
                let mut out = Vec::new();
                for x in self.set(domain, env)? {
                    if boolean(&self.with(keep, env, bind, x.clone())?)? {
                        out.push(x);
                    }
                }
                set_of(out)?
            }
            Term::Map { binds, body } | Term::Product { binds, body } => {
                let mut envs = vec![env.clone()];
                for (bind, domain) in binds {
                    let mut next = Vec::new();
                    for outer in &envs {
                        for x in self.set(domain, outer)? {
                            let mut inner = outer.clone();
                            inner.insert(bind, x);
                            next.push(inner);
                        }
                        if next.len() > MEMBERS {
                            return Err(Stop::Budget);
                        }
                    }
                    envs = next;
                }
                let mut out = Vec::new();
                for inner in &envs {
                    out.push(self.eval(body, inner)?);
                }
                set_of(out)?
            }
            Term::SetOp(op, a, b) => {
                let (a, b) = (self.set(a, env)?, self.set(b, env)?);
                let mut out = Vec::new();
                match op {
                    SetOp::Union => out.extend(a.into_iter().chain(b)),
                    SetOp::Intersect | SetOp::Difference => {
                        for x in a {
                            if among(&x, &b)? == (op == SetOp::Intersect) {
                                out.push(x);
                            }
                        }
                    }
                }
                set_of(out)?
            }
            Term::BigUnion(sets) => {
                let mut out = Vec::new();
                for inner in self.set(sets, env)? {
                    out.extend(members(inner)?);
                }
                set_of(out)?
            }
            Term::Member(x, set) => {
                let x = self.eval(x, env)?;
                Datum::Bool(self.member(&x, set, env)?)
            }
            Term::Subset(a, b) => {
                let members = self.set(a, env)?;
                // TLC builds the right side even when nothing is looked up.
                if members.is_empty()
                    && !matches!(self.system.terms.get(b), Some(Term::Infinite(_)))
                {
                    self.set(b, env)?;
                }
                for x in members {
                    if !self.member(&x, b, env)? {
                        return Ok(Datum::Bool(false));
                    }
                }
                Datum::Bool(true)
            }
            Term::Cardinality(set) => {
                int(i64::try_from(self.set(set, env)?.len()).map_err(|_| Stop::Budget)?)
            }
            Term::Seq(op, args) => {
                let args = self.all(&args, env)?;
                let Some(Datum::Tuple(items)) = args.first() else {
                    return Err(Stop::Error);
                };
                match (op, args.get(1)) {
                    (SeqOp::Len, _) => int(i64::try_from(items.len()).map_err(|_| Stop::Budget)?),
                    (SeqOp::Head, _) => items.first().cloned().ok_or(Stop::Error)?,
                    (SeqOp::Tail, _) => Datum::Tuple(items.get(1..).ok_or(Stop::Error)?.to_vec()),
                    (SeqOp::Append, Some(item)) => {
                        let mut items = items.clone();
                        items.push(item.clone());
                        Datum::Tuple(items)
                    }
                    _ => return Err(Stop::Term("sequence operator")),
                }
            }
            Term::Quant {
                kind,
                bind,
                domain,
                body,
            } => {
                let exists = kind == QuantKind::Exists;
                for x in self.set(domain, env)? {
                    if boolean(&self.with(body, env, bind, x)?)? == exists {
                        return Ok(Datum::Bool(exists));
                    }
                }
                Datum::Bool(!exists)
            }
            Term::Choose { bind, domain, body } => {
                let domain = self.set(domain, env)?;
                let ordered = domain.iter().all(|x| matches!(x, Datum::Int(_)));
                let mut found = None;
                for x in domain {
                    if boolean(&self.with(body, env, bind, x.clone())?)? {
                        if ordered {
                            return Ok(x);
                        }
                        if found.replace(x).is_some() {
                            return Err(Stop::Term("CHOOSE with several witnesses"));
                        }
                    }
                }
                found.ok_or(Stop::Error)?
            }
            Term::Infinite(_) => return Err(Stop::Term("infinite set as a value")),
            Term::Before(..) | Term::Fold { .. } => return Err(Stop::Term("order or fold")),
        })
    }

    /// The successors of the current state along `branch` from choice `at`.
    fn branch(
        &mut self,
        branch: &Branch,
        at: usize,
        env: &Binds,
        out: &mut Vec<Vec<Datum>>,
    ) -> R<()> {
        for fault in &branch.faults {
            if usize::try_from(fault.after).is_ok_and(|after| after == at)
                && self.truth(fault.when, env)?
            {
                return Err(Stop::Error);
            }
        }
        let Some(choice) = branch.choices.get(at) else {
            if self.truth(branch.guard, env)? {
                let mut state = Vec::new();
                for (var, update) in branch.updates.iter().enumerate() {
                    state.push(match update {
                        Update::Unchanged => self
                            .current
                            .get(var)
                            .cloned()
                            .ok_or(Stop::Term("UNCHANGED without a state"))?,
                        Update::Assign(term) => self.eval(*term, env)?,
                    });
                }
                out.push(state);
            }
            return Ok(());
        };
        let failed = self.failed;
        let domain = match self.set(choice.domain, env) {
            // No value where the guard is false: no members (see `Branch`).
            Err(Stop::Error) if matches!(self.truth(branch.guard, env), Ok(false)) => {
                self.failed = failed;
                Vec::new()
            }
            other => other?,
        };
        for x in domain {
            let mut inner = env.clone();
            inner.insert(choice.bind, x);
            self.branch(branch, at + 1, &inner, out)?;
        }
        Ok(())
    }

    fn predicate(&mut self, predicate: &Predicate) -> R<bool> {
        let env = Binds::new();
        for fault in &predicate.faults {
            if self.truth(fault.when, &env)? {
                return Err(Stop::Error);
            }
        }
        self.truth(predicate.holds, &env)
    }
}

/// A breadth-first search in TLC's order of checks.
struct Search<'a> {
    run: Run<'a>,
    seen: HashSet<Vec<Datum>>,
    queue: VecDeque<(Vec<Datum>, u64)>,
    generated: u64,
}

impl Search<'_> {
    /// Takes in a generated state; the answer is a violated invariant. A state
    /// outside the constraints is checked, but neither counted nor explored.
    fn admit(&mut self, state: Vec<Datum>, depth: u64) -> R<Option<String>> {
        self.generated += 1;
        if self.seen.contains(&state) {
            return Ok(None);
        }
        let system = self.run.system;
        self.run.current.clone_from(&state);
        self.run.steps = 0;
        let mut inside = true;
        for constraint in &system.constraints {
            inside = inside && self.run.predicate(constraint)?;
        }
        for invariant in &system.invariants {
            if !self.run.predicate(invariant)? {
                return Ok(Some(format!("invariant {}", invariant.name)));
            }
        }
        if inside {
            self.seen.insert(state.clone());
            self.queue.push_back((state, depth));
        }
        Ok(None)
    }

    fn search(&mut self) -> R<String> {
        let system = self.run.system;
        if system.symmetry.is_some() {
            return Err(Stop::Term("SYMMETRY"));
        }
        for assumption in &system.assumptions {
            // TLC reports an error in an ASSUME as a failed assumption.
            let holds = match self.run.predicate(assumption) {
                Err(Stop::Error) => false,
                other => other?,
            };
            if !holds {
                return Ok("assume-false".to_owned());
            }
        }
        let mut initial = Vec::new();
        for branch in &system.init {
            self.run.steps = 0;
            self.run.branch(branch, 0, &Binds::new(), &mut initial)?;
        }
        for state in initial {
            if let Some(violation) = self.admit(state, 1)? {
                return Ok(violation);
            }
        }
        let mut deepest = u64::from(self.generated > 0);
        while let Some((state, depth)) = self.queue.pop_front() {
            deepest = deepest.max(depth);
            let mut moved = false;
            for branch in system.actions.iter().flat_map(|action| &action.branches) {
                self.run.current.clone_from(&state);
                self.run.steps = 0;
                let mut next = Vec::new();
                self.run.branch(branch, 0, &Binds::new(), &mut next)?;
                for successor in next {
                    moved = true;
                    if let Some(violation) = self.admit(successor, depth + 1)? {
                        return Ok(violation);
                    }
                }
            }
            if !moved && system.check_deadlock {
                return Ok("deadlock".to_owned());
            }
            if self.seen.len() > STATES || self.generated > GENERATED {
                return Err(Stop::Budget);
            }
        }
        Ok(format!(
            "ok distinct={} generated={} depth={deepest}",
            self.seen.len(),
            self.generated
        ))
    }
}

fn check(module: &str, config: &str) -> Result<String, String> {
    let analysis = dive_api::dive_sema::analyze_file(
        std::path::Path::new(module),
        &dive_api::dive_sema::Options::default(),
    )
    .map_err(|_| "frontend".to_owned())?;
    let config = std::fs::read_to_string(config).map_err(|error| error.to_string())?;
    let input = symbolic::export(&analysis, &config, InputFormat::Safety, Profile::Default)
        .map_err(|error| format!("export: {}", error.message()))?;
    let system = dive_symbolic::lower::lower(&input).map_err(|unsupported| unsupported.detail)?;
    let mut search = Search {
        run: Run {
            system: &system,
            current: Vec::new(),
            steps: 0,
            failed: None,
        },
        seen: HashSet::new(),
        queue: VecDeque::new(),
        generated: 0,
    };
    let outcome = search.search();
    if let Some(term) = search.run.failed.and_then(|id| system.terms.get(id)) {
        eprintln!("first error in {term:?}");
    }
    Ok(match outcome {
        Ok(answer) => answer,
        Err(Stop::Error) => "eval-error".to_owned(),
        Err(Stop::Budget) => "budget".to_owned(),
        Err(Stop::Term(term)) => format!("refused interpreter: {term}"),
    })
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [module, config] = args.as_slice() else {
        eprintln!("usage: symbolic_lowering MODULE.tla MODEL.cfg");
        std::process::exit(2);
    };
    let answer = check(module, config)
        .unwrap_or_else(|detail| format!("refused {}", detail.replace('\n', " ")));
    println!("R {answer}");
}
