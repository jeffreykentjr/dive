//! Exact replay for one-variable integer quantifiers on concrete rows.
//!
//! Never asks a solver or trusts a witness from the search. Every comparison
//! is determined by the sign of a*n+b. Its truth is constant between roots,
//! so testing the floor of each root and its neighbors covers every integer
//! cell, including singleton equalities and both unbounded tails. Zero covers
//! constant predicates and the boundary of Nat. Unsupported syntax or checked
//! arithmetic failure declines the proof.

use crate::State;
use dive_eval::{St, StateRef};
use dive_ir::{
    Arg, BuiltinOp, DefId, DefScope, Expr, ExprId, JunctionKind, OpRef, QuantKind, Slot, StdOp as S,
};
use dive_model::{Model, Pred};
use dive_value::Value;

#[derive(Clone, Copy)]
struct Linear(i128, i128);

impl Linear {
    fn add(self, rhs: Self) -> Option<Self> {
        Some(Self(self.0.checked_add(rhs.0)?, self.1.checked_add(rhs.1)?))
    }

    fn scale(self, k: i128) -> Option<Self> {
        Some(Self(self.0.checked_mul(k)?, self.1.checked_mul(k)?))
    }

    fn difference(self, rhs: Self) -> Option<Self> {
        self.add(rhs.scale(-1)?)
    }
}

enum Relation {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

struct Test(Linear, Relation);

impl Test {
    fn holds(&self, n: i128) -> Option<bool> {
        let Linear(a, b) = self.0;
        let delta = a.checked_mul(n)?.checked_add(b)?;
        Some(match self.1 {
            Relation::Eq => delta == 0,
            Relation::Ne => delta != 0,
            Relation::Lt => delta < 0,
            Relation::Le => delta <= 0,
            Relation::Gt => delta > 0,
            Relation::Ge => delta >= 0,
        })
    }
}

fn decide(tests: &[Test], natural: bool, universal: bool) -> Option<bool> {
    let mut samples = vec![0];
    for Test(Linear(a, b), _) in tests {
        if *a != 0 {
            let root = if *a > 0 {
                b.checked_neg()?.checked_div_euclid(*a)?
            } else {
                b.checked_div_euclid(a.checked_neg()?)?
            };
            samples.extend([root.checked_sub(1)?, root, root.checked_add(1)?]);
        }
    }
    for n in samples {
        if natural && n < 0 {
            continue;
        }
        let mut holds = true;
        for test in tests {
            holds &= test.holds(n)?;
        }
        if holds != universal {
            return Some(holds);
        }
    }
    Some(universal)
}

enum Target<'a> {
    State,
    Step(&'a State),
    Enabled,
}

struct Proof<'a> {
    model: &'a Model,
    source: &'a State,
    target: Target<'a>,
    slot: Slot,
    remaining: usize,
    assigned: bool,
    tests: Vec<Test>,
}

fn direct(m: &Model, id: DefId) -> bool {
    m.evaluator.redirected(id) == id && !m.evaluator.is_value_override(id)
}

fn op(m: &Model, callee: &OpRef) -> Option<S> {
    match callee {
        OpRef::Std(s) => Some(*s),
        OpRef::Def(d) if direct(m, *d) => m.ir.def(*d).std,
        _ => None,
    }
}

fn natural(m: &Model, id: ExprId) -> Option<bool> {
    let domain = match m.ir.expr(id) {
        Expr::Def(d) if direct(m, *d) => m.ir.def(*d).std?,
        Expr::Apply { callee, args } if args.is_empty() => op(m, callee)?,
        _ => return None,
    };
    match domain {
        S::NaturalsNat | S::IntegersNat => Some(true),
        S::IntegersInt => Some(false),
        _ => None,
    }
}

fn quantifier(m: &Model, mut id: ExprId) -> Option<&Expr> {
    for _ in 0..16 {
        let d = match m.ir.expr(id) {
            e @ Expr::Quant { .. } => return Some(e),
            Expr::Def(d) => *d,
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } if args.is_empty() => *d,
            _ => return None,
        };
        let def = m.ir.def(d);
        if !direct(m, d)
            || def.recursive
            || def.std.is_some()
            || !def.params.is_empty()
            || !matches!(def.scope, DefScope::TopLevel)
        {
            return None;
        }
        id = def.body;
    }
    None
}

fn prime(m: &Model, id: ExprId) -> Option<usize> {
    match m.ir.expr(id) {
        Expr::Var { var, primed: true } => Some(var.index()),
        Expr::Prime(inner) => match m.ir.expr(*inner) {
            Expr::Var { var, primed: false } => Some(var.index()),
            _ => None,
        },
        _ => None,
    }
}

fn integer(row: &State, index: usize) -> Option<Linear> {
    let Value::Int(v) = row.get(index)?.as_ref()? else {
        return None;
    };
    Some(Linear(0, i128::from(*v)))
}

impl Proof<'_> {
    fn bound(&self, id: ExprId) -> bool {
        matches!(self.model.ir.expr(id),Expr::Local(r) if r.up==0 && r.slot==self.slot)
    }

    fn linear(&mut self, id: ExprId, depth: usize) -> Option<Linear> {
        self.remaining = self.remaining.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        if self.bound(id) {
            return Some(Linear(1, 0));
        }
        if let Some(index) = prime(self.model, id) {
            let Target::Step(row) = self.target else {
                return None;
            };
            return integer(row, index);
        }
        let m = self.model;
        match m.ir.expr(id) {
            Expr::Num(n) => Some(Linear(0, i128::from(n.parse::<i64>().ok()?))),
            Expr::Var { var, primed: false } => integer(self.source, var.index()),
            Expr::Apply { callee, args } => {
                let operator = op(m, callee)?;
                let [Arg::Expr { expr: x, .. }, rest @ ..] = args.as_ref() else {
                    return None;
                };
                let x = self.linear(*x, depth)?;
                if rest.is_empty() && operator == S::IntegersNeg {
                    return x.scale(-1);
                }
                let [Arg::Expr { expr: y, .. }] = rest else {
                    return None;
                };
                let y = self.linear(*y, depth)?;
                match operator {
                    S::NaturalsPlus | S::IntegersPlus => x.add(y),
                    S::NaturalsMinus | S::IntegersMinus => x.difference(y),
                    S::NaturalsTimes | S::IntegersTimes if x.0 == 0 => y.scale(x.1),
                    S::NaturalsTimes | S::IntegersTimes if y.0 == 0 => x.scale(y.1),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn conjunction(&mut self, id: ExprId, depth: usize) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        let m = self.model;
        let (relation, lhs, rhs) = match m.ir.expr(id) {
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            }
            | Expr::Builtin {
                op: BuiltinOp::And,
                args: items,
            } => {
                for &item in items {
                    self.conjunction(item, depth)?;
                }
                return Some(());
            }
            Expr::Builtin { op, args } => {
                let &[x, y] = args.as_ref() else {
                    return None;
                };
                if matches!(self.target, Target::Enabled)
                    && *op == BuiltinOp::Eq
                    && prime(m, x) == Some(0)
                    && self.bound(y)
                    && !self.assigned
                {
                    self.assigned = true;
                    return Some(());
                }
                let relation = match op {
                    BuiltinOp::Eq => Relation::Eq,
                    BuiltinOp::Neq => Relation::Ne,
                    _ => return None,
                };
                (relation, x, y)
            }
            Expr::Apply { callee, args } => {
                let [Arg::Expr { expr: x, .. }, Arg::Expr { expr: y, .. }] = args.as_ref() else {
                    return None;
                };
                let relation = match op(m, callee)? {
                    S::NaturalsLt | S::IntegersLt => Relation::Lt,
                    S::NaturalsLeq | S::IntegersLeq => Relation::Le,
                    S::NaturalsGt | S::IntegersGt => Relation::Gt,
                    S::NaturalsGeq | S::IntegersGeq => Relation::Ge,
                    _ => return None,
                };
                (relation, *x, *y)
            }
            _ => return None,
        };
        let difference = self
            .linear(lhs, depth)?
            .difference(self.linear(rhs, depth)?)?;
        self.tests.push(Test(difference, relation));
        Some(())
    }
}

fn prove(m: &Model, pred: &Pred, source: &State, target: Target<'_>) -> Option<bool> {
    if m.evaluator.options().ctx != dive_value::Ctx::dive()
        || pred.scope.has_substitutions()
        || m.has_runtime_names()
        || m.evaluator.scope_has_effects(&pred.scope)
    {
        return None;
    }
    let Expr::Quant { kind, bounds, body } = quantifier(m, pred.expr)? else {
        return None;
    };
    let [bound] = bounds.as_ref() else {
        return None;
    };
    let &[slot] = bound.vars.as_ref() else {
        return None;
    };
    if bound.tuple || *kind == QuantKind::Choose {
        return None;
    }
    // Direct standard references can still see a configured override.
    for (i, d) in m.ir.defs().iter().enumerate() {
        if d.std.is_some() && !direct(m, DefId(u32::try_from(i).ok()?)) {
            return None;
        }
    }
    let natural = natural(m, bound.domain?)?;
    let enabled = matches!(target, Target::Enabled);
    if enabled && (*kind != QuantKind::Exists || m.ir.vars().len() != 1) {
        return None;
    }
    let mut proof = Proof {
        model: m,
        source,
        target,
        slot,
        remaining: 512,
        assigned: false,
        tests: Vec::new(),
    };
    proof.conjunction(*body, 48)?;
    if enabled && !proof.assigned {
        return None;
    }
    decide(&proof.tests, natural, *kind == QuantKind::Forall)
}

pub(super) fn holds(m: &Model, pred: &Pred, st: &St) -> Option<bool> {
    let StateRef::Vals(source) = &st.s0 else {
        return None;
    };
    let target = match &st.s1 {
        StateRef::Vals(row) => Target::Step(row),
        StateRef::Empty | StateRef::Null => Target::State,
        StateRef::Named(_) => return None,
    };
    prove(m, pred, source, target)
}

pub(super) fn enabled(m: &Model, pred: &Pred, source: &State) -> Option<bool> {
    prove(m, pred, source, Target::Enabled)
}

#[cfg(test)]
mod tests {
    use super::{Linear, Relation, Test, decide};

    #[test]
    fn affine_partitions_match_exhaustive_small_bounds() {
        let mut seed = 259_u32;
        let mut draw = |limit| {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            (seed >> 8) % limit
        };
        for _ in 0..2048 {
            let tests = std::array::from_fn::<_, 3, _>(|_| {
                let a = i128::from(draw(13)) - 6;
                let b = i128::from(draw(41)) - 20;
                let rel = match draw(6) {
                    0 => Relation::Eq,
                    1 => Relation::Ne,
                    2 => Relation::Le,
                    3 => Relation::Lt,
                    4 => Relation::Ge,
                    _ => Relation::Gt,
                };
                Test(Linear(a, b), rel)
            });
            // Every nonconstant root is in [-20, 20]. Values at ±21
            // represent both infinite tails, even for strict inequalities.
            let holds = |n| tests.iter().all(|t| t.holds(n) == Some(true));
            for natural in [false, true] {
                let mut domain = (if natural { 0 } else { -21 })..=21;
                assert_eq!(
                    decide(&tests, natural, false),
                    Some(domain.clone().any(holds))
                );
                assert_eq!(decide(&tests, natural, true), Some(domain.all(holds)));
            }
        }
    }

    #[test]
    fn out_of_range_partition_arithmetic_declines() {
        let huge = Test(Linear(-1, i128::MAX), Relation::Eq);
        assert_eq!(decide(&[huge], false, false), None);
        assert!(Linear(i128::MAX, 0).scale(2).is_none());
    }
}
