//! Which bindings tell two random calls at one place apart (#1471).
//!
//! A drawing deadlock's replay gives each place one value
//! ([`crate::choices`]), which is sound whatever the calls share but cannot
//! reproduce two different results at one place. For a place reached only
//! through `\E`/`\A` quantifiers over pure domains and the parameters of a
//! `RECURSIVE` top-level operator whose every application passes pure
//! arguments, the values of those bound variables identify the evaluation:
//! a `LET` the generator evaluates again keeps them, a new binding of the
//! variable or a new recursion depth changes them. Such a place is keyed by
//! its bindings; every other place keeps one value.
//!
//! Places stay keyed by place alone inside set constructors, functions,
//! `CHOOSE`, `LAMBDA`s, `LET` operators, instance substitutions and
//! `ENABLED`, and in a model with any configuration substitution (`<-`):
//! how many draws those make is not settled (`docs/open-questions.md`).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use dive_eval::ConstBinding;
use dive_ir::{
    Arg, DefId, DefScope, Effects, Expr, ExprId, Ir, Level, OpRef, QuantKind, Slot, StdOp,
};
use dive_model::Model;

/// The binding slots of each keyed place.
pub(crate) type Scopes = HashMap<ExprId, Arc<[Slot]>>;

/// The keyed places of `model`.
pub(crate) fn scopes(model: &Model) -> Scopes {
    let ir = &model.ir;
    let substituted = (0..ir.defs().len()).any(|index| {
        u32::try_from(index).map_or(true, |index| {
            let id = DefId(index);
            model.evaluator.redirected(id) != id
        })
    }) || (0..ir.consts().len()).any(|index| {
        u32::try_from(index).map_or(true, |index| {
            matches!(
                model.evaluator.constant_binding(dive_ir::ConstId(index)),
                Some(ConstBinding::Def(_))
            )
        })
    });
    if substituted {
        return Scopes::new();
    }
    let mut recursive: HashSet<DefId> = (0..ir.defs().len())
        .filter_map(|index| u32::try_from(index).ok().map(DefId))
        .filter(|&d| {
            let def = ir.def(d);
            def.recursive && !def.params.is_empty() && def.params.iter().all(|p| p.arity == 0)
        })
        .collect();
    loop {
        let mut walk = Walk {
            ir,
            recursive: &recursive,
            sites: HashMap::new(),
            clean_calls: HashSet::new(),
        };
        for index in 0..ir.defs().len() {
            let Ok(index) = u32::try_from(index) else {
                return Scopes::new();
            };
            let d = DefId(index);
            let def = ir.def(d);
            if !matches!(def.scope, DefScope::TopLevel)
                || def.module != ir.root()
                || def.source.is_some()
                || def.std.is_some()
            {
                continue;
            }
            if def.params.is_empty() {
                walk.visit(def.body, &[]);
            } else if recursive.contains(&d) {
                let params: Vec<Slot> = (0..def.params.len())
                    .filter_map(|k| u32::try_from(k).ok().map(Slot))
                    .collect();
                walk.visit(def.body, &params);
            }
        }
        let calls = walk.clean_calls;
        let sites = walk.sites;
        let kept: HashSet<DefId> = recursive
            .iter()
            .copied()
            .filter(|&d| applied_purely(ir, d, &calls))
            .collect();
        if kept == recursive {
            return sites
                .into_iter()
                .filter_map(|(site, scope)| scope.filter(|s| !s.is_empty()).map(|s| (site, s)))
                .collect();
        }
        recursive = kept;
    }
}

/// Every reference to `d` is an application the walk reached in a keyed
/// position, with pure arguments.
fn applied_purely(ir: &Ir, d: DefId, clean: &HashSet<ExprId>) -> bool {
    (0..ir.nodes().len()).all(|index| {
        let Ok(index) = u32::try_from(index) else {
            return false;
        };
        let e = ExprId(index);
        let expr = &ir.node(e).expr;
        let refers = expr
            .op_refs()
            .iter()
            .any(|r| matches!(r, OpRef::Def(x) if *x == d));
        if !refers {
            return true;
        }
        let Expr::Apply {
            callee: OpRef::Def(x),
            args,
        } = expr
        else {
            return false;
        };
        *x == d
            && clean.contains(&e)
            && args.iter().all(|a| match a {
                Arg::Expr { expr, .. } => pure(ir, *expr),
                Arg::Op { .. } => false,
            })
    })
}

/// State level at most, and no effect a binding's value could depend on.
fn pure(ir: &Ir, e: ExprId) -> bool {
    let node = ir.node(e);
    let effects = Effects::IMPURE
        .union(Effects::LIVE_TLCGET)
        .union(Effects::OPEN);
    matches!(node.level, Level::Constant | Level::State) && !node.effects.intersects(effects)
}

fn random(op: StdOp) -> bool {
    matches!(
        op,
        StdOp::TlcRandomElement
            | StdOp::RandomizationRandomSubset
            | StdOp::RandomizationRandomSetOfSubsets
    )
}

struct Walk<'a> {
    ir: &'a Ir,
    recursive: &'a HashSet<DefId>,
    /// Each random place reached, with its scope; `None` when reached twice
    /// with different scopes.
    sites: HashMap<ExprId, Option<Arc<[Slot]>>>,
    /// Applications of a candidate recursive operator reached in a keyed
    /// position.
    clean_calls: HashSet<ExprId>,
}

impl Walk<'_> {
    fn visit(&mut self, e: ExprId, scope: &[Slot]) {
        let ir = self.ir;
        match &ir.node(e).expr {
            Expr::Quant { kind, bounds, body } => {
                let mut inner = scope.to_vec();
                let mut keyed = matches!(kind, QuantKind::Exists | QuantKind::Forall);
                for b in bounds {
                    match b.domain {
                        Some(domain) => {
                            self.visit(domain, scope);
                            keyed &= pure(ir, domain);
                        }
                        None => keyed = false,
                    }
                    inner.extend(b.vars.iter().copied());
                }
                if keyed {
                    self.visit(*body, &inner);
                }
            }
            Expr::SetFilter { .. }
            | Expr::SetMap { .. }
            | Expr::FcnCons { .. }
            | Expr::RecFcn { .. }
            | Expr::TemporalQuant { .. }
            | Expr::Subst { .. }
            | Expr::Enabled(_) => {}
            Expr::Let { defs, body } => {
                for &d in defs {
                    if matches!(ir.def(d).scope, DefScope::LetValue { .. }) {
                        self.visit(ir.def(d).body, scope);
                    }
                }
                self.visit(*body, scope);
            }
            expr @ Expr::Apply { callee, .. } => {
                match callee {
                    OpRef::Std(op) if random(*op) => self.site(e, scope),
                    OpRef::Def(d) if ir.def(*d).std.is_some_and(random) => self.site(e, scope),
                    OpRef::Def(d) if self.recursive.contains(d) => {
                        self.clean_calls.insert(e);
                    }
                    _ => {}
                }
                expr.for_each_child(|child| self.visit(child, scope));
            }
            expr => expr.for_each_child(|child| self.visit(child, scope)),
        }
    }

    fn site(&mut self, e: ExprId, scope: &[Slot]) {
        let scope: Arc<[Slot]> = scope.into();
        self.sites
            .entry(e)
            .and_modify(|s| {
                if s.as_ref() != Some(&scope) {
                    *s = None;
                }
            })
            .or_insert(Some(scope));
    }
}
