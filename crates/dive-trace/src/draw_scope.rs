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
    let candidates: HashSet<DefId> = (0..ir.defs().len())
        .filter_map(|index| u32::try_from(index).ok().map(DefId))
        .filter(|&d| {
            let def = ir.def(d);
            def.recursive && !def.params.is_empty() && def.params.iter().all(|p| p.arity == 0)
        })
        .collect();
    let Some((roots, own)) = reaches(ir, &candidates) else {
        return Scopes::new();
    };
    // A candidate is kept while every reference to it is an application
    // with pure arguments that some kept body reaches in a keyed position.
    let mut users: HashMap<ExprId, Vec<DefId>> = HashMap::new();
    let mut refs: HashMap<DefId, Vec<ExprId>> = HashMap::new();
    let mut work: Vec<DefId> = Vec::new();
    for index in 0..ir.nodes().len() {
        let Ok(index) = u32::try_from(index) else {
            return Scopes::new();
        };
        let e = ExprId(index);
        let expr = &ir.node(e).expr;
        for r in expr.op_refs() {
            let OpRef::Def(d) = r else { continue };
            if !candidates.contains(d) {
                continue;
            }
            users.entry(e).or_default().push(*d);
            refs.entry(*d).or_default().push(e);
            if !applied_purely(ir, *d, expr) {
                work.push(*d);
            }
        }
    }
    let mut reached: HashMap<ExprId, usize> = HashMap::new();
    for reach in roots.iter().chain(own.values()) {
        for &e in &reach.clean {
            *reached.entry(e).or_default() += 1;
        }
    }
    work.extend(
        refs.iter()
            .filter_map(|(&d, es)| es.iter().any(|e| !reached.contains_key(e)).then_some(d)),
    );
    let mut kept = candidates;
    while let Some(d) = work.pop() {
        if !kept.remove(&d) {
            continue;
        }
        let Some(reach) = own.get(&d) else { continue };
        for e in &reach.clean {
            let Some(count) = reached.get_mut(e) else {
                continue;
            };
            *count -= 1;
            if *count == 0 {
                reached.remove(e);
                work.extend(users.get(e).into_iter().flatten().copied());
            }
        }
    }
    let mut sites: HashMap<ExprId, Option<Arc<[Slot]>>> = HashMap::new();
    let live = own
        .iter()
        .filter(|(d, _)| kept.contains(d))
        .map(|(_, reach)| reach);
    for reach in roots.iter().chain(live) {
        for (&site, scope) in &reach.sites {
            sites
                .entry(site)
                .and_modify(|s| {
                    if s != scope {
                        *s = None;
                    }
                })
                .or_insert_with(|| scope.clone());
        }
    }
    sites
        .into_iter()
        .filter_map(|(site, scope)| scope.filter(|s| !s.is_empty()).map(|s| (site, s)))
        .collect()
}

/// Each root-module body's walk, once: the zero-arity definitions, always
/// reached, and each candidate's, reached while the candidate is kept.
fn reaches(
    ir: &Ir,
    candidates: &HashSet<DefId>,
) -> Option<(Vec<Reach>, HashMap<DefId, Reach>)> {
    let mut roots = Vec::new();
    let mut own: HashMap<DefId, Reach> = HashMap::new();
    for index in 0..ir.defs().len() {
        let Ok(index) = u32::try_from(index) else {
            return None;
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
            roots.push(Reach::of(ir, candidates, def.body, &[]));
        } else if candidates.contains(&d) {
            let params: Vec<Slot> = (0..def.params.len())
                .filter_map(|k| u32::try_from(k).ok().map(Slot))
                .collect();
            own.insert(d, Reach::of(ir, candidates, def.body, &params));
        }
    }
    Some((roots, own))
}

/// What one body's walk reached.
struct Reach {
    /// Applications of a candidate reached in a keyed position.
    clean: HashSet<ExprId>,
    /// Each random place reached, with its scope; `None` when reached twice
    /// with different scopes.
    sites: HashMap<ExprId, Option<Arc<[Slot]>>>,
}

impl Reach {
    fn of(ir: &Ir, candidates: &HashSet<DefId>, body: ExprId, scope: &[Slot]) -> Self {
        let mut walk = Walk {
            ir,
            recursive: candidates,
            sites: HashMap::new(),
            clean_calls: HashSet::new(),
        };
        walk.visit(body, scope);
        Self {
            clean: walk.clean_calls,
            sites: walk.sites,
        }
    }
}

/// `expr`, which refers to `d`, is an application of `d` with pure
/// arguments.
fn applied_purely(ir: &Ir, d: DefId, expr: &Expr) -> bool {
    let Expr::Apply {
        callee: OpRef::Def(x),
        args,
    } = expr
    else {
        return false;
    };
    *x == d
        && args.iter().all(|a| match a {
            Arg::Expr { expr, .. } => pure(ir, *expr),
            Arg::Op { .. } => false,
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
