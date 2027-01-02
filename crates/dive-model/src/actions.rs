//! The initial predicates and the next-state relation as the successor
//! generator's actions (`dive_eval::next`).
//!
//! `dive_ir::actions::split_with_values` builds the tree TLC's `Tool.getActions`
//! walks, with actual value lookups and configuration overrides as redirects;
//! `Evaluator::actions_in` expands it with values (split `\E` domains and
//! inlined arguments evaluated in TLC's empty state) into TLC's action list,
//! numbered after the initial predicates (`Tool.java:225-241`). A next-state
//! relation found under an instance's substitutions is one action, as TLC
//! does not split a `SubstIn` with substitutions.

use std::collections::{BTreeMap, BTreeSet};

use dive_eval::ErrorClass;
use dive_eval::next::Action;
use dive_ir::actions::{ActionName, ActionTree, Split, split_with_values};
use dive_ir::{ConstId, DefId, DefScope, Effects, Expr, Ir, Level, OpRef, StdOp};

use crate::bind::{Binder, R};
use crate::error::BindError;
use crate::tables::Look;

/// How many nodes of the expanded action tree [`Uses`] visits. In a larger
/// tree every name counts as shared.
const MAX_USES: usize = 100_000;

/// The uses of `names` in the expanded action tree.
struct Uses<'a> {
    ir: &'a Ir,
    tree: &'a Split,
    names: &'a BTreeSet<DefId>,
    /// The nodes it may still visit.
    left: usize,
    /// The definitions around the node.
    open: Vec<DefId>,
    /// For each name in scope, the quantifiers around its `LET` and its uses.
    scopes: BTreeMap<DefId, (usize, usize)>,
    shared: BTreeSet<DefId>,
}

impl Uses<'_> {
    /// Visits `node`, which stands inside `loops` split quantifiers.
    fn visit(&mut self, node: &ActionTree, loops: usize) {
        let Some(left) = self.left.checked_sub(1) else {
            return;
        };
        self.left = left;
        match node {
            ActionTree::Disj { children, .. } => {
                for child in children {
                    self.visit(child, loops);
                }
            }
            ActionTree::Exists { body, .. } => self.visit(body, loops + 1),
            ActionTree::Scope { expr, body } => {
                if let Expr::Let { defs, .. } = self.ir.expr(*expr) {
                    for d in defs.iter().filter(|d| self.names.contains(d)) {
                        self.scopes.insert(*d, (loops, 0));
                    }
                }
                self.visit(body, loops);
            }
            ActionTree::Inline { def, .. } => {
                if let Some((around, uses)) = self.scopes.get_mut(def) {
                    *uses += 1;
                    if *uses > 1 || *around != loops {
                        self.shared.insert(*def);
                    }
                }
                let tree = self.tree;
                if let Some(body) = tree.defs.get(def)
                    && !self.open.contains(def)
                {
                    self.open.push(*def);
                    self.visit(body, loops);
                    self.open.pop();
                }
            }
            _ => {}
        }
    }
}

/// Where the `LET` definitions are bound and used.
struct LetUses {
    /// The definition whose body has the `LET`.
    homes: BTreeMap<DefId, DefId>,
    /// The definitions whose bodies use it, once for each use.
    users: BTreeMap<DefId, Vec<DefId>>,
}

impl LetUses {
    fn new(ir: &Ir) -> Self {
        let reads = ir.let_reads();
        let (mut homes, mut users) = (BTreeMap::new(), BTreeMap::<_, Vec<_>>::new());
        for (i, def) in (0..).zip(ir.defs()) {
            if def.std.is_some() {
                continue;
            }
            let user = DefId(i);
            let mut exprs = vec![def.body];
            while let Some(e) = exprs.pop() {
                let expr = ir.expr(e);
                if let Expr::Let { defs, .. } = expr {
                    homes.extend(defs.iter().map(|d| (*d, user)));
                }
                let applied = expr.op_refs().into_iter().filter_map(|op| match op {
                    OpRef::Def(d) => Some(*d),
                    _ => None,
                });
                let named = match expr {
                    Expr::Def(d) => Some(*d),
                    _ => reads.get(e.index()).copied().flatten(),
                };
                for d in applied.chain(named) {
                    users.entry(d).or_default().push(user);
                }
                exprs.extend(expr.children());
            }
        }
        Self { homes, users }
    }

    /// How often one evaluation of the `LET` that binds `d` can reach a use of
    /// it, also in the definitions beside it: 0, 1 or 2 for more.
    fn count(&self, d: DefId) -> usize {
        let Some(home) = self.homes.get(&d) else {
            return 2;
        };
        self.reach(d, &mut BTreeMap::from([(*home, 1)]))
    }

    fn reach(&self, d: DefId, known: &mut BTreeMap<DefId, usize>) -> usize {
        if let Some(count) = known.get(&d) {
            return *count;
        }
        // A recursive definition can reach it any number of times.
        known.insert(d, 2);
        let mut count = 0;
        for user in self.users.get(&d).into_iter().flatten() {
            count += self.reach(*user, known);
            if count > 1 {
                return 2;
            }
        }
        known.insert(d, count);
        count
    }
}

/// The definition that is evaluated for a configured name.
fn target(look: &Look) -> Option<DefId> {
    match look {
        Look::Def(d) | Look::Java(_, d) => Some(*d),
        Look::Value(_) | Look::Literal(_) => None,
    }
}

/// Whether `op` draws a random value.
fn random(op: StdOp) -> bool {
    matches!(
        op,
        StdOp::TlcRandomElement
            | StdOp::RandomizationRandomSubset
            | StdOp::RandomizationRandomSetOfSubsets
            | StdOp::RandomizationRandomSubsetSet
    )
}

impl Binder<'_> {
    /// Actual non-definition lookups, without evaluating or forcing values.
    fn split_values(&self) -> R<BTreeSet<DefId>> {
        let mut out = BTreeSet::new();
        for i in 0..self.t.ir.defs().len() {
            let def = DefId(u32::try_from(i).map_err(|_| {
                BindError::unsupported("too many definitions for action splitting".to_owned())
            })?);
            if matches!(self.t.lookup_def(def), Look::Value(_) | Look::Literal(_)) {
                out.insert(def);
            }
        }
        Ok(out)
    }

    /// The configuration's overrides of definitions, as `split` takes them.
    fn split_redirects(&self) -> BTreeMap<DefId, DefId> {
        let mut out = BTreeMap::new();
        for map in [&self.t.tool_obj, &self.t.body_obj] {
            for (d, l) in map {
                if let Look::Def(r) | Look::Java(_, r) = l {
                    out.entry(*d).or_insert(*r);
                }
            }
        }
        out
    }

    /// The actions that a `LET` names, that draw a random value and that are
    /// used more than once: in any expression, or because the split `tree`
    /// would inline them in several places or for several values. Such a name
    /// is one action with one value (D-050), so it stays a name: the core then
    /// sees the uses and refuses them.
    fn shared_draws(&self, ir: &Ir, tree: &Split) -> BTreeSet<DefId> {
        let names: BTreeSet<DefId> = tree
            .defs
            .keys()
            .copied()
            .filter(|&d| {
                let def = ir.def(d);
                matches!(def.scope, DefScope::LetValue { .. })
                    && def.level >= Level::Action
                    && def.effects.intersects(Effects::ACTS)
                    && self.draws(ir, d)
            })
            .collect();
        let mut uses = Uses {
            ir,
            tree,
            names: &names,
            left: MAX_USES,
            open: Vec::new(),
            scopes: BTreeMap::new(),
            shared: BTreeSet::new(),
        };
        if names.is_empty() {
            return names;
        }
        uses.visit(&tree.root, 0);
        if uses.left == 0 {
            return names;
        }
        let mut shared = uses.shared;
        let uses = LetUses::new(ir);
        shared.extend(names.iter().copied().filter(|d| uses.count(*d) > 1));
        shared
    }

    /// Whether `d` draws a random value, also through what the configuration
    /// binds. An operator parameter or an instance's substitution counts if
    /// it has an effect of any kind.
    fn draws(&self, ir: &Ir, d: DefId) -> bool {
        let mut seen = BTreeSet::new();
        let mut work = vec![d];
        while let Some(d) = work.pop() {
            if !seen.insert(d) {
                continue;
            }
            for look in [self.t.tool_obj.get(&d), self.t.body_obj.get(&d)] {
                work.extend(look.and_then(target));
            }
            let def = ir.def(d);
            if let Some(op) = def.std {
                if random(op) {
                    return true;
                }
                continue;
            }
            let mut exprs = vec![def.body];
            while let Some(e) = exprs.pop() {
                let node = ir.node(e);
                let acts = node.effects.intersects(Effects::ACTS);
                match &node.expr {
                    Expr::Def(d) => work.push(*d),
                    Expr::Let { defs, .. } => work.extend(defs),
                    Expr::Const(c) => work.extend(self.constant(*c)),
                    Expr::SubstRef { .. } if acts => return true,
                    _ => {}
                }
                for op in node.expr.op_refs() {
                    match op {
                        OpRef::Def(d) => work.push(*d),
                        OpRef::Const(c) => work.extend(self.constant(*c)),
                        OpRef::Std(op) if random(*op) => return true,
                        OpRef::Param(_) | OpRef::Subst(_) if acts => return true,
                        _ => {}
                    }
                }
                exprs.extend(node.expr.children());
            }
        }
        false
    }

    /// The definition that the configuration gives the constant `c`.
    fn constant(&self, c: ConstId) -> Option<DefId> {
        self.t.consts.get(c.index())?.as_ref().and_then(target)
    }

    /// The initial predicates (`getInitStateSpec`) as actions, numbered from 0.
    pub(crate) fn init_actions(&self) -> R<Vec<Action>> {
        self.init
            .iter()
            .enumerate()
            .map(|(i, init)| {
                let name = init.def.map_or(ActionName::Unnamed, ActionName::Def);
                self.ev()
                    .predicate_in(&init.pred.scope, init.pred.expr, name, i)
                    .map_err(|e| {
                        self.eval_error(e, |e| crate::BindError::evaluation(&e, e.to_string()))
                    })
            })
            .collect()
    }

    /// `Tool.getActions(next)`.
    pub(crate) fn expand_actions(&self, limit: usize) -> R<Vec<Action>> {
        let Some(next) = self.next.clone() else {
            return Ok(Vec::new());
        };
        let ir = self.t.ir.clone();
        let first = self.init.len();
        let name = self.next_def.map_or(ActionName::Unnamed, ActionName::Def);
        if next.location != next.expr
            && let Expr::Subst { bindings, .. } = ir.expr(next.location)
            && !bindings.is_empty()
        {
            return Ok(vec![
                self.ev()
                    .predicate_in(&next.scope, next.expr, name, first)
                    .map_err(|e| {
                        self.eval_error(e, |e| crate::BindError::evaluation(&e, e.to_string()))
                    })?,
            ]);
        }
        let redirects = self.split_redirects();
        let mut values = self.split_values()?;
        let split = |values: &BTreeSet<DefId>| {
            split_with_values(&ir, next.expr, name, next.scope.def(), &redirects, values)
        };
        let mut tree = split(&values);
        if !self.opts.eval.is_tlc() {
            let shared = self.shared_draws(&ir, &tree);
            if !shared.is_empty() {
                values.extend(shared);
                tree = split(&values);
            }
        }
        // A configured constant can look up a definition even when a direct
        // reference to that definition looks up its start-up value. Configured
        // expansion needs the target's body tree, not a flattened value lookup.
        let targets: BTreeSet<_> = self
            .t
            .consts
            .iter()
            .filter_map(|look| match look {
                Some(Look::Def(def) | Look::Java(_, def)) => Some(*def),
                _ => None,
            })
            .collect();
        for def in targets {
            if tree.defs.contains_key(&def) {
                continue;
            }
            let target = split_with_values(
                &ir,
                ir.def(def).body,
                ActionName::Def(def),
                def,
                &redirects,
                &values,
            );
            tree.defs.insert(def, target.root);
            for (nested, body) in target.defs {
                tree.defs.entry(nested).or_insert(body);
            }
        }
        self.ev()
            .actions_in_bounded(&next.scope, &tree, first, limit)
            .map_err(|e| {
                self.eval_error(e, |e| match e.class() {
                    ErrorClass::Unsupported | ErrorClass::ResourceLimit => BindError::unsupported(
                        format!("splitting the next-state relation: {}", e.message()),
                    ),
                    _ => BindError::bug(format!("splitting the next-state relation: {e}")),
                })
            })
    }
}
