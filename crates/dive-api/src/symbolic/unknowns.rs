//! Whether writing an instance out changes what `ENABLED`, `WF` and `SF` ask.
//!
//! Inside an instance, each primed variable of an action is an unknown of its
//! own: `ENABLED` asks for some value of `v'` and some value of `w'`. Written
//! out, they become what the instance binds `v` and `w` to. That is the same
//! question when they are bound to different variables. Under `v <- x, w <- x`
//! the two unknowns become one, and under `w <- x + 1` the value of `w'`
//! follows from `x'`.
//!
//! An argument brings the unknowns of the place that wrote it. With `v <- x`,
//! `I!Weak(x' = x)` asks about both `v'` and `x'`, which writing out makes one.
//!
//! An `ENABLED` outside the instance, as in `WF_x(I!Act)`, asks about the
//! action already written out, so its answer does not change. Neither does
//! that of a step, whose next state gives every variable its value.

use std::collections::{HashMap, HashSet};

use dive_ir::{Arg, DeclId, DefId, Expr, ExprId, Ir, OpRef, VarId};

/// Past this many instances entered, every question counts as changed: a
/// recursion through an instance has no last one.
const INSTANCES: usize = 4096;

/// An instance entered, by its [`Expr::Subst`], and where it was entered.
struct Instance {
    subst: ExprId,
    outer: usize,
}

/// What a primed read names, before any instance is written out.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Unknown {
    /// A variable of the root module.
    Root(VarId),
    /// A declaration that the instance with this number binds.
    Bound(DeclId, usize),
}

/// What a primed read is written out as.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Written {
    /// A variable of the root module.
    Root(VarId),
    /// The expression that the instance with this number binds the
    /// declaration to.
    Expression(DeclId, usize),
}

/// Which unknowns a question may have.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Allowed {
    /// Those written out as variables.
    Variables,
    /// Also one written out as an expression.
    OneExpression,
}

/// An expression and the instance it is read in.
type Place = (ExprId, usize);

struct Walk<'a> {
    m: &'a dive_model::Model,
    ir: &'a Ir,
    /// The instances entered, numbered from 1. 0 is the root module.
    instances: Vec<Instance>,
    numbers: HashMap<(ExprId, usize), usize>,
    /// Whether an argument or a `LET` value reads the next state, so that a
    /// local name can stand for a primed read.
    passed: bool,
    /// The places that read each place.
    readers: HashMap<Place, Vec<Place>>,
    /// The arguments of an operator that is itself a parameter. What they are
    /// passed to is not followed.
    unfollowed: Vec<Place>,
}

/// The questions about enabledness that change when their instance is
/// written out.
#[derive(Default)]
pub(super) struct Merged {
    /// Each `ENABLED`, `WF` and `SF`.
    pub(super) asked: HashSet<ExprId>,
    /// The action each one asks about.
    pub(super) actions: HashSet<ExprId>,
    /// Those of `actions` with two unknowns written out as one, or with more
    /// than one written out as an expression. Not even an update of a single
    /// field tells what such a question asks.
    pub(super) joined: HashSet<ExprId>,
    /// Under `--compat=tlc`, each question, and its action, that reads the next
    /// state through an argument or a `LET` name in an instance that renames
    /// a variable. TLC takes the variable of the name for another one.
    pub(super) captured: HashSet<ExprId>,
}

/// The `ENABLED`, `WF` and `SF` of the configured properties and of the
/// behavior that lose an unknown when the instances are written out: two
/// become one, or an expression replaces one.
pub(super) fn merged(m: &dive_model::Model) -> Merged {
    let mut walk = Walk {
        m,
        ir: &m.ir,
        instances: Vec::new(),
        numbers: HashMap::new(),
        passed: false,
        readers: HashMap::new(),
        unfollowed: Vec::new(),
    };
    let mut asked = Vec::new();
    let mut endless = false;
    let mut seen = HashSet::new();
    let mut pending: Vec<(ExprId, usize)> = m
        .configured_properties
        .iter()
        .map(|p| (p.pred.expr, 0))
        .collect();
    // A conjunct of the behavior found inside an instance is reached from the
    // outermost one, where nothing is bound yet.
    for p in &m.temporals {
        let inside = p.pred.scope.has_substitutions();
        pending.push((if inside { p.pred.location } else { p.pred.expr }, 0));
    }
    while let Some((e, at)) = pending.pop() {
        if !seen.insert((e, at)) {
            continue;
        }
        let node = walk.ir.expr(e);
        if let Expr::Enabled(action) | Expr::Wf { action, .. } | Expr::Sf { action, .. } = node {
            asked.push((e, *action, at));
        }
        walk.passed |= walk.passes_a_prime(node);
        if let Expr::Apply {
            callee: OpRef::Param(_),
            ..
        } = node
        {
            let given = walk.given(e, at);
            walk.unfollowed.extend(given);
        }
        let mut read = Vec::new();
        if !walk.successors(e, at, &mut |e, at, _| read.push((e, at))) {
            endless = true;
        }
        for place in read {
            walk.readers.entry(place).or_default().push((e, at));
            pending.push(place);
        }
    }
    let mut merged = Merged::default();
    let tlc = m.evaluator.options().is_tlc();
    for (e, action, at) in asked {
        if tlc && walk.renames(at) && walk.captures(e, at) {
            merged.captured.extend([e, action]);
        }
        let endless = endless && at != 0;
        if endless || walk.merges(e, at, Allowed::Variables) {
            merged.asked.insert(e);
            merged.actions.insert(action);
            if endless || walk.merges(e, at, Allowed::OneExpression) {
                merged.joined.insert(action);
            }
        }
    }
    merged
}

impl Merged {
    /// Whether evaluating `root` reaches one of `questions`.
    pub(super) fn reached(ir: &Ir, root: ExprId, questions: &HashSet<ExprId>) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![root];
        while let Some(e) = pending.pop() {
            if questions.contains(&e) {
                return true;
            }
            if seen.insert(e) {
                super::temporal::successors(ir, ir.expr(e), &mut |e| pending.push(e));
            }
        }
        false
    }
}

impl Walk<'_> {
    /// Whether `e` reads the next state.
    fn primed(&self, e: ExprId) -> bool {
        super::temporal::reaches(self.ir, e, |node| {
            matches!(
                node,
                Expr::Prime(_)
                    | Expr::Unchanged(_)
                    | Expr::Var { primed: true, .. }
                    | Expr::SubstRef { primed: true, .. }
            )
        })
    }

    /// Whether the instance `at`, or one around it, binds a variable to
    /// anything but the variable of its name.
    fn renames(&self, mut at: usize) -> bool {
        while let Some(instance) = at.checked_sub(1).and_then(|i| self.instances.get(i)) {
            if let Expr::Subst { bindings, .. } = self.ir.expr(instance.subst) {
                for binding in bindings {
                    let decl = self.ir.decl(binding.decl);
                    let same = |var: VarId| {
                        self.ir
                            .vars()
                            .get(var.index())
                            .is_some_and(|root| self.ir.decl(*root).name == decl.name)
                    };
                    if decl.variable
                        && !matches!(self.unknown(binding.decl, at),
                            Some((_, Written::Root(var))) if same(var))
                    {
                        return true;
                    }
                }
            }
            at = instance.outer;
        }
        false
    }

    /// Whether `asked` reads the next state through a local name.
    fn captures(&mut self, asked: ExprId, at: usize) -> bool {
        let mut named = false;
        let mut seen = HashSet::new();
        let mut pending = vec![(asked, at)];
        while let Some((e, here)) = pending.pop() {
            if !seen.insert((e, here)) {
                continue;
            }
            let node = self.ir.expr(e);
            if self.passes_a_prime(node) {
                return true;
            }
            named |= matches!(node, Expr::Local(_))
                || node
                    .op_refs()
                    .into_iter()
                    .any(|op| matches!(op, OpRef::Param(_)));
            if !self.successors(e, here, &mut |e, at, _| pending.push((e, at))) {
                return true;
            }
        }
        named && self.brought(asked, at).iter().any(|(e, _)| self.primed(*e))
    }

    fn passes_a_prime(&self, node: &Expr) -> bool {
        let primed = |e| self.primed(e);
        match node {
            Expr::Apply { args, .. } => args
                .iter()
                .any(|a| matches!(a, Arg::Expr { expr, .. } if primed(*expr))),
            Expr::Let { defs, .. } => defs.iter().any(|d| {
                let def = self.ir.def(*d);
                def.params.is_empty() && primed(def.body)
            }),
            _ => false,
        }
    }

    /// What the application or `LET` `e` gives a name to: its arguments, the
    /// bodies of the operators it passes, or its values.
    fn given(&self, e: ExprId, at: usize) -> Vec<Place> {
        let mut given = Vec::new();
        match self.ir.expr(e) {
            Expr::Apply { args, .. } => {
                for arg in args {
                    match arg {
                        Arg::Expr { expr, .. } => given.push((*expr, at)),
                        Arg::Op {
                            op: OpRef::Def(d), ..
                        } => given.push((self.ir.def(self.m.evaluator.redirected(*d)).body, at)),
                        Arg::Op { .. } => {}
                    }
                }
            }
            Expr::Let { defs, .. } => {
                given.extend(defs.iter().map(|d| (self.ir.def(*d).body, at)));
            }
            _ => {}
        }
        given
    }

    /// What a local name inside the question `asked` can stand for that was
    /// written outside it.
    fn brought(&self, asked: ExprId, at: usize) -> Vec<Place> {
        let mut brought = self.unfollowed.clone();
        let mut seen = HashSet::new();
        let mut pending = vec![(asked, at)];
        while let Some(place) = pending.pop() {
            for reader in self.readers.get(&place).into_iter().flatten() {
                if seen.insert(*reader) {
                    brought.extend(self.given(reader.0, reader.1));
                    pending.push(*reader);
                }
            }
        }
        brought
    }

    /// The number of the instance `subst` entered from `outer`, or `None`
    /// past [`INSTANCES`].
    fn enter(&mut self, subst: ExprId, outer: usize) -> Option<usize> {
        if let Some(number) = self.numbers.get(&(subst, outer)) {
            return Some(*number);
        }
        if self.instances.len() >= INSTANCES {
            return None;
        }
        self.instances.push(Instance { subst, outer });
        let number = self.instances.len();
        self.numbers.insert((subst, outer), number);
        Some(number)
    }

    /// What binds `decl` as read in the instance `at`: the instance, the
    /// value and where the value is read. `None` if no instance does.
    fn binding(&self, decl: DeclId, mut at: usize) -> Option<(usize, &Arg, usize)> {
        while let Some(instance) = at.checked_sub(1).and_then(|i| self.instances.get(i)) {
            if let Expr::Subst { bindings, .. } = self.ir.expr(instance.subst)
                && let Some(found) = bindings.iter().find(|b| b.decl == decl)
            {
                return Some((at, &found.value, instance.outer));
            }
            at = instance.outer;
        }
        None
    }

    /// Whether the instance `found` was entered from inside `at`, going out
    /// from `here`.
    fn within(&self, found: usize, mut here: usize, at: usize) -> bool {
        while here != at {
            if here == found {
                return true;
            }
            let Some(instance) = here.checked_sub(1).and_then(|i| self.instances.get(i)) else {
                return false;
            };
            here = instance.outer;
        }
        false
    }

    /// The unknown that `decl'` is in the instance `at`, and what it is
    /// written out as. `None` if that is an operator.
    fn unknown(&self, mut decl: DeclId, mut at: usize) -> Option<(Unknown, Written)> {
        let mut unknown = None;
        loop {
            let Some((found, value, outer)) = self.binding(decl, at) else {
                let var = self.ir.decl(decl).var?;
                return Some((unknown.unwrap_or(Unknown::Root(var)), Written::Root(var)));
            };
            let unknown = *unknown.get_or_insert(Unknown::Bound(decl, found));
            let Arg::Expr { expr, .. } = value else {
                return None;
            };
            match self.ir.expr(*expr) {
                Expr::Var { var, primed: false } => {
                    return Some((unknown, Written::Root(*var)));
                }
                Expr::SubstRef {
                    decl: next,
                    primed: false,
                } => (decl, at) = (*next, outer),
                _ => return Some((unknown, Written::Expression(decl, found))),
            }
        }
    }

    /// Whether `asked`, an `ENABLED`, `WF` or `SF` in the instance `at`, has
    /// two unknowns that are written out as one, or more written out as an
    /// expression than `allowed`.
    fn merges(&mut self, asked: ExprId, at: usize, allowed: Allowed) -> bool {
        let mut unknowns: HashMap<Written, Unknown> = HashMap::new();
        let mut expression = None;
        let mut one_to_one = |found: Option<(Unknown, Written)>| {
            found.is_some_and(|(unknown, written)| {
                let few = matches!(written, Written::Root(_))
                    || (allowed == Allowed::OneExpression
                        && *expression.get_or_insert(written) == written);
                few && *unknowns.entry(written).or_insert(unknown) == unknown
            })
        };
        let mut locals = false;
        // Whether a local name is read, and whether one is read primed.
        let (mut named, mut named_primed) = (false, false);
        let mut followed = (false, false);
        // What the question applies operators to.
        let mut inside: Vec<Place> = Vec::new();
        let mut seen = HashSet::new();
        // The last field: written outside the question, so that no instance
        // it is read in was entered inside the question.
        let mut pending = vec![(asked, at, false, false)];
        loop {
            let Some((e, here, primed, outside)) = pending.pop() else {
                if followed == (named, named_primed) {
                    break;
                }
                followed = (named, named_primed);
                for (e, here) in self.brought(asked, at) {
                    pending.push((e, here, named_primed, true));
                }
                for (e, here) in &inside {
                    pending.push((*e, *here, named_primed, false));
                }
                continue;
            };
            if !seen.insert((e, here, primed, outside)) {
                continue;
            }
            if !outside {
                inside.extend(self.given(e, here));
            }
            let node = self.ir.expr(e);
            match node {
                Expr::Var { var, primed: own }
                    if (*own || primed)
                        && !one_to_one(Some((Unknown::Root(*var), Written::Root(*var)))) =>
                {
                    return true;
                }
                Expr::SubstRef { decl, primed: own } if *own || primed => {
                    match self.binding(*decl, here) {
                        // Entered inside the ENABLED, which then asks about
                        // what the instance binds it to.
                        Some((found, value, outer)) if !outside && self.within(found, here, at) => {
                            match value {
                                Arg::Expr { expr, .. } => pending.push((*expr, outer, true, false)),
                                Arg::Op { .. } => {}
                            }
                        }
                        _ if !one_to_one(self.unknown(*decl, here)) => return true,
                        _ => {}
                    }
                }
                Expr::Local(_) => {
                    named = true;
                    named_primed |= primed;
                    locals |= primed || self.passed;
                }
                _ => {}
            }
            if node
                .op_refs()
                .into_iter()
                .any(|op| matches!(op, OpRef::Param(_)))
            {
                (named, locals) = (true, true);
                named_primed |= primed;
            }
            let entered = self.successors(e, here, &mut |e, at, next| {
                pending.push((e, at, primed || next, outside));
            });
            if !entered {
                return true;
            }
        }
        if !locals {
            return false;
        }
        // A local name can stand for any of the instance's variables.
        let mut here = at;
        while let Some(instance) = here.checked_sub(1).and_then(|i| self.instances.get(i)) {
            if let Expr::Subst { bindings, .. } = self.ir.expr(instance.subst) {
                for binding in bindings {
                    if self.ir.decl(binding.decl).variable
                        && !one_to_one(self.unknown(binding.decl, here))
                    {
                        return true;
                    }
                }
            }
            here = instance.outer;
        }
        false
    }

    /// Visits what evaluating `e` in the instance `at` reads, each with its
    /// instance and whether `e` reads it in the next state. False past
    /// [`INSTANCES`].
    fn successors(
        &mut self,
        e: ExprId,
        at: usize,
        visit: &mut dyn FnMut(ExprId, usize, bool),
    ) -> bool {
        let ir = self.ir;
        let node = ir.expr(e);
        let mut defs: Vec<(DefId, usize)> = Vec::new();
        match node {
            Expr::Def(d) => defs.push((*d, at)),
            Expr::Let { defs: local, .. } => defs.extend(local.iter().map(|d| (*d, at))),
            _ => {}
        }
        for op in node.op_refs() {
            match op {
                OpRef::Def(d) => defs.push((*d, at)),
                OpRef::Subst(decl) => {
                    if let Some((
                        _,
                        Arg::Op {
                            op: OpRef::Def(d), ..
                        },
                        outer,
                    )) = self.binding(*decl, at)
                    {
                        defs.push((*d, outer));
                    }
                }
                _ => {}
            }
        }
        for (d, at) in defs {
            for d in [d, self.m.evaluator.redirected(d)] {
                let def = ir.def(d);
                if def.std.is_none()
                    && !(def.params.is_empty() && self.m.evaluator.is_value_override(d))
                {
                    visit(def.body, at, false);
                }
            }
        }
        match node {
            Expr::Subst { bindings, body } => {
                for binding in bindings {
                    if let Arg::Expr { expr, .. } = binding.value {
                        visit(expr, at, false);
                    }
                }
                let Some(inside) = self.enter(e, at) else {
                    return false;
                };
                visit(*body, inside, false);
            }
            Expr::Prime(e) | Expr::Unchanged(e) => visit(*e, at, true),
            Expr::StepBox { action, sub }
            | Expr::StepAngle { action, sub }
            | Expr::Wf { action, sub }
            | Expr::Sf { action, sub } => {
                visit(*action, at, false);
                visit(*sub, at, true);
            }
            _ => node.for_each_child(|child| visit(child, at, false)),
        }
        true
    }
}
