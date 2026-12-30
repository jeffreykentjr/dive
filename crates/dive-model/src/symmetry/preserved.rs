//! Whether every permutation of a `SYMMETRY` leaves a model unchanged.
//!
//! A reduction keeps one state of each class of states that a permutation
//! maps to one another. That loses no violation when `Init`, `Next`, the
//! constraints and the checked properties are the same after renaming the
//! model values. A TLA+ expression is, when every constant in it is and it
//! chooses no value by an order of the model values. The walk here shows that
//! for all but the choices made while checking; Core tests those as it
//! evaluates them. What is not shown counts as a dependence.

use std::collections::HashMap;

use dive_eval::{Captured, ConstBinding, St};
use dive_ir::std_op::Renaming;
use dive_ir::{
    Arg, Bound, BuiltinOp, CaseArm, ConstId, DefId, DefScope, Effects, ExceptUpdate, Expr, ExprId,
    JunctionKind, Level, LocalRef, OpRef, QuantKind, Slot, StdOp, SubstBinding,
};
use dive_value::Value;

use super::{Permutation, Reduction};
use crate::{Model, Pred};

impl Model {
    /// Why `reduction` may lose a violation of this model: the first role
    /// that is not shown to stay the same when the declared permutations
    /// rename its model values, and what it depends on. `None` when `Init`,
    /// `Next`, the constraints, `VIEW`, the invariants and the properties are
    /// all shown to stay the same, apart from the `CHOOSE` expressions and
    /// library calls evaluated while checking, which the checker must test.
    ///
    /// ```
    /// # use std::sync::Arc;
    /// # use dive_model::{BindOptions, bind};
    /// # use dive_model::symmetry::{Limits, Mode};
    /// let source = "---- MODULE M ----\nEXTENDS TLC\nCONSTANTS P, p1\nVARIABLE x\n\
    ///               Init == x \\in P\nNext == x' \\in P\nInv == x # p1\n\
    ///               Sym == Permutations(P)\n====\n";
    /// let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
    /// let ir = Arc::new(dive_ir::lower(&analysis).unwrap());
    /// let reason = |checks: &str| {
    ///     let cfg = dive_config::parse(&format!(
    ///         "CONSTANTS P={{p1,p2}} p1=p1\nINIT Init\nNEXT Next\nSYMMETRY Sym\n{checks}"
    ///     )).into_config().unwrap();
    ///     let model = bind(Arc::clone(&ir), &cfg, &BindOptions::dive()).unwrap();
    ///     let prepared = model
    ///         .prepare_symmetry(&cfg, Mode::Checked, Limits::default()).unwrap().unwrap();
    ///     model.symmetry_dependence(&prepared.reduction.unwrap())
    /// };
    /// assert_eq!(reason(""), None);
    /// assert!(reason("INVARIANT Inv\n").unwrap().starts_with("invariant Inv depends on"));
    /// ```
    #[must_use]
    pub fn symmetry_dependence(&self, reduction: &Reduction) -> Option<String> {
        if !reduction.keeps_types() {
            return Some("a permutation exchanges model values of different types".to_owned());
        }
        let mut walk = Walk::new(self, reduction);
        let mut roots: Vec<(String, &Pred)> = Vec::new();
        roots.extend(self.init.iter().map(|i| ("Init".to_owned(), &i.pred)));
        roots.extend(self.next.iter().map(|p| ("Next".to_owned(), p)));
        // `INVARIANT`s come first. The others are parts of properties, which
        // are read below as written: the parts of a bounded `\A` name one
        // element each, and only together stay the same.
        let own = self.configured_invariants.min(self.invariants.len());
        for (role, group) in [
            ("constraint", &self.constraints[..]),
            ("action constraint", &self.action_constraints[..]),
            ("invariant", &self.invariants[..own]),
            ("property", &self.configured_properties[..]),
        ] {
            roots.extend(
                group
                    .iter()
                    .map(|n| (format!("{role} {}", n.name), &n.pred)),
            );
        }
        roots.extend(
            self.view
                .iter()
                .map(|n| (format!("VIEW {}", n.name), &n.pred)),
        );
        if self.configured_properties.is_empty()
            && (self.invariants.len() > own
                || !self.implied_inits.is_empty()
                || !self.implied_actions.is_empty())
        {
            return Some("a property whose formula is not available".to_owned());
        }
        roots
            .into_iter()
            .find_map(|(role, pred)| walk.root(pred).map(|on| format!("{role} depends on {on}")))
    }
}

/// What one body does itself, apart from the definitions it uses.
#[derive(Default)]
struct Facts {
    /// Something a permutation changes, or that is not known to follow one.
    dependence: Option<String>,
    /// The definitions it uses.
    uses: Vec<DefId>,
    /// It makes a choice that only an evaluation can show to be unique.
    chooses: bool,
    /// It reads a name an instance substitutes, so its value depends on
    /// where it is used.
    substituted: bool,
}

struct Walk<'a> {
    model: &'a Model,
    reduction: &'a Reduction,
    maps: Vec<&'a Permutation>,
    facts: HashMap<DefId, Facts>,
    /// Whether a definition's own value was shown to stay the same.
    fixed: HashMap<DefId, bool>,
    /// The definitions the configuration replaces, by the operator that
    /// implements them.
    replaced: HashMap<StdOp, Vec<DefId>>,
}

impl<'a> Walk<'a> {
    fn new(model: &'a Model, reduction: &'a Reduction) -> Self {
        let ev = &model.evaluator;
        let mut replaced: HashMap<StdOp, Vec<DefId>> = HashMap::new();
        for (def, id) in model.ir.defs().iter().zip(0u32..) {
            let id = DefId(id);
            if let Some(op) = def.std
                && (ev.redirected(id) != id || ev.is_value_override(id))
            {
                replaced.entry(op).or_default().push(id);
            }
        }
        Self {
            model,
            reduction,
            maps: reduction.generators(),
            facts: HashMap::new(),
            fixed: HashMap::new(),
            replaced,
        }
    }

    fn fixes(&self, value: &Value) -> bool {
        self.reduction
            .fixes(value, &self.maps, self.model.evaluator.options().ctx)
    }

    /// What `pred` depends on that a permutation may change.
    fn root(&mut self, pred: &Pred) -> Option<String> {
        let mut facts = Facts::default();
        for captured in self.model.evaluator.scope_captures(&pred.scope) {
            match captured {
                Captured::Value(v) if self.fixes(&v) => {}
                Captured::Value(_) => {
                    facts.note(|| "an argument whose value a permutation changes".to_owned());
                }
                Captured::Expr(e) => self.scan(e, &mut facts),
                Captured::Operator(op) => self.operator(&op, &mut facts),
                Captured::Other => facts.note(|| "an argument kept as an operator".to_owned()),
            }
        }
        self.scan(pred.expr, &mut facts);
        if facts.dependence.is_some() {
            return facts.dependence;
        }
        self.reach(&facts.uses)
    }

    /// The first dependence among `from` and what they use. A constant
    /// definition whose value stays the same counts by that value, whatever
    /// its body does.
    fn reach(&mut self, from: &[DefId]) -> Option<String> {
        let mut seen: std::collections::HashSet<DefId> = from.iter().copied().collect();
        let mut work: Vec<DefId> = from.iter().rev().copied().collect();
        while let Some(d) = work.pop() {
            if self.constant(d) {
                if self.closed(d) || self.value_fixed(d) {
                    continue;
                }
                let name = &self.model.ir.def(d).name;
                return Some(self.closure_dependence(d).unwrap_or_else(|| {
                    format!("the value of {name}, which is chosen among permuted values")
                }));
            }
            let facts = self.facts(d);
            if facts.dependence.is_some() {
                return facts.dependence.clone();
            }
            work.extend(facts.uses.iter().rev().filter(|&&u| seen.insert(u)));
        }
        None
    }

    /// Whether `d` has one value for the whole run, which start-up may
    /// compute without the checker's test of its choices.
    fn constant(&self, d: DefId) -> bool {
        let def = self.model.ir.def(d);
        self.model.evaluator.precomputed(d).is_some()
            || def.params.is_empty()
                && def.scope == DefScope::TopLevel
                && def.level == Level::Constant
                && def.std.is_none()
    }

    /// The definitions `d` reaches, `d` first.
    fn closure(&mut self, d: DefId) -> Vec<DefId> {
        let mut out = vec![d];
        let mut seen = std::collections::HashSet::from([d]);
        let mut next = 0;
        while let Some(&at) = out.get(next) {
            next += 1;
            let uses = self.facts(at).uses.clone();
            out.extend(uses.into_iter().filter(|&u| seen.insert(u)));
        }
        out
    }

    /// Whether nothing that constant definition `d` reaches depends on the
    /// permuted values or chooses.
    fn closed(&mut self, d: DefId) -> bool {
        self.closure(d).into_iter().all(|u| {
            let facts = self.facts(u);
            facts.dependence.is_none() && !facts.chooses
        })
    }

    fn closure_dependence(&mut self, d: DefId) -> Option<String> {
        self.closure(d)
            .into_iter()
            .find_map(|u| self.facts(u).dependence.clone())
    }

    /// Whether constant definition `d` has a value that stays the same.
    fn value_fixed(&mut self, d: DefId) -> bool {
        if let Some(&fixed) = self.fixed.get(&d) {
            return fixed;
        }
        let closure = self.closure(d);
        let ir = &self.model.ir;
        let ev = &self.model.evaluator;
        let varies = Effects::IMPURE | Effects::LIVE_TLCGET | Effects::READS_LEVEL;
        let fixed = !closure.iter().any(|&u| {
            self.facts[&u].substituted || ir.node(ir.def(u).body).effects.intersects(varies)
        }) && ev
            .value_override(d)
            .or_else(|| ev.precomputed(d))
            .or_else(|| {
                let target = ev.redirected(d);
                let pred = Pred::new(ir.def(target).body, ev.scope(target).ok()?);
                self.model.eval(&pred, &St::constant()).ok()
            })
            .is_some_and(|value| self.fixes(&value));
        self.fixed.insert(d, fixed);
        fixed
    }

    fn facts(&mut self, d: DefId) -> &Facts {
        if !self.facts.contains_key(&d) {
            let mut facts = Facts::default();
            self.definition(d, &mut facts);
            self.facts.insert(d, facts);
        }
        &self.facts[&d]
    }

    /// What using `d` does: the configuration's replacement when there is
    /// one, the native operator, or the body.
    fn definition(&self, d: DefId, facts: &mut Facts) {
        let ev = &self.model.evaluator;
        let def = self.model.ir.def(d);
        if let Some(value) = ev.value_override(d) {
            if !self.fixes(&value) {
                facts.note(|| format!("{}, whose value a permutation changes", def.name));
            }
            return;
        }
        let target = ev.redirected(d);
        if target != d {
            facts.uses.push(target);
        } else if let Some(op) = def.std {
            self.native(op, None, facts);
        } else {
            self.scan(def.body, facts);
        }
    }

    /// A native operator applied to `args`, or passed as an argument.
    fn native(&self, op: StdOp, args: Option<&[Arg]>, facts: &mut Facts) {
        if let Some(replaced) = self.replaced.get(&op) {
            facts.uses.extend(replaced);
        }
        match op.renaming() {
            Renaming::Commutes => {}
            Renaming::UnlessMoved => facts.chooses = true,
            Renaming::CommutingStep => {
                if !args.is_some_and(|args| self.commuting_step(op, args)) {
                    facts.note(|| {
                        format!(
                            "the order in which {} takes the values",
                            op.qualified_name()
                        )
                    });
                }
            }
            Renaming::Unknown => {
                // The level of a state is the same for the whole class.
                let level = op == StdOp::TlcTLCGet
                    && matches!(args, Some([Arg::Expr { expr, .. }])
                        if matches!(self.model.ir.expr(*expr), Expr::Str(key) if &**key == "level"));
                if !level {
                    facts.note(|| op.qualified_name());
                }
            }
        }
    }

    fn operator(&self, op: &OpRef, facts: &mut Facts) {
        match op {
            OpRef::Def(d) => facts.uses.push(*d),
            OpRef::Std(op) => self.native(*op, None, facts),
            OpRef::Const(c) => self.constant_use(*c, facts),
            OpRef::Subst(decl) => {
                facts.substituted = true;
                // An instance that gives the name a value counts where it
                // does so. Without one the name is the root module's.
                if let Some(c) = self.model.ir.decl(*decl).constant
                    && self.model.evaluator.constant_binding(c).is_some()
                {
                    self.constant_use(c, facts);
                }
            }
            // The operator a parameter stands for counts where it is passed.
            OpRef::Param(_) | OpRef::Builtin(_) => {}
            OpRef::Unbound(name) => facts.note(|| format!("{name}, which has no meaning here")),
        }
    }

    fn constant_use(&self, c: ConstId, facts: &mut Facts) {
        match self.model.evaluator.constant_binding(c) {
            Some(ConstBinding::Def(d)) => facts.uses.push(d),
            Some(ConstBinding::Value(value)) if !self.fixes(&value) => facts.note(|| {
                let decl = self.model.ir.decl(self.model.ir.consts()[c.index()]);
                format!("{}, whose value a permutation changes", decl.name)
            }),
            Some(ConstBinding::Value(_)) => {}
            None => facts.note(|| "a constant without a value".to_owned()),
        }
    }

    /// Collects what `root` and every expression inside it does itself.
    fn scan(&self, root: ExprId, facts: &mut Facts) {
        let mut work = vec![root];
        while let Some(e) = work.pop() {
            let parts = Parts::of(self.model.ir.expr(e));
            self.keep(&parts, facts);
            work.extend(parts.exprs);
        }
    }

    /// Adds what one node does, apart from its subexpressions.
    fn keep(&self, parts: &Parts<'_>, facts: &mut Facts) {
        let ir = &self.model.ir;
        if let Some(what) = parts.unknown {
            facts.note(|| what.to_owned());
        }
        facts.uses.extend(&parts.defs);
        if let Some((defs, body)) = parts.binding {
            facts.uses.extend(self.values_read(defs, body));
        }
        for &c in &parts.consts {
            self.constant_use(c, facts);
        }
        for op in &parts.ops {
            self.operator(op, facts);
        }
        if let Some((callee, args)) = parts.call {
            let native = match callee {
                OpRef::Std(op) => Some(*op),
                OpRef::Def(d) if !self.is_replaced(*d) => ir.def(*d).std,
                OpRef::Def(_)
                | OpRef::Param(_)
                | OpRef::Builtin(_)
                | OpRef::Const(_)
                | OpRef::Subst(_)
                | OpRef::Unbound(_) => None,
            };
            match native {
                Some(op) => self.native(op, Some(args), facts),
                None => self.operator(callee, facts),
            }
        }
        if let Some((bounds, body)) = parts.choice
            && ir.prefix_equation(bounds, body).is_none()
        {
            facts.chooses = true;
            if bounds.iter().any(|b| b.domain.is_none()) {
                facts.note(|| "a CHOOSE without a bound".to_owned());
            }
        }
    }

    /// The parameterless definitions among `defs`, those of a `LET`, that its
    /// `body` may read. A read is of a slot, wherever it stands: also in an
    /// operator or another definition of the same `LET` that the body uses.
    /// The names of slots repeat, so this may give a definition too many. The
    /// ones never read are never evaluated: an `INSTANCE` in a `LET` brings
    /// in every definition of its module.
    fn values_read(&self, defs: &[DefId], body: ExprId) -> Vec<DefId> {
        let ir = &self.model.ir;
        let mut read = Vec::new();
        let mut slots = std::collections::HashSet::new();
        let mut seen = std::collections::HashSet::new();
        let mut work = vec![body];
        while let Some(e) = work.pop() {
            let parts = Parts::of(ir.expr(e));
            for slot in parts.slots() {
                if !slots.insert(slot) {
                    continue;
                }
                for &d in defs {
                    if matches!(ir.def(d).scope, DefScope::LetValue { slot: own, .. } if own == slot)
                    {
                        read.push(d);
                        work.push(ir.def(d).body);
                    }
                }
            }
            for d in parts.definitions() {
                if ir.def(d).scope != DefScope::TopLevel && seen.insert(d) {
                    work.push(ir.def(d).body);
                }
            }
            work.extend(parts.exprs);
        }
        read
    }

    fn is_replaced(&self, d: DefId) -> bool {
        let ev = &self.model.evaluator;
        ev.redirected(d) != d || ev.is_value_override(d)
    }

    /// Whether the steps of fold `op` give one result in any order: each
    /// adds, multiplies, joins, intersects, conjoins or disjoins a term that
    /// does not read the result so far.
    fn commuting_step(&self, op: StdOp, args: &[Arg]) -> bool {
        let Some(Arg::Op { op: step, .. }) = args.first() else {
            return false;
        };
        if self.commutative(step).is_some() {
            return true;
        }
        let OpRef::Def(d) = step else {
            return false;
        };
        let def = self.model.ir.def(*d);
        if self.is_replaced(*d) || def.std.is_some() || def.recursive || def.params.len() != 2 {
            return false;
        }
        // `FoldBag` passes the result so far first, the others last.
        let so_far = usize::from(op != StdOp::BagsExtFoldBag);
        self.step(def.body, so_far).is_some()
    }

    /// The operation a fold's step `e` applies to the result so far, in slot
    /// `so_far`: `Some(None)` when it leaves the result as it is, and `None`
    /// for a step of another form.
    #[allow(
        clippy::option_option,
        reason = "no step, an identity step and a named operation are three cases"
    )]
    fn step(&self, e: ExprId, so_far: usize) -> Option<Option<Joined>> {
        let ir = &self.model.ir;
        let (joined, operands): (Joined, [ExprId; 2]) = match ir.expr(e) {
            Expr::Local(r) if r.up == 0 && r.slot.index() == so_far => return Some(None),
            Expr::Label { body, .. } => return self.step(*body, so_far),
            Expr::If { cond, then, other } => {
                if self.reads(*cond, so_far) {
                    return None;
                }
                return match (self.step(*then, so_far)?, self.step(*other, so_far)?) {
                    (a, None) => Some(a),
                    (None, b) => Some(b),
                    (Some(a), Some(b)) => (a == b).then_some(Some(a)),
                };
            }
            Expr::Junction { kind, items, .. } => match items[..] {
                [a, b] => (
                    match kind {
                        JunctionKind::And => Joined::And,
                        JunctionKind::Or => Joined::Or,
                    },
                    [a, b],
                ),
                _ => return None,
            },
            Expr::Builtin { op, args } => match args[..] {
                [a, b] => (self.commutative(&OpRef::Builtin(*op))?, [a, b]),
                _ => return None,
            },
            Expr::Apply { callee, args } => match args[..] {
                [Arg::Expr { expr: a, .. }, Arg::Expr { expr: b, .. }] => {
                    (self.commutative(callee)?, [a, b])
                }
                _ => return None,
            },
            _ => return None,
        };
        let [a, b] = operands;
        let term = |acc: ExprId, term: ExprId| {
            matches!(self.step(acc, so_far), Some(None)) && !self.reads(term, so_far)
        };
        (term(a, b) || term(b, a)).then_some(Some(joined))
    }

    /// The commutative and associative operation `op` is, if it is one.
    fn commutative(&self, op: &OpRef) -> Option<Joined> {
        let native = match op {
            OpRef::Builtin(op) => {
                return match op {
                    BuiltinOp::Cup => Some(Joined::Cup),
                    BuiltinOp::Cap => Some(Joined::Cap),
                    BuiltinOp::And => Some(Joined::And),
                    BuiltinOp::Or => Some(Joined::Or),
                    _ => None,
                };
            }
            OpRef::Std(op) => *op,
            OpRef::Def(d) if !self.is_replaced(*d) => self.model.ir.def(*d).std?,
            _ => return None,
        };
        if self.replaced.contains_key(&native) {
            return None;
        }
        match native {
            StdOp::NaturalsPlus | StdOp::IntegersPlus => Some(Joined::Plus),
            StdOp::NaturalsTimes | StdOp::IntegersTimes => Some(Joined::Times),
            _ => None,
        }
    }

    /// Whether `e` may read slot `slot` of a fold step's frame, from there or
    /// from a definition inside it.
    fn reads(&self, e: ExprId, slot: usize) -> bool {
        let ir = &self.model.ir;
        let mut work = vec![e];
        while let Some(e) = work.pop() {
            let parts = Parts::of(ir.expr(e));
            if parts.slots().any(|own| own.index() == slot) {
                return true;
            }
            for d in parts.definitions() {
                let def = ir.def(d);
                if def.scope == DefScope::TopLevel {
                    continue;
                }
                if def.recursive {
                    return true;
                }
                work.push(def.body);
            }
            work.extend(parts.exprs);
        }
        false
    }
}

/// Everything one expression node holds. [`Parts::of`] is the only place that
/// takes a node apart, and it names every kind of node and every field of it,
/// so a new one does not compile until it is placed.
#[derive(Default)]
struct Parts<'a> {
    /// The subexpressions evaluated with the node.
    exprs: Vec<ExprId>,
    /// The parameterless definition it uses by name.
    defs: Vec<DefId>,
    /// The frame slots it reads: parameters, bound variables, values of a
    /// `LET`, the name of a recursive function.
    locals: Vec<Slot>,
    /// The constants it reads, also as a name an instance may substitute.
    consts: Vec<ConstId>,
    /// The operators passed as arguments or substituted by an instance, and
    /// the names an instance may substitute.
    ops: Vec<OpRef>,
    /// The operator it applies, with the arguments.
    call: Option<(&'a OpRef, &'a [Arg])>,
    /// The definitions of a `LET`, and its body.
    binding: Option<(&'a [DefId], ExprId)>,
    /// The bounds and the body of a `CHOOSE`.
    choice: Option<(&'a [Bound], ExprId)>,
    /// Why the node cannot be judged.
    unknown: Option<&'static str>,
}

impl<'a> Parts<'a> {
    /// The slots the node reads itself.
    fn slots(&self) -> impl Iterator<Item = Slot> + '_ {
        let called = self.call.iter().map(|&(callee, _)| callee);
        self.locals
            .iter()
            .copied()
            .chain(self.ops.iter().chain(called).filter_map(|op| match op {
                OpRef::Param(LocalRef { up: _, slot }) => Some(*slot),
                OpRef::Def(_)
                | OpRef::Std(_)
                | OpRef::Builtin(_)
                | OpRef::Const(_)
                | OpRef::Subst(_)
                | OpRef::Unbound(_) => None,
            }))
    }

    /// The definitions the node uses or, as a `LET`, makes.
    fn definitions(&self) -> impl Iterator<Item = DefId> + '_ {
        let called = self.call.iter().map(|&(callee, _)| callee);
        let made = self.binding.iter().flat_map(|&(defs, _)| defs);
        self.defs
            .iter()
            .chain(made)
            .copied()
            .chain(self.ops.iter().chain(called).filter_map(|op| match op {
                OpRef::Def(d) => Some(*d),
                OpRef::Param(_)
                | OpRef::Std(_)
                | OpRef::Builtin(_)
                | OpRef::Const(_)
                | OpRef::Subst(_)
                | OpRef::Unbound(_) => None,
            }))
    }

    fn bounds(&mut self, bounds: &[Bound]) {
        for Bound {
            vars: _,
            tuple: _,
            domain,
        } in bounds
        {
            match domain {
                Some(domain) => self.exprs.push(*domain),
                None => self.unknown = Some("a variable without a bound"),
            }
        }
    }

    fn argument(&mut self, arg: &Arg) {
        match arg {
            Arg::Expr { expr, pass: _ } => self.exprs.push(*expr),
            Arg::Op { op, level: _ } => self.ops.push(op.clone()),
        }
    }

    #[allow(
        clippy::too_many_lines,
        clippy::match_same_arms,
        reason = "one arm per kind of expression, each with a test of its own"
    )]
    fn of(expr: &'a Expr) -> Self {
        let mut parts = Self::default();
        match expr {
            // No model value that a permutation moves: a number, a string,
            // the state, the old value `@`, which `EXCEPT` reads from its
            // base.
            Expr::Bool(_)
            | Expr::Num(_)
            | Expr::Str(_)
            | Expr::Var { var: _, primed: _ }
            | Expr::ExceptAt => {}
            Expr::Decimal { int: _, frac: _ } => parts.unknown = Some("a decimal number"),
            Expr::Unbound(_) => parts.unknown = Some("a name without a meaning here"),
            Expr::Unevaluable(_) => parts.unknown = Some("a part of a proof"),
            Expr::Const(c) => parts.consts.push(*c),
            Expr::Local(LocalRef { up: _, slot }) => parts.locals.push(*slot),
            Expr::SubstRef { decl, primed: _ } => parts.ops.push(OpRef::Subst(*decl)),
            Expr::Def(d) => parts.defs.push(*d),
            Expr::Apply { callee, args } => {
                parts.call = Some((callee, args));
                for arg in args {
                    parts.argument(arg);
                }
            }
            Expr::Builtin { op: _, args } => parts.exprs.extend(args),
            Expr::Junction {
                kind: _,
                bulleted: _,
                items,
            } => parts.exprs.extend(items),
            Expr::SetEnum(items) => parts.exprs.extend(items),
            Expr::Tuple(items) => parts.exprs.extend(items),
            Expr::Cartesian(items) => parts.exprs.extend(items),
            Expr::Not(e) => parts.exprs.push(*e),
            Expr::Selected(e) => parts.exprs.push(*e),
            Expr::Prime(e) => parts.exprs.push(*e),
            Expr::Unchanged(e) => parts.exprs.push(*e),
            Expr::Enabled(e) => parts.exprs.push(*e),
            Expr::Always(e) => parts.exprs.push(*e),
            Expr::Eventually(e) => parts.exprs.push(*e),
            Expr::Label { name: _, body } => parts.exprs.push(*body),
            Expr::RecordSelect { record, field: _ } => parts.exprs.push(*record),
            Expr::Implies(a, b) => parts.exprs.extend([*a, *b]),
            Expr::Equiv(a, b) => parts.exprs.extend([*a, *b]),
            Expr::Cdot(a, b) => parts.exprs.extend([*a, *b]),
            Expr::LeadsTo(a, b) => parts.exprs.extend([*a, *b]),
            Expr::WhilePlus(a, b) => parts.exprs.extend([*a, *b]),
            Expr::FcnSet { domain, range } => parts.exprs.extend([*domain, *range]),
            Expr::FcnApply { fcn, arg } => parts.exprs.extend([*fcn, *arg]),
            Expr::StepBox { action, sub } => parts.exprs.extend([*action, *sub]),
            Expr::StepAngle { action, sub } => parts.exprs.extend([*action, *sub]),
            Expr::Wf { sub, action } => parts.exprs.extend([*sub, *action]),
            Expr::Sf { sub, action } => parts.exprs.extend([*sub, *action]),
            Expr::If { cond, then, other } => parts.exprs.extend([*cond, *then, *other]),
            Expr::Case { arms, other } => {
                for CaseArm { guard, value } in arms {
                    parts.exprs.extend([*guard, *value]);
                }
                parts.exprs.extend(*other);
            }
            Expr::Quant { kind, bounds, body } => {
                match kind {
                    QuantKind::Exists | QuantKind::Forall => {}
                    QuantKind::Choose => parts.choice = Some((bounds, *body)),
                }
                if parts.choice.is_none() {
                    parts.bounds(bounds);
                } else {
                    // `keep` judges a `CHOOSE` without a bound.
                    parts.exprs.extend(bounds.iter().filter_map(|b| b.domain));
                }
                parts.exprs.push(*body);
            }
            Expr::SetFilter { bound, pred } => {
                parts.bounds(std::slice::from_ref(bound));
                parts.exprs.push(*pred);
            }
            Expr::SetMap { expr, bounds } => {
                parts.bounds(bounds);
                parts.exprs.push(*expr);
            }
            Expr::FcnCons { bounds, body } => {
                parts.bounds(bounds);
                parts.exprs.push(*body);
            }
            Expr::RecFcn {
                name: _,
                bounds,
                body,
            } => {
                parts.bounds(bounds);
                parts.exprs.push(*body);
            }
            Expr::Record(fields) => parts.exprs.extend(fields.iter().map(|f| f.value)),
            Expr::RecordSet(fields) => parts.exprs.extend(fields.iter().map(|f| f.value)),
            Expr::Except { base, updates } => {
                parts.exprs.push(*base);
                for ExceptUpdate {
                    path,
                    value,
                    at_slot: _,
                } in updates
                {
                    parts.exprs.extend(path);
                    parts.exprs.push(*value);
                }
            }
            Expr::Let { defs, body } => {
                parts.binding = Some((defs, *body));
                parts.exprs.push(*body);
            }
            Expr::Subst { bindings, body } => {
                for SubstBinding { decl: _, value } in bindings {
                    parts.argument(value);
                }
                parts.exprs.push(*body);
            }
            Expr::TemporalQuant {
                exists: _,
                vars: _,
                body,
            } => {
                parts.unknown = Some("a temporal quantifier");
                parts.exprs.push(*body);
            }
        }
        parts
    }
}

/// An operation whose repeated use gives one result in any order.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Joined {
    Plus,
    Times,
    Cup,
    Cap,
    And,
    Or,
}

impl Facts {
    /// Keeps the first dependence found.
    fn note(&mut self, what: impl FnOnce() -> String) {
        if self.dependence.is_none() {
            self.dependence = Some(what());
        }
    }
}
