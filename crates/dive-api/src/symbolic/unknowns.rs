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
//!
//! An engine can also read a question with a variable of its own for each one
//! its instance binds ([`Ir::with_own_state`]). That keeps the unknowns apart
//! unless the question enters a further instance that merges them again.
//! Whether `x'` written outside the instance is the `v'` of an instance with
//! `v <- x` or another unknown is not settled (D-081). So a question is read
//! that way only when every part of it that reads the next state is written in
//! its instance, or in one entered from there. A part from outside can come as
//! an argument, a `LET` value, another instance or a configured replacement.

use std::collections::{BTreeSet, HashMap, HashSet};

use dive_eval::ConstBinding;
use dive_ir::{Arg, ConstId, DeclId, DefId, Expr, ExprId, Ir, OpRef, VarId};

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
    /// The variable that stands for this declaration of the question's own
    /// instance.
    Own(DeclId),
}

/// Which unknowns a question may have.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Allowed<'a> {
    /// Those written out as variables.
    Variables,
    /// Also one written out as an expression.
    OneExpression,
    /// Also the variables of its own that the question's instance has for
    /// each one it binds except these.
    Own(&'a BTreeSet<DeclId>),
}

/// An expression and the instance it is read in.
type Place = (ExprId, usize);

/// An `ENABLED`, `WF` or `SF`, its action and the instance it is read in.
type Question = (ExprId, ExprId, usize);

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
    /// The applications of an operator that is itself a parameter. What their
    /// arguments are passed to is not followed.
    unfollowed: Vec<Place>,
    /// Where the walk began: the properties and the parts of the behavior.
    roots: HashSet<Place>,
}

/// The questions about enabledness that change when their instance is
/// written out.
#[derive(Default)]
pub(super) struct Merged {
    /// Each `ENABLED`, `WF` and `SF`.
    pub(super) asked: HashSet<ExprId>,
    /// The action each one asks about.
    pub(super) actions: HashSet<ExprId>,
    /// Those of `actions` with two unknowns written out as one, with more than
    /// one written out as an expression, or with a part from outside the
    /// instance that reads the next state. Not even an update of a single
    /// field tells what such a question asks.
    pub(super) joined: HashSet<ExprId>,
    /// Under `--compat=tlc`, each question, and its action, that reads the next
    /// state through an argument or a `LET` name in an instance that renames
    /// a variable, whether the name stands for a primed expression or is primed
    /// itself. TLC takes the variable of the name for another one.
    pub(super) captured: HashSet<ExprId>,
    /// Those of `actions` that also change when the question's instance has
    /// variables of its own.
    pub(super) unowned: HashSet<ExprId>,
}

/// The `ENABLED`, `WF` and `SF` of the configured properties and of the
/// behavior `specification` that lose an unknown when the instances are
/// written out: two become one, or an expression replaces one.
pub(super) fn merged(m: &dive_model::Model, specification: Option<&str>) -> Merged {
    let (mut walk, asked, endless) = questions(m, specification);
    let mut merged = Merged::default();
    let renamed = m.ir.renamed();
    let tlc = m.evaluator.options().is_tlc();
    for (e, action, at) in asked {
        if tlc && walk.renames(at) && walk.captures(e, at) {
            merged.captured.extend([e, action]);
        }
        let endless = endless && at != 0;
        if endless || walk.merges(e, at, Allowed::Variables) {
            merged.asked.insert(e);
            merged.actions.insert(action);
            let foreign = endless || walk.foreign(e, at);
            if foreign || walk.merges(e, at, Allowed::OneExpression) {
                merged.joined.insert(action);
            }
            // Only an instance entered from the root module can have them.
            let entered = at
                .checked_sub(1)
                .is_some_and(|i| walk.instances[i].outer == 0);
            if foreign || !entered || walk.merges(e, at, Allowed::Own(&renamed)) {
                merged.unowned.insert(action);
            }
        }
    }
    merged
}

/// Whether Core would answer an `ENABLED` of the configured properties or of
/// the behavior `specification` otherwise than TLC: one that reads the next
/// state through the name of a `LET` around it, in an instance that renames a
/// variable. TLC reads the `v'` of that name as the variable the instance binds
/// `v` to. Core's planner enters the `LET` first, which leaves it the
/// instance's own.
pub(crate) fn names_step(m: &dive_model::Model, specification: Option<&str>) -> bool {
    let (walk, asked, endless) = questions(m, specification);
    asked.into_iter().any(|(e, _, at)| {
        matches!(m.ir.expr(e), Expr::Enabled(_))
            && walk.renames(at)
            && (endless || walk.named_step(e, at))
    })
}

/// Each `ENABLED`, `WF` and `SF` of the configured properties and of the
/// behavior `specification`, with its action and its instance, and whether
/// some may be missing.
fn questions<'a>(
    m: &'a dive_model::Model,
    specification: Option<&str>,
) -> (Walk<'a>, Vec<Question>, bool) {
    let mut walk = Walk {
        m,
        ir: &m.ir,
        instances: Vec::new(),
        numbers: HashMap::new(),
        passed: false,
        readers: HashMap::new(),
        unfollowed: Vec::new(),
        roots: HashSet::new(),
    };
    // Each conjunct of the behavior is a part of the specification, whose
    // operators can pass it arguments.
    let behavior: Vec<Place> = specification
        .and_then(|name| m.ir.root_def(name))
        .map(|d| [d, m.evaluator.redirected(d)])
        .into_iter()
        .flatten()
        .map(|d| (m.ir.def(d).body, 0))
        .collect();
    let unread = behavior.is_empty() && !m.temporals.is_empty();
    let properties = m.configured_properties.iter().map(|p| (p.pred.expr, 0));
    let mut asked = Vec::new();
    let mut seen = HashSet::new();
    let read = walk.collect(properties.collect(), false, &mut seen, &mut asked);
    let endless = !walk.collect(behavior, true, &mut seen, &mut asked) || !read || unread;
    walk.passed = seen.iter().any(|&(e, at)| walk.passes_a_prime(e, at));
    (walk, asked, endless)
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

/// Whether `node` is a local name or applies or passes an operator that is one.
fn names(node: &Expr) -> bool {
    matches!(node, Expr::Local(_)) || names_an_operator(node)
}

/// Whether `node` applies or passes an operator that is a parameter.
fn names_an_operator(node: &Expr) -> bool {
    node.op_refs()
        .into_iter()
        .any(|op| matches!(op, OpRef::Param(_)))
}

/// Whether `node` reads a variable, or a declaration that may stand for one.
fn reads_a_variable(node: &Expr) -> bool {
    matches!(node, Expr::Var { .. } | Expr::SubstRef { .. })
}

impl Walk<'_> {
    /// Visits what evaluating `pending` reads. Notes the reader of each place,
    /// and each question with its action and instance in `asked`. The
    /// next-state relation of a `behavior` asks nothing here. False past
    /// [`INSTANCES`].
    fn collect(
        &mut self,
        mut pending: Vec<Place>,
        behavior: bool,
        seen: &mut HashSet<Place>,
        asked: &mut Vec<Question>,
    ) -> bool {
        let ir = self.ir;
        let mut entered = true;
        self.roots.extend(&pending);
        while let Some((e, at)) = pending.pop() {
            let node = ir.expr(e);
            if behavior
                && matches!(node, Expr::Always(step) if matches!(ir.expr(*step), Expr::StepBox { .. }))
            {
                continue;
            }
            if !seen.insert((e, at)) {
                continue;
            }
            if let Expr::Enabled(action) | Expr::Wf { action, .. } | Expr::Sf { action, .. } = node
            {
                asked.push((e, *action, at));
            }
            if let Expr::Apply {
                callee: OpRef::Param(_),
                ..
            } = node
            {
                self.unfollowed.push((e, at));
            }
            let mut read = Vec::new();
            entered &= self.successors(e, at, &mut |e, at, _| read.push((e, at)));
            for place in read {
                self.readers.entry(place).or_default().push((e, at));
                pending.push(place);
            }
        }
        entered
    }

    /// Whether `e`, read in the instance `at`, reads the next state. An
    /// instance that was not entered can hide such a read.
    fn primed(&self, e: ExprId, at: usize) -> bool {
        let mut found = false;
        let mut seen = HashSet::new();
        let mut pending = vec![(e, at)];
        while let Some(place) = pending.pop() {
            if found {
                break;
            }
            if !seen.insert(place) {
                continue;
            }
            let (e, at) = place;
            let node = self.ir.expr(e);
            let inside = self.numbers.get(&place).copied();
            found = matches!(
                node,
                Expr::Var { primed: true, .. } | Expr::SubstRef { primed: true, .. }
            ) || matches!(node, Expr::Subst { .. }) && inside.is_none();
            self.reads(e, at, inside, &mut |e, at, next| {
                found |= next && !matches!(node, Expr::Wf { .. } | Expr::Sf { .. });
                pending.push((e, at));
            });
        }
        found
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
                        && !matches!(self.unknown(binding.decl, at, None),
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

    /// Whether TLC may read a name in `asked` as another variable than the
    /// instance's own. It does not when `asked` gives no name to what reads
    /// the next state, enters every instance, and either
    /// - reads no name that is given outside it, or
    /// - is given nothing that reads the next state, and primes only names or
    ///   only variables ([`Self::mixes`]), and no name around it is given to
    ///   a state value while a name is primed ([`Self::named_state`]).
    fn captures(&mut self, asked: ExprId, at: usize) -> bool {
        let mut named = false;
        let mut seen = HashSet::new();
        let mut pending = vec![(asked, at)];
        while let Some((e, here)) = pending.pop() {
            if !seen.insert((e, here)) {
                continue;
            }
            if self.passes_a_prime(e, here) {
                return true;
            }
            named |= names(self.ir.expr(e));
            if !self.successors(e, here, &mut |e, at, _| pending.push((e, at))) {
                return true;
            }
        }
        let outside = |place: &Place| !self.only_in(*place, (asked, at));
        let brought = self.given_around(asked, at, true, outside);
        let safe = !named
            || brought.is_empty()
            || !self.mixes(asked, at)
                && !brought.iter().any(|(e, at)| self.primed(*e, *at))
                && !self.named_state(asked, at);
        !safe
    }

    /// Whether `place` is read only as a part of `asked`.
    fn only_in(&self, place: Place, asked: Place) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![place];
        while let Some(place) = pending.pop() {
            if place == asked || !seen.insert(place) {
                continue;
            }
            let readers = self.readers.get(&place);
            if readers.is_none() || self.roots.contains(&place) {
                return false;
            }
            pending.extend(readers.into_iter().flatten());
        }
        true
    }

    /// Whether `asked` primes both a local name and a variable, as in
    /// `ENABLED (p' = 0 /\ v' = 1)`. If `p` is `v` and was given outside the
    /// question, TLC takes the two for different variables. A name given
    /// inside, as in `ENABLED (Set(v) /\ v' = 1)`, is the instance's own
    /// variable there, so it counts as one beside a name from outside.
    fn mixes(&self, asked: ExprId, at: usize) -> bool {
        self.primes(asked, at) == (true, true)
    }

    /// Whether `e` primes a local name, and whether it primes a variable or
    /// gives a name to one. Both, if an instance was not entered or what is
    /// primed is of no known kind.
    fn primes(&self, e: ExprId, at: usize) -> (bool, bool) {
        let (mut name, mut variable) = (false, false);
        let mut seen = HashSet::new();
        let mut pending = vec![(e, at, false)];
        while let Some((e, here, primed)) = pending.pop() {
            if !seen.insert((e, here, primed)) {
                continue;
            }
            let node = self.ir.expr(e);
            let inside = self.numbers.get(&(e, here)).copied();
            if inside.is_none() && matches!(node, Expr::Subst { .. }) {
                return (true, true);
            }
            name |= primed && names(node);
            variable |= match node {
                Expr::Var { primed: own, .. } => *own || primed,
                Expr::SubstRef { decl, primed: own } => {
                    (*own || primed) && self.ir.decl(*decl).variable
                }
                _ => false,
            };
            variable |= !self.standard(node)
                && self
                    .given(e, here)
                    .iter()
                    .any(|(e, _)| super::temporal::reaches(self.ir, *e, reads_a_variable));
            let mut whole = matches!(
                node,
                Expr::Bool(_)
                    | Expr::Num(_)
                    | Expr::Decimal { .. }
                    | Expr::Str(_)
                    | Expr::Const(_)
                    | Expr::Var { .. }
                    | Expr::SubstRef { .. }
                    | Expr::Local(_)
                    | Expr::Def(_)
                    | Expr::Apply { .. }
                    | Expr::Builtin { .. }
                    | Expr::SetEnum(_)
                    | Expr::Tuple(_)
                    | Expr::ExceptAt
            );
            self.reads(e, here, inside, &mut |e, at, next| {
                whole = true;
                pending.push((e, at, primed || next));
            });
            if primed && !whole {
                return (true, true);
            }
        }
        (name, variable)
    }

    /// Whether `node` applies a standard operator to values alone, which gives
    /// them no name that could be primed.
    fn standard(&self, node: &Expr) -> bool {
        let Expr::Apply { callee, args } = node else {
            return false;
        };
        let standard = match callee {
            OpRef::Std(_) | OpRef::Builtin(_) => true,
            OpRef::Def(d) => self.ir.def(*d).std.is_some(),
            _ => false,
        };
        standard && args.iter().all(|arg| matches!(arg, Arg::Expr { .. }))
    }

    /// Whether a `LET` written around the question `asked`, in an instance
    /// that renames a variable, gives a name to a value that TLC can read as
    /// something else. Safe are
    /// - a value that reads the next state of variables only, where the
    ///   instance just renames its variables, no name is primed, no argument
    ///   reads the next state, and the question primes none of the same
    ///   variables itself ([`Self::steps_apart`]),
    /// - a value that primes only names, and
    /// - a value in the current state that is constant, or beside which no name
    ///   is primed ([`Self::named_state`]).
    ///
    /// None of them may apply an operator given to it where a next state is
    /// read. A `LET` around a call is not one, since what the call passes
    /// reaches the question as an argument, unless it passes an operator that
    /// reads a name.
    fn named_step(&self, asked: ExprId, at: usize) -> bool {
        if self.named_state(asked, at) {
            return true;
        }
        // Whether what comes from outside reads the next state.
        let given = |lets| {
            let given = self.given_around(asked, at, lets, |_| true);
            given.iter().any(|(e, at)| self.primed(*e, *at))
        };
        let (passed, argued) = (given(true), given(false));
        let own = (!argued).then(|| self.steps_apart(asked, at)).flatten();
        // `apart`: whether a value that reads the next state is accepted.
        let steps = |d: &DefId, at: usize, mixes: bool, apart: bool| {
            let body = self.ir.def(*d).body;
            let reaches = |found: fn(&Expr) -> bool| super::temporal::reaches(self.ir, body, found);
            let primed = self.primed(body, at);
            let named = primed && !apart && self.primes(body, at) != (true, false);
            named || (mixes || primed || passed) && reaches(names_an_operator)
        };
        let mut seen = HashSet::new();
        // With what the question and the values around it prime so far, and
        // whether a value that reads the next state was accepted.
        let mut pending = vec![((asked, at), self.primes(asked, at), false)];
        while let Some((place, (mut name, mut variable), mut accepted)) = pending.pop() {
            if !seen.insert((place, name, variable, accepted)) {
                continue;
            }
            if let Expr::Let { defs, .. } = self.ir.expr(place.0) {
                let (_, here) = place;
                for d in defs {
                    let primes = self.primes(self.ir.def(*d).body, here);
                    (name, variable) = (name || primes.0, variable || primes.1);
                }
                let renames = self.renames(here);
                let values = defs.iter().filter(|d| self.ir.def(**d).params.is_empty());
                for d in values {
                    if !renames {
                        break;
                    }
                    let body = self.ir.def(*d).body;
                    let apart = !name
                        && self.primed(body, here)
                        && self.renames_only(here)
                        && own.as_ref().is_some_and(|own| {
                            let value = self.steps_apart(body, here);
                            value.is_some_and(|value| own.is_disjoint(&value))
                        });
                    if steps(d, here, name && variable, apart) {
                        return true;
                    }
                    accepted |= apart;
                }
            }
            if accepted && name {
                return true;
            }
            for &(reader, at) in self.readers.get(&place).into_iter().flatten() {
                if self.holds(reader, place.0) {
                    pending.push(((reader, at), (name, variable), accepted));
                } else if let Some(primes) = self.passes_a_name(reader, at) {
                    let both = (name || primes.0, variable || primes.1);
                    pending.push(((reader, at), both, accepted));
                }
            }
        }
        false
    }

    /// Whether a `LET` around the question `asked`, in an instance that renames
    /// a variable, gives a name to a state value that is not constant, while
    /// the question primes a name, as in
    /// `LET s == v IN ENABLED (s' = 0 /\ v' = 1)`. TLC reads that `s'` as the
    /// variable the instance binds `v` to, whatever that is. A `LET` around a
    /// call counts too if the call passes an operator or enters an instance that
    /// binds one. One that passes values alone gives them to names of their
    /// own, which TLC reads as the instance's. The question includes all that is given to a name around
    /// it: which name is primed, and whether it stands for that value, is not
    /// looked at.
    fn named_state(&self, asked: ExprId, at: usize) -> bool {
        let mut state = false;
        let mut seen = HashSet::new();
        let mut pending = vec![(asked, at)];
        while let Some(place) = pending.pop() {
            if state {
                break;
            }
            if !seen.insert(place) {
                continue;
            }
            let (e, here) = place;
            if let Expr::Let { defs, .. } = self.ir.expr(e)
                && self.renames(here)
            {
                state = defs.iter().any(|d| {
                    let def = self.ir.def(*d);
                    def.params.is_empty()
                        && !self.primed(def.body, here)
                        && self.follows(def.body, here, |node, _| {
                            reads_a_variable(node) || names(node)
                        })
                });
            }
            let readers = self.readers.get(&place).into_iter().flatten();
            pending.extend(readers.filter(|(reader, _)| {
                self.holds(*reader, e) || self.gives_an_operator(*reader, e)
            }));
        }
        state
            && (self.primes_a_name(asked, at)
                || self
                    .given_around(asked, at, true, |_| true)
                    .iter()
                    .any(|(e, at)| self.primes_a_name(*e, *at)))
    }

    /// Whether the call `reader` of a definition with the body `body` gives it
    /// an operator: as an argument, or by an instance that binds one.
    fn gives_an_operator(&self, reader: ExprId, body: ExprId) -> bool {
        let given = |arg: &Arg| matches!(arg, Arg::Op { .. });
        matches!(self.ir.expr(reader), Expr::Apply { args, .. } if args.iter().any(given))
            || matches!(self.ir.expr(body), Expr::Subst { bindings, .. }
                if bindings.iter().any(|binding| given(&binding.value)))
    }

    /// Whether `e` primes a local name or an operator given to it, also where
    /// an instance binds a primed declaration to one, as `N(s)!Set` does with
    /// `N(p) == INSTANCE M WITH u <- p` and `Set == u' = 0`. True where that
    /// cannot be told.
    fn primes_a_name(&self, e: ExprId, at: usize) -> bool {
        self.primes(e, at).0 || self.follows(e, at, |node, primed| primed && names(node))
    }

    /// Whether `found` accepts something that evaluating `e` reads, given
    /// whether it is read in the next state. A declaration that an instance
    /// binds is given to `found`, and read as what it is bound to. True if an
    /// instance was not entered.
    fn follows(&self, e: ExprId, at: usize, found: impl Fn(&Expr, bool) -> bool) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![(e, at, false)];
        while let Some((e, here, primed)) = pending.pop() {
            if !seen.insert((e, here, primed)) {
                continue;
            }
            let node = self.ir.expr(e);
            let inside = self.numbers.get(&(e, here)).copied();
            if inside.is_none() && matches!(node, Expr::Subst { .. }) {
                return true;
            }
            if found(node, primed) {
                return true;
            }
            if let Expr::SubstRef { decl, primed: own } = node
                && let Some((_, value, outer)) = self.binding(*decl, here)
            {
                match value {
                    Arg::Expr { expr, .. } => pending.push((*expr, outer, *own || primed)),
                    Arg::Op { .. } => return true,
                }
                continue;
            }
            self.reads(e, here, inside, &mut |e, at, next| {
                pending.push((e, at, primed || next));
            });
        }
        false
    }

    /// The variables of the root module that `e` primes. `None` if it primes a
    /// name, enters an instance, asks about enabledness itself (apart from
    /// being such a question) or primes anything that is no such variable.
    fn steps_apart(&self, e: ExprId, at: usize) -> Option<BTreeSet<VarId>> {
        if self.primes(e, at).0 {
            return None;
        }
        let mut found = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut pending = vec![(e, at, false)];
        while let Some((read, here, primed)) = pending.pop() {
            if !seen.insert((read, here, primed)) {
                continue;
            }
            let node = self.ir.expr(read);
            match node {
                Expr::Subst { .. } => return None,
                Expr::Enabled(_) | Expr::Wf { .. } | Expr::Sf { .. } if read != e => return None,
                Expr::Var { var, primed: own } if *own || primed => {
                    found.insert(*var);
                }
                Expr::SubstRef { decl, primed: own }
                    if (*own || primed) && self.ir.decl(*decl).variable =>
                {
                    found.insert(self.root_variable(*decl, here)?);
                }
                _ => {}
            }
            self.reads(read, here, None, &mut |e, at, next| {
                pending.push((e, at, primed || next));
            });
        }
        Some(found)
    }

    /// Whether an operator that `e` passes primes a local name, and whether it
    /// primes a variable, if one reads a name. One that primes a name counts as
    /// both, as does one that is itself a parameter.
    fn passes_a_name(&self, e: ExprId, at: usize) -> Option<(bool, bool)> {
        let Expr::Apply { args, .. } = self.ir.expr(e) else {
            return None;
        };
        let ops = args.iter().filter_map(|arg| match arg {
            Arg::Op { op, .. } => Some(op),
            Arg::Expr { .. } => None,
        });
        if ops.clone().any(|op| matches!(op, OpRef::Param(_))) {
            return Some((true, true));
        }
        ops.flat_map(|op| self.applied(op, at))
            .filter(|(body, _)| super::temporal::reaches(self.ir, *body, names))
            .map(|(body, at)| self.primes(body, at))
            .map(|(name, variable)| (name, name || variable))
            .reduce(|one, other| (one.0 || other.0, one.1 || other.1))
    }

    /// Whether the instance `at` binds its variables to different variables of
    /// the root module, by their names or by definitions that are one.
    fn renames_only(&self, at: usize) -> bool {
        let Some(instance) = at.checked_sub(1).and_then(|i| self.instances.get(i)) else {
            return true;
        };
        let Expr::Subst { bindings, .. } = self.ir.expr(instance.subst) else {
            return false;
        };
        let mut found = HashSet::new();
        bindings
            .iter()
            .filter(|binding| self.ir.decl(binding.decl).variable)
            .all(|binding| {
                self.root_variable(binding.decl, at)
                    .is_some_and(|var| found.insert(var))
            })
    }

    /// The variable of the root module that `decl` is in the instance `at`.
    fn root_variable(&self, decl: DeclId, at: usize) -> Option<VarId> {
        let (mut decl, mut at) = (decl, at);
        while let Some((_, value, outer)) = self.binding(decl, at) {
            let Arg::Expr { expr, .. } = value else {
                return None;
            };
            let mut read = (*expr, outer);
            let mut seen = HashSet::new();
            while let Expr::Def(d) = self.ir.expr(read.0) {
                let bodies: BTreeSet<Place> = self.bodies(*d, read.1).into_iter().collect();
                if bodies.len() != 1 || !seen.insert(read) {
                    return None;
                }
                read = bodies.into_iter().next()?;
            }
            match self.ir.expr(read.0) {
                Expr::Var { var, primed: false } => return Some(*var),
                Expr::SubstRef {
                    decl: next,
                    primed: false,
                } => (decl, at) = (*next, read.1),
                _ => return None,
            }
        }
        self.ir.decl(decl).var
    }

    /// Whether `e` is written in `outer`: as an operand, or as what a `LET`
    /// defines.
    fn holds(&self, outer: ExprId, e: ExprId) -> bool {
        let node = self.ir.expr(outer);
        let mut held = matches!(node, Expr::Let { defs, .. }
            if defs.iter().any(|d| self.ir.def(*d).body == e));
        node.for_each_child(|child| held |= child == e);
        held
    }

    /// Whether the application or `LET` `e` gives a name to an expression that
    /// reads the next state.
    fn passes_a_prime(&self, e: ExprId, at: usize) -> bool {
        let primed = |e| self.primed(e, at);
        match self.ir.expr(e) {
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
                        Arg::Op { op, .. } => given.extend(self.applied(op, at)),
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
    /// written outside it, or that it gives to an operator it is passed.
    fn brought(&self, asked: ExprId, at: usize) -> Vec<Place> {
        self.given_around(asked, at, true, |_| true)
    }

    /// What the places around `asked` give a name to, a `LET` only with `lets`,
    /// and the applications in [`Self::unfollowed`] that `counts`.
    fn given_around(
        &self,
        asked: ExprId,
        at: usize,
        lets: bool,
        counts: impl Fn(&Place) -> bool,
    ) -> Vec<Place> {
        let unfollowed = self.unfollowed.iter().filter(|place| counts(place));
        let mut brought: Vec<Place> = unfollowed.flat_map(|(e, at)| self.given(*e, *at)).collect();
        let mut seen = HashSet::new();
        let mut pending = vec![(asked, at)];
        while let Some(place) = pending.pop() {
            for reader in self.readers.get(&place).into_iter().flatten() {
                if seen.insert(*reader) {
                    if lets || !matches!(self.ir.expr(reader.0), Expr::Let { .. }) {
                        brought.extend(self.given(reader.0, reader.1));
                    }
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
    /// written out as. `None` if that is an operator. `own` is an instance
    /// that has variables of its own, and the declarations it has none for.
    fn unknown(
        &self,
        mut decl: DeclId,
        mut at: usize,
        own: Option<(usize, &BTreeSet<DeclId>)>,
    ) -> Option<(Unknown, Written)> {
        let mut unknown = None;
        loop {
            let Some((found, value, outer)) = self.binding(decl, at) else {
                let var = self.ir.decl(decl).var?;
                return Some((unknown.unwrap_or(Unknown::Root(var)), Written::Root(var)));
            };
            let unknown = *unknown.get_or_insert(Unknown::Bound(decl, found));
            if own.is_some_and(|(owner, renamed)| {
                owner == found && self.ir.decl(decl).variable && !renamed.contains(&decl)
            }) {
                return Some((unknown, Written::Own(decl)));
            }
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
    fn merges(&mut self, asked: ExprId, at: usize, allowed: Allowed<'_>) -> bool {
        let owner = match allowed {
            Allowed::Own(renamed) => Some((at, renamed)),
            Allowed::Variables | Allowed::OneExpression => None,
        };
        let mut unknowns: HashMap<Written, Unknown> = HashMap::new();
        let mut expression = None;
        let mut one_to_one = |found: Option<(Unknown, Written)>| {
            found.is_some_and(|(unknown, written)| {
                let few = !matches!(written, Written::Expression(..))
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
                        _ if !one_to_one(self.unknown(*decl, here, owner)) => return true,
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
        // A local name can stand for any of the instance's variables.
        locals && !self.variables(at, owner).into_iter().all(&mut one_to_one)
    }

    /// Whether `here` is the instance `at` or was entered from inside it.
    fn inside(&self, mut here: usize, at: usize) -> bool {
        while here != at {
            let Some(instance) = here.checked_sub(1).and_then(|i| self.instances.get(i)) else {
                return false;
            };
            here = instance.outer;
        }
        true
    }

    /// Whether a part of `asked`, a question in the instance `at`, reads the
    /// next state and is written outside that instance.
    fn foreign(&mut self, asked: ExprId, at: usize) -> bool {
        let ir = self.ir;
        // Whether a local name is read, and whether one is read primed.
        let (mut named, mut named_primed) = (false, false);
        let mut followed = (false, false, 0);
        // What a local name can stand for, and whether it comes from outside.
        let mut given: Vec<(Place, bool)> = self
            .brought(asked, at)
            .into_iter()
            .map(|place| (place, false))
            .collect();
        let mut seen = HashSet::new();
        let mut pending = vec![(asked, at, false, false)];
        loop {
            let Some((e, here, primed, outside)) = pending.pop() else {
                let next = (named, named_primed, given.len());
                if !named || followed == next {
                    return false;
                }
                followed = next;
                let again = given
                    .iter()
                    .map(|&((e, at), out)| (e, at, named_primed, out));
                pending.extend(again);
                continue;
            };
            // What is read from outside stays so, whatever it enters.
            let outside = outside || !self.inside(here, at);
            if !seen.insert((e, here, primed, outside)) {
                continue;
            }
            given.extend(
                self.given(e, here)
                    .into_iter()
                    .map(|place| (place, outside)),
            );
            let node = ir.expr(e);
            match node {
                // An instance reads its own variables as bound declarations.
                Expr::Var { primed: own, .. } if *own || primed => return true,
                Expr::SubstRef { decl, primed: own } => {
                    let (primed, variable) = (*own || primed, ir.decl(*decl).variable);
                    if primed && variable && outside {
                        return true;
                    }
                    match self.binding(*decl, here) {
                        Some((found, _, _)) if variable && (!primed || found == at) => {}
                        Some((_, Arg::Expr { expr, .. }, outer)) => {
                            pending.push((*expr, outer, primed, outside));
                        }
                        None if primed && variable => return true,
                        Some((_, Arg::Op { .. }, _)) | None => {}
                    }
                }
                Expr::Local(_) => {
                    named = true;
                    named_primed |= primed;
                }
                _ => {}
            }
            if node
                .op_refs()
                .into_iter()
                .any(|op| matches!(op, OpRef::Param(_)))
            {
                named = true;
                named_primed |= primed;
            }
            let entered = self.successors(e, here, &mut |e, at, next| {
                pending.push((e, at, primed || next, outside));
            });
            if !entered {
                return true;
            }
        }
    }

    /// What each variable that the instance `at` or one around it binds is, as
    /// [`Self::unknown`] has it.
    fn variables(
        &self,
        mut at: usize,
        own: Option<(usize, &BTreeSet<DeclId>)>,
    ) -> Vec<Option<(Unknown, Written)>> {
        let mut found = Vec::new();
        while let Some(instance) = at.checked_sub(1).and_then(|i| self.instances.get(i)) {
            if let Expr::Subst { bindings, .. } = self.ir.expr(instance.subst) {
                let bound = bindings.iter().map(|binding| binding.decl);
                found.extend(
                    bound
                        .filter(|decl| self.ir.decl(*decl).variable)
                        .map(|decl| self.unknown(decl, at, own)),
                );
            }
            at = instance.outer;
        }
        found
    }

    /// The bodies of the definition `d` of the instance `at` and of the one the
    /// configuration replaces it with. None for a standard operator or a value.
    fn bodies(&self, d: DefId, at: usize) -> Vec<Place> {
        let mut bodies = Vec::new();
        for d in [d, self.m.evaluator.redirected(d)] {
            let def = self.ir.def(d);
            if def.std.is_none()
                && !(def.params.is_empty() && self.m.evaluator.is_value_override(d))
            {
                bodies.push((def.body, at));
            }
        }
        bodies
    }

    /// The bodies of the definition the configuration gives `constant`. It
    /// names definitions of the root module.
    fn configured(&self, constant: Option<ConstId>) -> Vec<Place> {
        match constant.and_then(|constant| self.m.evaluator.constant_binding(constant)) {
            Some(ConstBinding::Def(d)) => self.bodies(d, 0),
            _ => Vec::new(),
        }
    }

    /// The bodies of the operator `op` as named in the instance `at`: of a
    /// definition, or of what the instances and the configuration bind an
    /// operator constant to. None for a parameter, whose operator is found
    /// where it is passed ([`Self::given`]).
    fn applied(&self, op: &OpRef, at: usize) -> Vec<Place> {
        let (mut op, mut at) = (op, at);
        loop {
            match op {
                OpRef::Def(d) => return self.bodies(*d, at),
                OpRef::Const(constant) => return self.configured(Some(*constant)),
                OpRef::Subst(decl) => match self.binding(*decl, at) {
                    // An instance binds it to a name of the place it was
                    // entered from, so this ends at the root module.
                    Some((_, Arg::Op { op: bound, .. }, outer)) => (op, at) = (bound, outer),
                    Some((_, Arg::Expr { expr, .. }, outer)) => return vec![(*expr, outer)],
                    None => return self.configured(self.ir.decl(*decl).constant),
                },
                OpRef::Param(_) | OpRef::Std(_) | OpRef::Builtin(_) | OpRef::Unbound(_) => {
                    return Vec::new();
                }
            }
        }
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
        let inside = if matches!(self.ir.expr(e), Expr::Subst { .. }) {
            self.enter(e, at)
        } else {
            None
        };
        self.reads(e, at, inside, visit);
        inside.is_some() || !matches!(self.ir.expr(e), Expr::Subst { .. })
    }

    /// Visits what [`Self::successors`] does. `inside` is the number of the
    /// instance that `e` enters.
    fn reads(
        &self,
        e: ExprId,
        at: usize,
        inside: Option<usize>,
        visit: &mut dyn FnMut(ExprId, usize, bool),
    ) {
        let ir = self.ir;
        let node = ir.expr(e);
        let mut read = Vec::new();
        match node {
            Expr::Def(d) => read.extend(self.bodies(*d, at)),
            Expr::Let { defs, .. } => {
                read.extend(defs.iter().flat_map(|d| self.bodies(*d, at)));
            }
            Expr::Const(constant) => read.extend(self.configured(Some(*constant))),
            Expr::SubstRef { decl, .. } if self.binding(*decl, at).is_none() => {
                read.extend(self.configured(ir.decl(*decl).constant));
            }
            _ => {}
        }
        for op in node.op_refs() {
            read.extend(self.applied(op, at));
        }
        for (body, at) in read {
            visit(body, at, false);
        }
        match node {
            Expr::Subst { bindings, body } => {
                for binding in bindings {
                    if let Arg::Expr { expr, .. } = binding.value {
                        visit(expr, at, false);
                    }
                }
                if let Some(inside) = inside {
                    visit(*body, inside, false);
                }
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
    }
}
