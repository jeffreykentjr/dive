//! Temporal properties under fairness: a fair-cycle search over the reached
//! graph.
//!
//! The graph is the model's (guard, effect) pairs, between reached states
//! inside the `CONSTRAINT`, plus a stuttering self-loop on each of them. The
//! planner and tableau live outside this crate; a [`Property`] is their
//! plain-data export: the negation of one property under the behavior's
//! fairness. The product with a tableau has a fair cycle exactly when the
//! property has a violating behavior (Emerson-Lei, with a Streett pair for
//! each strong fairness).

#![allow(
    clippy::needless_range_loop,
    reason = "a node and an edge index several parallel tables"
)]

use std::collections::BTreeSet;

mod explicit;
mod mapped;
mod projected;
mod stepped;

pub use explicit::{EXACT_STATES, Explicit, NODE_LIMIT};

use dive_ir::{Expr, ExprId, Slot, VarId};
use num_bigint::BigUint;

use crate::bdd::{Bdd, Bit};
use crate::branches::Call;
use crate::dialect;
use crate::error::{Error, require};
use crate::eval::{self, families::enabled};
use crate::model::{Assigned, Cx, Effect, Env, Escaped, Lazy, Parts};
use crate::ops;
use crate::partition;
use crate::pyjson::Json;
use crate::pyrepr::Key;
use crate::report::{Count, Ending, Row};
use crate::search;
use crate::step_box;
use crate::value::{Atom as Scalar, Value};
use crate::witness::{StateValues, Trace};

/// A bound value of an atom's scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Binding {
    /// A value in the trace value form.
    Value(serde_json::Value),
    /// An unevaluated operator argument and its own scope.
    Lazy(ExprId, Vec<(u32, Binding)>),
}

/// What an atom asks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Test {
    /// The expression is true.
    Predicate,
    /// `ENABLED A`, or `ENABLED <<A>>_sub`.
    Enabled(Option<ExprId>),
    /// `~ENABLED A`.
    NegatedEnabled(ExprId),
    /// `<<A>>_sub`.
    Nonstuttering(ExprId),
    /// `<<A>>_sub`, where `A` reads the successor through a refinement
    /// mapping and so assigns no variable of the model.
    Mapped(ExprId),
}

/// A variable of an instance that a refinement mapping binds to an
/// expression. `ENABLED` of the instance's action asks for a successor of the
/// instance's own state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Own {
    /// The variable, after every variable of the model.
    pub var: VarId,
    /// Its name.
    pub name: String,
    /// Its value in the current state.
    pub value: ExprId,
}

/// The refusal of a question about enabledness whose expression asks
/// something else ([`Atom::merged`]).
pub const MERGED: &str = "ENABLED, WF or SF inside an instance that binds a variable of the action to an expression, or two to one variable";

/// An atom of the plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    /// Whether it asks for enabledness inside an instance and writing the
    /// instance out made one unknown an expression. The
    /// expression then holds in no more states than the question does. Only
    /// a projected update shows that it holds in all of them.
    pub merged: bool,
    /// Whether it reads a step.
    pub action: bool,
    /// What it asks.
    pub test: Test,
    /// Its expression.
    pub expr: ExprId,
    /// Its scope.
    pub slots: Vec<(u32, Binding)>,
    /// The instance's own state, for an `ENABLED` under a refinement mapping.
    pub own: Vec<Own>,
}

/// A boolean condition over atoms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// Constant.
    Bool(bool),
    /// Atom by index.
    Atom(usize),
    /// Negation.
    Not(usize),
    /// Conjunction.
    And(Vec<usize>),
    /// Disjunction.
    Or(Vec<usize>),
}

/// Nodes and root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cond {
    /// Children precede parents.
    pub nodes: Vec<Node>,
    /// The result.
    pub root: usize,
}

/// A tableau node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableauNode {
    /// Atom index and required truth.
    pub literals: Vec<(usize, bool)>,
    /// Following nodes.
    pub successors: Vec<usize>,
    /// Promise bits.
    pub fulfilled: Vec<bool>,
}

/// One conjunction of cycle conditions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alternative {
    /// On every cycle edge.
    pub always: Vec<Cond>,
    /// Infinitely often.
    pub recurring: Vec<Cond>,
}

/// A tableau and its alternatives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Component {
    /// Nodes.
    pub nodes: Vec<TableauNode>,
    /// Initial nodes.
    pub roots: Vec<usize>,
    /// Number of promises.
    pub promises: usize,
    /// Alternatives.
    pub alternatives: Vec<Alternative>,
}

/// Which finite prefixes refute a property: every behavior that starts with
/// one violates it. TLC ends such a check with a finite trace and the exit
/// status of a safety error (D-055).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refuted {
    /// None that the planner knows of.
    Never,
    /// Every one: the property is false of every behavior.
    Always,
    /// A path that ends in one of these nodes of the tableau, listed for each
    /// component.
    At(Vec<Vec<usize>>),
}

/// The negation of one property under the behavior's fairness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Property {
    /// Its name.
    pub name: String,
    /// The atoms.
    pub atoms: Vec<Atom>,
    /// Components.
    pub components: Vec<Component>,
    /// Strong fairness pairs `(persistent, recurring)`.
    pub pairs: Vec<(Cond, Cond)>,
    /// The finite prefixes that refute the property.
    pub refuted: Refuted,
}

/// A violating behavior.
#[derive(Debug)]
pub struct Lasso {
    /// The violated property.
    pub property: String,
    /// The states.
    pub states: Vec<StateValues>,
    /// The state the last one steps back to.
    pub back_to: usize,
    /// Whether the cycle is one stuttering step.
    pub stuttering: bool,
}

struct Edge {
    guard: Bdd,
    /// Destinations reached from the guard. Stuttering needs no filter.
    range: Option<Bdd>,
    change: Vec<(Bit, Bdd)>,
    /// `None` for stuttering.
    parts: Option<Parts>,
}

fn environment(cx: &mut Cx<'_>, slots: &[(u32, Binding)]) -> Result<Env, Error> {
    let mut env = Env::default();
    for (slot, binding) in slots {
        match binding {
            Binding::Value(value) => {
                let value = ops::literal(cx, value)?;
                env.locals.insert(Slot(*slot), as_quantified(cx, value));
            }
            Binding::Lazy(body, inner) => {
                let scope = environment(cx, inner)?;
                env.bind_lazy(Slot(*slot), Lazy::new(*body, scope));
            }
        }
    }
    Ok(env)
}

/// `value` as a quantifier would bind it: a record of scalars is one scalar
/// of the layout, which a tuple can hold, not the function on its field
/// names that a literal reads as.
fn as_quantified(cx: &Cx<'_>, value: Value) -> Value {
    match (&value, scalar(cx, &value)) {
        (Value::Function(_), Some(key)) => {
            Scalar::from_iter([(key, cx.manager.constant(true))]).into()
        }
        _ => value,
    }
}

/// The one key a constant scalar or record of scalars has.
fn scalar(cx: &Cx<'_>, value: &Value) -> Option<Key> {
    match value {
        Value::Bool(truth) => (*truth == cx.manager.constant(true) || cx.manager.is_false(truth))
            .then(|| Key::Bool(!cx.manager.is_false(truth))),
        Value::Atom(atom) => {
            let mut live = atom.0.iter().filter(|(_, when)| !cx.manager.is_false(when));
            match (live.next(), live.next()) {
                (Some((key, _)), None) => Some(key.clone()),
                _ => None,
            }
        }
        Value::Function(function) => {
            let mut fields = function
                .0
                .iter()
                .map(|(name, member)| match name {
                    Key::Str(name) => Some((name.clone(), scalar(cx, member)?)),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            fields.sort_by(|left, right| left.0.cmp(&right.0));
            Some(Key::Record(fields))
        }
        _ => None,
    }
}

fn predicate(cx: &mut Cx<'_>, expr: ExprId, env: &Env) -> Result<Bdd, Error> {
    let value = eval::eval(cx, expr, env, &Assigned::default())?;
    dialect::boolean(cx, &value)
}

/// An atom as state predicates: one for a state atom, one per edge for an
/// action atom.
enum Truth {
    State(Bdd),
    Action(Vec<Bdd>),
}

impl Truth {
    fn on(&self, edge: usize) -> &Bdd {
        match self {
            Self::State(f) => f,
            Self::Action(per) => &per[edge],
        }
    }
}

/// A step an action allows: where, to which values, and the bits of the
/// variables it says nothing about.
struct Allowed {
    guard: Bdd,
    effect: Effect,
    free: BTreeSet<Bit>,
}

/// Where the effects `left` and `right` give the same successor, apart from
/// the bits in `free`.
fn same_effect(
    cx: &mut Cx<'_>,
    left: &[(Bit, Bdd)],
    right: &[(Bit, Bdd)],
    free: &BTreeSet<Bit>,
) -> Result<Bdd, Error> {
    let mut bits: Vec<Bit> = left.iter().chain(right).map(|(bit, _)| *bit).collect();
    bits.sort_by_key(|bit| bit.0);
    bits.dedup();
    bits.retain(|bit| !free.contains(bit));
    let mut same = cx.manager.constant(true);
    for bit in bits {
        let current = cx.manager.current(bit)?;
        let find = |list: &[(Bit, Bdd)]| {
            list.iter()
                .find(|(b, _)| *b == bit)
                .map_or_else(|| current.clone(), |(_, f)| f.clone())
        };
        let (a, b) = (find(left), find(right));
        let equal = cx.manager.equiv(&a, &b)?;
        same = cx.manager.and(&same, &equal)?;
    }
    Ok(same)
}

fn atom(cx: &mut Cx<'_>, atom: &Atom, states: &Bdd, edges: &[Edge]) -> Result<Truth, Error> {
    require(!atom.merged, MERGED)?;
    cx.reading(atom.expr, |cx| truth(cx, atom, states, edges))
}

fn truth(cx: &mut Cx<'_>, atom: &Atom, states: &Bdd, edges: &[Edge]) -> Result<Truth, Error> {
    let env = environment(cx, &atom.slots)?;
    Ok(match atom.test {
        Test::Predicate if atom.action => {
            let Expr::StepBox { action, sub } = *cx.ir.expr(atom.expr) else {
                return Err(Error::refusal("temporal action predicate atom"));
            };
            // `[A]_v` is `<<A>>_v` or a step that leaves `v` unchanged.
            step_box::read_subscript(cx, sub, &env)?;
            let taken = steps(cx, action, sub, &env, states, edges, true)?;
            let kept = keeping(cx, sub, edges)?;
            let mut per = Vec::with_capacity(edges.len());
            for (taken, kept) in taken.iter().zip(&kept) {
                per.push(cx.manager.or(taken, kept)?);
            }
            Truth::Action(per)
        }
        Test::Predicate => Truth::State(predicate(cx, atom.expr, &env)?),
        Test::Enabled(sub) => Truth::State(mapped::over(cx, &atom.own, |cx| {
            enabled::enabled(cx, atom.expr, &env, sub)
        })?),
        Test::NegatedEnabled(action) => {
            let on = mapped::over(cx, &atom.own, |cx| enabled::enabled(cx, action, &env, None))?;
            Truth::State(cx.manager.not(&on)?)
        }
        Test::Mapped(sub) => {
            require(atom.action, "a state atom over a step")?;
            step_box::read_subscript(cx, sub, &env)?;
            Truth::Action(stepped::steps(cx, atom.expr, sub, &env, edges, false)?)
        }
        Test::Nonstuttering(sub) => {
            require(atom.action, "a state atom over a step")?;
            // Every state has a stuttering edge, so TLC reads the subscript in
            // each of them, whatever the action allows. In `WF_v(A)` TLC does
            // not read `v` while `A` is never enabled; that is refused too.
            step_box::read_subscript(cx, sub, &env)?;
            let per = steps(cx, atom.expr, sub, &env, states, edges, false)?;
            Truth::Action(per)
        }
    })
}

/// Where each edge is an `action` step that changes `sub`; `boxed` for the
/// action of `[A]_v`.
fn steps(
    cx: &mut Cx<'_>,
    action: ExprId,
    sub: ExprId,
    env: &Env,
    states: &Bdd,
    edges: &[Edge],
    boxed: bool,
) -> Result<Vec<Bdd>, Error> {
    let mut witnesses = Vec::new();
    let empty = Assigned::default();
    let call = Call {
        expr: action,
        env,
        init: false,
        guard: states.clone(),
        assigned: &empty,
        action_conjunct: false,
    };
    let walked = dialect::branches(cx, &call, &mut |cx, guard, values| {
        let same = step_box::unchanged(cx, sub, env, values)?;
        let changed = cx.manager.not(&same)?;
        let guard = cx.manager.and(&guard, &changed)?;
        if !cx.manager.is_false(&guard) {
            witnesses.push(witness(cx, &guard, values)?);
        }
        Ok(())
    });
    match walked {
        // The action gives an expression over the variables its next value,
        // and so not the variables.
        Err(Error::FreePrime(_)) => return stepped::steps(cx, action, sub, env, edges, boxed),
        walked => walked?,
    }
    let mut per = Vec::with_capacity(edges.len());
    for edge in edges {
        let mut holds = cx.manager.constant(false);
        for allowed in &witnesses {
            let same = same_effect(cx, &edge.change, &allowed.effect, &allowed.free)?;
            let both = cx.manager.and(&allowed.guard, &same)?;
            holds = cx.manager.or(&holds, &both)?;
        }
        per.push(holds);
    }
    Ok(per)
}

/// Where each edge leaves `sub`, a tuple of variables, unchanged.
fn keeping(cx: &mut Cx<'_>, sub: ExprId, edges: &[Edge]) -> Result<Vec<Bdd>, Error> {
    let mut vars = BTreeSet::new();
    crate::spec::variables(cx, sub, &mut vars)?;
    let mut bits = BTreeSet::new();
    for (path, leaf) in cx.model.layout.iter() {
        let owner = |&var: &usize| match (path.first(), cx.model.names.get(var)) {
            (Some(Key::Model(name)), Some(var)) => name == var,
            _ => false,
        };
        if vars.iter().any(owner) {
            bits.extend(leaf.bits.iter().map(|bit| bit.0));
        }
    }
    let mut per = Vec::with_capacity(edges.len());
    for edge in edges {
        let written: Vec<(Bit, Bdd)> = edge
            .change
            .iter()
            .filter(|(bit, _)| bits.contains(&bit.0))
            .cloned()
            .collect();
        per.push(same_effect(cx, &written, &[], &BTreeSet::new())?);
    }
    Ok(per)
}

/// The step to `values` where `guard` holds, without the sources from which
/// it leaves the layout: no edge of the graph, whose states are all inside,
/// is that step. A declared layout records those sources as invalid, an
/// inferred one as escaped.
///
/// A variable the action leaves unassigned can take any value, so an edge is
/// the action's step whatever that variable does on it. The walk refuses a
/// guard or a subscript that reads such a value.
fn witness(cx: &mut Cx<'_>, guard: &Bdd, values: &Assigned) -> Result<Allowed, Error> {
    let (values, free) = completed(cx, values)?;
    let none = cx.manager.constant(false);
    let recorded = cx.model.swap_invalid(none);
    let escaped = cx.model.swap_escaped(Escaped::new());
    cx.model.comparing = true;
    let change = dialect::encode(cx, &values, Some(guard));
    cx.model.comparing = false;
    let outside = cx.model.swap_invalid(recorded);
    let left = cx.model.swap_escaped(escaped);
    let change = change?;
    let inside = cx.manager.not(&outside)?;
    let mut inside = cx.manager.and(guard, &inside)?;
    for (when, predicate) in left {
        // Under the same guard the predicate alone says it, without the set
        // of states where both hold.
        let sources = if when == *guard {
            predicate
        } else {
            cx.manager.and(&when, &predicate)?
        };
        let stays = cx.manager.not(&sources)?;
        inside = cx.manager.and(&inside, &stays)?;
    }
    Ok(Allowed {
        guard: inside,
        effect: partition::effect(&change),
        free,
    })
}

/// `values` with the current value of every variable it leaves out, and the
/// bits of those variables.
fn completed(cx: &Cx<'_>, values: &Assigned) -> Result<(Assigned, BTreeSet<Bit>), Error> {
    let mut all = values.clone();
    let mut names = BTreeSet::new();
    for (var, value) in cx.model.state.iter() {
        if values.get(var).is_none() {
            all.insert(*var, value.clone());
            let name = cx.model.names.get(var.index());
            names.insert(name.ok_or_else(|| Error::Bug("a variable without a name".to_owned()))?);
        }
    }
    let mut free = BTreeSet::new();
    if !names.is_empty() {
        for (path, leaf) in cx.model.layout.iter() {
            if matches!(path.first(), Some(Key::Model(name)) if names.contains(name)) {
                free.extend(&leaf.bits);
            }
        }
    }
    Ok((all, free))
}

fn condition(cx: &mut Cx<'_>, cond: &Cond, atoms: &[Truth], edge: usize) -> Result<Bdd, Error> {
    let mut values: Vec<Bdd> = Vec::with_capacity(cond.nodes.len());
    for node in &cond.nodes {
        let value = match node {
            Node::Bool(b) => cx.manager.constant(*b),
            Node::Atom(a) => atoms[*a].on(edge).clone(),
            Node::Not(c) => cx.manager.not(&values[*c])?,
            Node::And(cs) => {
                let mut out = cx.manager.constant(true);
                for c in cs {
                    out = cx.manager.and(&out, &values[*c])?;
                }
                out
            }
            Node::Or(cs) => {
                let mut out = cx.manager.constant(false);
                for c in cs {
                    out = cx.manager.or(&out, &values[*c])?;
                }
                out
            }
        };
        values.push(value);
    }
    Ok(values[cond.root].clone())
}

/// A set of product states: one set of states per tableau node.
type Set = Vec<Bdd>;

struct Product<'a> {
    edges: &'a [Edge],
    nodes: &'a [TableauNode],
    /// `label[n][e]`: sources from which node `n` may take edge `e`.
    label: Vec<Vec<Bdd>>,
}

impl Product<'_> {
    fn empty(&self, cx: &Cx<'_>) -> Set {
        vec![cx.manager.constant(false); self.nodes.len()]
    }

    fn is_empty(cx: &Cx<'_>, set: &Set) -> bool {
        set.iter().all(|f| cx.manager.is_false(f))
    }

    /// The successors of the states of `from` over edge `e`.
    fn image(&self, cx: &mut Cx<'_>, from: &Bdd, e: usize) -> Result<Bdd, Error> {
        let edge = &self.edges[e];
        match &edge.parts {
            Some(parts) => search::image(cx, from, &edge.guard, parts),
            None => Ok(from.clone()),
        }
    }

    /// The successors of `from` under the edge labels `t`.
    fn post(&self, cx: &mut Cx<'_>, from: &Set, t: &[Vec<Bdd>]) -> Result<Set, Error> {
        let mut out = self.empty(cx);
        for (n, states) in from.iter().enumerate() {
            if cx.manager.is_false(states) {
                continue;
            }
            for e in 0..self.edges.len() {
                let sources = cx.manager.and(states, &t[n][e])?;
                if cx.manager.is_false(&sources) {
                    continue;
                }
                let next = self.image(cx, &sources, e)?;
                for &m in &self.nodes[n].successors {
                    out[m] = cx.manager.or(&out[m], &next)?;
                }
            }
        }
        Ok(out)
    }

    /// The sources in node `n` that take edge `e` into `to`.
    fn pre_edge(
        &self,
        cx: &mut Cx<'_>,
        to: &Set,
        n: usize,
        e: usize,
        t: &[Vec<Bdd>],
    ) -> Result<Bdd, Error> {
        let mut into = cx.manager.constant(false);
        for &m in &self.nodes[n].successors {
            into = cx.manager.or(&into, &to[m])?;
        }
        if cx.manager.is_false(&into) || cx.manager.is_false(&t[n][e]) {
            return Ok(cx.manager.constant(false));
        }
        // Every label in t implies this edge's guard, even after fairness
        // narrows it. Targets outside its image can only yield sources the
        // label rejects. Remove them before substituting the update.
        let edge = &self.edges[e];
        if let Some(range) = &edge.range {
            into = cx.manager.and(&into, range)?;
            if cx.manager.is_false(&into) {
                return Ok(into);
            }
        }
        let before = cx.manager.compose(&into, &edge.change)?;
        cx.manager.and(&before, &t[n][e])
    }

    fn pre(&self, cx: &mut Cx<'_>, to: &Set, t: &[Vec<Bdd>]) -> Result<Set, Error> {
        let mut out = self.empty(cx);
        for n in 0..self.nodes.len() {
            for e in 0..self.edges.len() {
                let sources = self.pre_edge(cx, to, n, e, t)?;
                out[n] = cx.manager.or(&out[n], &sources)?;
            }
        }
        Ok(out)
    }

    /// The states of `z` that reach, inside `z`, an edge of `goal`.
    fn reaching(
        &self,
        cx: &mut Cx<'_>,
        z: &Set,
        t: &[Vec<Bdd>],
        goal: &[Vec<Bdd>],
    ) -> Result<Set, Error> {
        let mut y = self.empty(cx);
        for n in 0..self.nodes.len() {
            for e in 0..self.edges.len() {
                let sources = self.pre_edge(cx, z, n, e, t)?;
                let sources = cx.manager.and(&sources, &goal[n][e])?;
                y[n] = cx.manager.or(&y[n], &sources)?;
            }
            y[n] = cx.manager.and(&y[n], &z[n])?;
        }
        let within = closure(cx, self, &y, z, t, true)?;
        Ok(within)
    }
}

fn intersect(cx: &mut Cx<'_>, a: &Set, b: &Set) -> Result<Set, Error> {
    a.iter().zip(b).map(|(x, y)| cx.manager.and(x, y)).collect()
}

fn union(cx: &mut Cx<'_>, a: &Set, b: &Set) -> Result<Set, Error> {
    a.iter().zip(b).map(|(x, y)| cx.manager.or(x, y)).collect()
}

fn minus(cx: &mut Cx<'_>, a: &Set, b: &Set) -> Result<Set, Error> {
    let mut out = Vec::with_capacity(a.len());
    for (x, y) in a.iter().zip(b) {
        let not = cx.manager.not(y)?;
        out.push(cx.manager.and(x, &not)?);
    }
    Ok(out)
}

/// One concrete product state.
#[derive(Clone)]
struct Point {
    node: usize,
    bits: Vec<bool>,
}

fn pick(cx: &mut Cx<'_>, set: &Set) -> Result<Option<Point>, Error> {
    let bits: Vec<Bit> = cx.model.variables().collect();
    for (node, states) in set.iter().enumerate() {
        if let Some(point) = cx.manager.pick(states, &bits)? {
            return Ok(Some(Point { node, bits: point }));
        }
    }
    Ok(None)
}

fn cube(cx: &mut Cx<'_>, point: &[bool]) -> Result<Bdd, Error> {
    let literals: Vec<(Bit, bool)> = cx.model.variables().zip(point.iter().copied()).collect();
    cx.manager.cube(&literals)
}

fn single(cx: &mut Cx<'_>, product: &Product<'_>, point: &Point) -> Result<Set, Error> {
    let mut set = product.empty(cx);
    set[point.node] = cube(cx, &point.bits)?;
    Ok(set)
}

fn closure(
    cx: &mut Cx<'_>,
    product: &Product<'_>,
    from: &Set,
    within: &Set,
    t: &[Vec<Bdd>],
    backward: bool,
) -> Result<Set, Error> {
    let mut seen = from.clone();
    // Only the states found last can lead to new ones.
    let mut newest = from.clone();
    while !Product::is_empty(cx, &newest) {
        cx.limits.check()?;
        let more = if backward {
            product.pre(cx, &newest, t)?
        } else {
            product.post(cx, &newest, t)?
        };
        let more = intersect(cx, &more, within)?;
        newest = minus(cx, &more, &seen)?;
        seen = union(cx, &seen, &newest)?;
    }
    Ok(seen)
}

/// `walk`, whose last point is in the last of `layers`, continued back to the
/// first layer and turned around.
fn walk_back(
    cx: &mut Cx<'_>,
    product: &Product<'_>,
    layers: &[Set],
    t: &[Vec<Bdd>],
    mut walk: Vec<Point>,
) -> Result<Vec<Point>, Error> {
    for layer in layers.iter().rev().skip(1) {
        let at = walk[walk.len() - 1].clone();
        let goal = single(cx, product, &at)?;
        let before = product.pre(cx, &goal, t)?;
        let before = intersect(cx, &before, layer)?;
        walk.push(
            pick(cx, &before)?
                .ok_or_else(|| Error::Bug("a layer without a predecessor".to_owned()))?,
        );
    }
    walk.reverse();
    Ok(walk)
}

/// The shortest walk from a state of `from` whose last step is an edge of
/// `goal`, staying in `within`: the states after the first, the first state.
fn path(
    cx: &mut Cx<'_>,
    product: &Product<'_>,
    from: &Set,
    within: &Set,
    t: &[Vec<Bdd>],
    goal: &[Vec<Bdd>],
) -> Result<Vec<Point>, Error> {
    let mut layers: Vec<Set> = vec![from.clone()];
    let mut seen = from.clone();
    loop {
        cx.limits.check()?;
        let layer = layers[layers.len() - 1].clone();
        let mut found = None;
        'search: for n in 0..product.nodes.len() {
            for e in 0..product.edges.len() {
                let sources = product.pre_edge(cx, within, n, e, t)?;
                let sources = cx.manager.and(&sources, &goal[n][e])?;
                let sources = cx.manager.and(&sources, &layer[n])?;
                if !cx.manager.is_false(&sources) {
                    found = Some((n, e, sources));
                    break 'search;
                }
            }
        }
        if let Some((n, e, sources)) = found {
            let mut only = product.empty(cx);
            only[n] = sources;
            let source =
                pick(cx, &only)?.ok_or_else(|| Error::Bug("an empty source".to_owned()))?;
            // The destination of that step.
            let from_cube = cube(cx, &source.bits)?;
            let image = product.image(cx, &from_cube, e)?;
            let mut targets = product.empty(cx);
            for &m in &product.nodes[n].successors {
                targets[m] = cx.manager.and(&image, &within[m])?;
            }
            let target =
                pick(cx, &targets)?.ok_or_else(|| Error::Bug("an empty target".to_owned()))?;
            // Walk back through the layers to the start.
            return walk_back(cx, product, &layers, t, vec![target, source]);
        }
        let next = product.post(cx, &layer, t)?;
        let next = intersect(cx, &next, within)?;
        let next = minus(cx, &next, &seen)?;
        require(
            !Product::is_empty(cx, &next),
            "temporal: goal not reachable",
        )?;
        seen = union(cx, &seen, &next)?;
        layers.push(next);
    }
}

/// The graph of a closed search, and a property's atoms on it.
struct Graph {
    states: Bdd,
    initial: Bdd,
    /// The last edge is stuttering.
    edges: Vec<Edge>,
    atoms: Vec<Truth>,
}

fn graph(cx: &mut Cx<'_>, property: &Property) -> Result<Graph, Error> {
    let reached = cx
        .model
        .complete
        .as_ref()
        .map(|complete| complete.reached.clone())
        .ok_or_else(|| Error::refusal("temporal search needs a closed layered search"))?;
    // An operator undefined in a reached state refuses the property: the
    // search has already checked the reads it recorded.
    cx.model.deferring = None;
    let states = cx.manager.and(&reached, &cx.model.constraint)?;
    let initial = cx.manager.and(&states, &cx.model.initial)?;
    let mut edges = Vec::new();
    let effects: Vec<_> = cx.model.effects.keys().cloned().collect();
    for (guard, effect) in effects {
        let parts = partition::effect_parts(cx, &effect)?;
        let change = effect.to_vec();
        let into = cx.manager.compose(&states, &change)?;
        let guard = cx.manager.and(&guard, &states)?;
        let guard = cx.manager.and(&guard, &into)?;
        let range = search::image(cx, &states, &guard, &parts)?;
        edges.push(Edge {
            guard,
            range: Some(range),
            change,
            parts: Some(parts),
        });
    }
    edges.push(Edge {
        guard: states.clone(),
        range: None,
        change: Vec::new(),
        parts: None,
    });
    let atoms = atoms(cx, property, &states, &edges)?;
    Ok(Graph {
        states,
        initial,
        edges,
        atoms,
    })
}

/// The atoms of `property`, read in `states` only: one may be undefined in a
/// state of the layout that no behavior reaches.
fn atoms(
    cx: &mut Cx<'_>,
    property: &Property,
    states: &Bdd,
    edges: &[Edge],
) -> Result<Vec<Truth>, Error> {
    property
        .atoms
        .iter()
        .map(|a| {
            if let Some(truth) = projected::read(cx, a, states, edges)? {
                return Ok(truth);
            }
            ops::narrowed(cx, states, |cx| atom(cx, a, states, edges))
        })
        .collect()
}

impl Graph {
    fn product<'a>(
        &'a self,
        cx: &mut Cx<'_>,
        component: &'a Component,
    ) -> Result<Product<'a>, Error> {
        let mut label = Vec::with_capacity(component.nodes.len());
        for node in &component.nodes {
            let mut per = Vec::with_capacity(self.edges.len());
            for (e, edge) in self.edges.iter().enumerate() {
                let mut holds = edge.guard.clone();
                for &(a, positive) in &node.literals {
                    let mut f = self.atoms[a].on(e).clone();
                    if !positive {
                        f = cx.manager.not(&f)?;
                    }
                    holds = cx.manager.and(&holds, &f)?;
                }
                per.push(holds);
            }
            label.push(per);
        }
        Ok(Product {
            edges: &self.edges,
            nodes: &component.nodes,
            label,
        })
    }

    fn start(&self, cx: &Cx<'_>, product: &Product<'_>, component: &Component) -> Set {
        let mut start = product.empty(cx);
        for &root in &component.roots {
            start[root] = self.initial.clone();
        }
        start
    }
}

/// A behavior violating `property` among the states of a closed search.
///
/// # Errors
///
/// A refusal of an atom, or a stop.
pub fn check(cx: &mut Cx<'_>, property: &Property) -> Result<Option<Lasso>, Error> {
    let graph = graph(cx, property)?;
    fair_cycle(cx, property, &graph)
}

fn fair_cycle(cx: &mut Cx<'_>, property: &Property, graph: &Graph) -> Result<Option<Lasso>, Error> {
    for component in &property.components {
        let product = graph.product(cx, component)?;
        let start = graph.start(cx, &product, component);
        let whole = vec![graph.states.clone(); component.nodes.len()];
        let all = closure(cx, &product, &start, &whole, &product.label, false)?;
        for alternative in &component.alternatives {
            let found = fair(
                cx,
                &property.pairs,
                &product,
                component,
                alternative,
                &graph.atoms,
                &all,
            )?;
            if let Some(found) = found {
                return extract(cx, &property.name, &product, found, &start, &all).map(Some);
            }
        }
    }
    Ok(None)
}

/// A finite prefix that refutes a property, with the counts of the search
/// that has expanded every state as deep as its last one: where TLC stops.
struct Prefix {
    states: Vec<StateValues>,
    distinct: BigUint,
    generated: BigUint,
    depth: usize,
}

/// The result for a property of the document that every behavior violates, for
/// an engine that searches without this module: the row [`search`] gives, and
/// its candidate. `None` leaves the check to that search, also for a model
/// whose initial states can leave the layout.
///
/// # Errors
///
/// A refusal or a stop. After a refusal the engine can still search.
///
/// ```
/// # use dive_symbolic::{Error, model::Cx, temporal};
/// # fn run(cx: &mut Cx<'_>) -> Result<(), Error> {
/// if let Some((row, trace)) = temporal::decided(cx)? {
///     // Every behavior violates the property that `trace` names.
/// }
/// # Ok(())
/// # }
/// ```
pub fn decided(cx: &mut Cx<'_>) -> Result<Option<(Row, Trace)>, Error> {
    if cx.model.symmetry || cx.model.doc.require_unconstrained_actions().is_err() {
        return Ok(None);
    }
    let initial = cx.model.initial.clone();
    if cx.model.leaves_layout(cx.manager, &initial)? {
        return Ok(None);
    }
    let properties = cx.model.doc.temporal.clone();
    at_start(cx, &properties)
}

/// The result for a property that every behavior violates, before the search.
/// TLC stops once it has expanded one initial state, so an error deeper in the
/// model does not come first. `None` leaves the check to the search: there is
/// no such property, an initial state fails a check of its own, or a step from
/// the chosen one does.
fn at_start(cx: &mut Cx<'_>, properties: &[Property]) -> Result<Option<(Row, Trace)>, Error> {
    let Some(property) = properties.iter().find(|p| p.refuted == Refuted::Always) else {
        return Ok(None);
    };
    let initial = cx.model.initial.clone();
    let initial_inside = cx.manager.and(&initial, &cx.model.constraint)?;
    let sources = match search::layer_violation(cx, 1, &initial)? {
        None => initial_inside.clone(),
        Some((Ending::Deadlock, stuck)) => {
            let moving = cx.manager.not(&stuck)?;
            cx.manager.and(&initial_inside, &moving)?
        }
        Some(_) => return Ok(None),
    };
    let bits: Vec<Bit> = cx.model.variables().collect();
    let Some(bits) = cx.manager.pick(&sources, &bits)? else {
        return Ok(None);
    };
    let expanded = cube(cx, &bits)?;
    if search::unsafe_step(cx, &expanded)? {
        return Ok(None);
    }
    let (prefix, seen) = one_expanded(cx, &initial_inside, &bits)?;
    let mut row = search::success(
        cx,
        prefix.depth,
        &seen,
        Count(prefix.distinct.clone()),
        Count(prefix.generated.clone()),
        false,
    )?;
    let trace = report(cx, &property.name, prefix, &mut row);
    Ok(Some((row, trace)))
}

/// The prefix that is the initial state `bits`, one of `initial`, and the
/// states a search has seen once it has expanded that state.
fn one_expanded(
    cx: &mut Cx<'_>,
    initial: &Bdd,
    bits: &crate::model::Point,
) -> Result<(Prefix, Bdd), Error> {
    let expanded = cube(cx, bits)?;
    let mut seen = initial.clone();
    for (guard, parts) in search::actions(cx)? {
        let next = search::image(cx, &expanded, &guard, &parts)?;
        let next = cx.manager.and(&next, &cx.model.constraint)?;
        seen = cx.manager.or(&seen, &next)?;
    }
    let depth = if seen == *initial { 1 } else { 2 };
    let states = vec![dialect::decode(cx, bits)?];
    let prefix = prefix_counts(cx, states, &expanded, &seen, depth)?;
    Ok((prefix, seen))
}

/// Reports `prefix` in `row` as the violation of the property `name`.
fn report(cx: &Cx<'_>, name: &str, prefix: Prefix, row: &mut Row) -> Trace {
    let ending = Ending::BadPrefix {
        name: name.to_owned(),
    };
    row.insert("verdict", ending.verdict())
        .insert("distinct", Count(prefix.distinct))
        .insert("generated", Count(prefix.generated))
        .insert("depth", prefix.depth)
        .insert("ending", ending.to_json());
    Trace {
        variables: cx.model.names.clone(),
        states: prefix.states,
        ending,
    }
}

/// Checks the model from scratch, and of `properties` only one that every
/// behavior violates; [`finish`] checks the others. Returns the row, and a
/// counterexample candidate when there is one.
///
/// # Errors
///
/// As [`search::step`].
pub(crate) fn search(
    cx: &mut Cx<'_>,
    properties: &[Property],
) -> Result<(Row, Option<Trace>), Error> {
    if let Some((row, trace)) = at_start(cx, properties)? {
        return Ok((row, Some(trace)));
    }
    search::step(cx)
}

/// The shortest finite prefix that refutes `property`, if one does.
fn refuting(cx: &mut Cx<'_>, property: &Property, graph: &Graph) -> Result<Option<Prefix>, Error> {
    let points = match &property.refuted {
        // Decided before any other ([`step`]).
        Refuted::Never | Refuted::Always => return Ok(None),
        Refuted::At(nodes) => {
            let mut shortest: Option<Vec<Point>> = None;
            for (component, ends) in property.components.iter().zip(nodes) {
                if ends.is_empty() {
                    continue;
                }
                let found = completing(cx, graph, component, ends)?;
                if let Some(found) = found
                    && shortest.as_ref().is_none_or(|s| found.len() < s.len())
                {
                    shortest = Some(found);
                }
            }
            match shortest {
                Some(points) => points,
                None => return Ok(None),
            }
        }
    };
    let layers = cx
        .model
        .complete
        .as_ref()
        .map(|complete| complete.layers.clone())
        .ok_or_else(|| Error::Bug("a temporal search without its layers".to_owned()))?;
    let mut expanded = cx.manager.constant(false);
    let mut seen = cx.manager.constant(false);
    let mut depth = 0;
    for (index, layer) in layers.iter().take(points.len() + 1).enumerate() {
        let layer = cx.manager.and(layer, &graph.states)?;
        if !cx.manager.is_false(&layer) {
            depth = index + 1;
        }
        seen = cx.manager.or(&seen, &layer)?;
        if index < points.len() {
            expanded = cx.manager.or(&expanded, &layer)?;
        }
    }
    let states = points
        .iter()
        .map(|point| dialect::decode(cx, &point.bits))
        .collect::<Result<_, _>>()?;
    prefix_counts(cx, states, &expanded, &seen, depth).map(Some)
}

fn prefix_counts(
    cx: &mut Cx<'_>,
    states: Vec<StateValues>,
    expanded: &Bdd,
    seen: &Bdd,
    depth: usize,
) -> Result<Prefix, Error> {
    let symmetry = cx.model.symmetry;
    let initial = cx.model.initial_generated.clone();
    let generated = dialect::counts(cx, expanded, symmetry, &initial)?.generated;
    let distinct = dialect::counts(cx, seen, symmetry, &initial)?.distinct;
    Ok(Prefix {
        states,
        distinct,
        generated,
        depth,
    })
}

/// The shortest walk of the product from an initial state to a node of
/// `ends` whose literals hold there.
fn completing(
    cx: &mut Cx<'_>,
    graph: &Graph,
    component: &Component,
    ends: &[usize],
) -> Result<Option<Vec<Point>>, Error> {
    let product = graph.product(cx, component)?;
    let mut goal = product.empty(cx);
    for &node in ends {
        // The literals of such a node read the state alone, and stuttering is
        // possible everywhere.
        goal[node] = product.label[node][graph.edges.len() - 1].clone();
    }
    let mut layers = vec![graph.start(cx, &product, component)];
    let mut seen = layers[0].clone();
    loop {
        cx.limits.check()?;
        let layer = layers[layers.len() - 1].clone();
        let done = intersect(cx, &layer, &goal)?;
        if let Some(point) = pick(cx, &done)? {
            return walk_back(cx, &product, &layers, &product.label, vec![point]).map(Some);
        }
        let next = product.post(cx, &layer, &product.label)?;
        let next = minus(cx, &next, &seen)?;
        if Product::is_empty(cx, &next) {
            return Ok(None);
        }
        seen = union(cx, &seen, &next)?;
        layers.push(next);
    }
}

/// A set of sources per tableau node and edge.
type Labels = Vec<Vec<Bdd>>;

/// What the fixed point of one alternative leaves.
struct Fair {
    /// The states of a fair cycle and those that reach one.
    states: Set,
    /// The edge labels a fair cycle may take.
    edges: Vec<Vec<Bdd>>,
    /// The goals every fair cycle meets.
    recurring: Vec<Vec<Vec<Bdd>>>,
    /// Each strong fairness pair's persistent and recurring labels.
    pairs: Vec<(Labels, Labels)>,
}

/// The fair states of `alternative`, when there are any.
fn fair(
    cx: &mut Cx<'_>,
    pairs: &[(Cond, Cond)],
    product: &Product<'_>,
    component: &Component,
    alternative: &Alternative,
    atoms: &[Truth],
    all: &Set,
) -> Result<Option<Fair>, Error> {
    let nodes = product.nodes.len();
    let edges = product.edges.len();
    let each = |cx: &mut Cx<'_>, cond: &Cond| -> Result<Vec<Vec<Bdd>>, Error> {
        let per = (0..edges)
            .map(|e| condition(cx, cond, atoms, e))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(vec![per; nodes])
    };
    let mut t = product.label.clone();
    for cond in &alternative.always {
        let holds = each(cx, cond)?;
        for n in 0..nodes {
            for e in 0..edges {
                t[n][e] = cx.manager.and(&t[n][e], &holds[n][e])?;
            }
        }
    }
    let mut recurring = Vec::new();
    for cond in &alternative.recurring {
        recurring.push(each(cx, cond)?);
    }
    for promise in 0..component.promises {
        let goal = component
            .nodes
            .iter()
            .map(|node| vec![cx.manager.constant(node.fulfilled[promise]); edges])
            .collect();
        recurring.push(goal);
    }
    let mut streett = Vec::new();
    for (persistent, again) in pairs {
        streett.push((each(cx, persistent)?, each(cx, again)?));
    }
    let mut z = all.clone();
    loop {
        let mut changed = false;
        loop {
            cx.limits.check()?;
            let has = product.pre(cx, &z, &t)?;
            let next = intersect(cx, &z, &has)?;
            if next == z {
                break;
            }
            z = next;
            changed = true;
        }
        for goal in &recurring {
            let next = product.reaching(cx, &z, &t, goal)?;
            changed |= next != z;
            z = next;
        }
        for (persistent, again) in &streett {
            let can = product.reaching(cx, &z, &t, again)?;
            for n in 0..nodes {
                for e in 0..edges {
                    let keep = cx.manager.or(&can[n], &persistent[n][e])?;
                    let next = cx.manager.and(&t[n][e], &keep)?;
                    changed |= next != t[n][e];
                    t[n][e] = next;
                }
            }
        }
        if Product::is_empty(cx, &z) {
            return Ok(None);
        }
        if !changed {
            break;
        }
    }
    Ok(Some(Fair {
        states: z,
        edges: t,
        recurring,
        pairs: streett,
    }))
}

/// A walk from a state of `start` to `entry`, `entry` last. The prefix may
/// use any edge the tableau allows.
fn prefix(
    cx: &mut Cx<'_>,
    product: &Product<'_>,
    entry: &Point,
    start: &Set,
    all: &Set,
) -> Result<Vec<Point>, Error> {
    let nodes = product.nodes.len();
    let edges = product.edges.len();
    let here = single(cx, product, entry)?;
    Ok(
        if intersect(cx, start, &here)?
            .iter()
            .any(|f| !cx.manager.is_false(f))
        {
            vec![entry.clone()]
        } else {
            let into = {
                let set = single(cx, product, entry)?;
                (0..nodes)
                    .map(|n| {
                        (0..edges)
                            .map(|e| product.pre_edge(cx, &set, n, e, &product.label))
                            .collect()
                    })
                    .collect::<Result<Vec<Vec<Bdd>>, Error>>()?
            };
            let mut walk = path(cx, product, start, all, &product.label, &into)?;
            // The last step of the walk goes to the entry itself.
            let last = walk.len() - 1;
            walk[last] = entry.clone();
            walk
        },
    )
}

/// A lasso through a terminal strongly connected part of the fair states.
fn extract(
    cx: &mut Cx<'_>,
    name: &str,
    product: &Product<'_>,
    fair: Fair,
    start: &Set,
    all: &Set,
) -> Result<Lasso, Error> {
    let Fair {
        states: z,
        edges: t,
        recurring,
        pairs,
    } = fair;
    let nodes = product.nodes.len();
    let edges = product.edges.len();
    // A terminal strongly connected part of the fair set.
    let mut entry = pick(cx, &z)?.ok_or_else(|| Error::Bug("an empty fair set".to_owned()))?;
    let part = loop {
        let here = single(cx, product, &entry)?;
        let forward = closure(cx, product, &here, &z, &t, false)?;
        let backward = closure(cx, product, &here, &z, &t, true)?;
        let outside = minus(cx, &forward, &backward)?;
        match pick(cx, &outside)? {
            Some(point) => entry = point,
            None => break forward,
        }
    };
    let arrive = |cx: &mut Cx<'_>, point: &Point| -> Result<Vec<Vec<Bdd>>, Error> {
        let set = single(cx, product, point)?;
        (0..nodes)
            .map(|n| {
                (0..edges)
                    .map(|e| product.pre_edge(cx, &set, n, e, &t))
                    .collect()
            })
            .collect()
    };
    let mut prefix = prefix(cx, product, &entry, start, all)?;
    let mut cycle = vec![entry.clone()];
    let mut goals = recurring;
    for (_, again) in &pairs {
        let mut met = false;
        for n in 0..nodes {
            for e in 0..edges {
                let sources = product.pre_edge(cx, &part, n, e, &t)?;
                let sources = cx.manager.and(&sources, &again[n][e])?;
                let sources = cx.manager.and(&sources, &part[n])?;
                met |= !cx.manager.is_false(&sources);
            }
        }
        if met {
            goals.push(again.clone());
        }
    }
    for goal in &goals {
        let at = cycle[cycle.len() - 1].clone();
        let from = single(cx, product, &at)?;
        let walk = path(cx, product, &from, &part, &t, goal)?;
        cycle.extend(walk.into_iter().skip(1));
    }
    // Back to the entry, with at least one step.
    let at = cycle[cycle.len() - 1].clone();
    let returned = cycle.len() > 1 && at.node == entry.node && at.bits == entry.bits;
    if !returned {
        let from = single(cx, product, &at)?;
        let into = arrive(cx, &entry)?;
        let mut walk = path(cx, product, &from, &part, &t, &into)?;
        let last = walk.len() - 1;
        walk[last] = entry.clone();
        cycle.extend(walk.into_iter().skip(1));
    }
    cycle.pop();
    let stuttering = cycle.iter().all(|p| p.bits == entry.bits);
    if stuttering {
        cycle.truncate(1);
    }
    prefix.pop();
    let back_to = prefix.len();
    prefix.extend(cycle);
    let states = prefix
        .iter()
        .map(|p| dialect::decode(cx, &p.bits))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Lasso {
        property: name.to_owned(),
        states,
        back_to,
        stuttering,
    })
}

/// Whether every state predicate in the initial tableau nodes of `properties`
/// can be read, and has a value, on every initial state. TLC then meets no
/// error in one before it reports a violation.
fn initially_defined(cx: &mut Cx<'_>, properties: &[Property]) -> Result<bool, Error> {
    let initial = cx.manager.and(&cx.model.initial, &cx.model.constraint)?;
    for property in properties {
        let mut read = vec![false; property.atoms.len()];
        for component in &property.components {
            for node in component.roots.iter().map(|root| &component.nodes[*root]) {
                for &(index, _) in &node.literals {
                    let atom = &property.atoms[index];
                    if !atom.action
                        && !std::mem::replace(&mut read[index], true)
                        && !has_value(cx, atom, &initial)?
                    {
                        return Ok(false);
                    }
                }
            }
        }
    }
    Ok(true)
}

/// Whether the state atom `read` can be read, and has a value, on all of
/// `states`.
fn has_value(cx: &mut Cx<'_>, read: &Atom, states: &Bdd) -> Result<bool, Error> {
    match ops::narrowed(cx, states, |cx| atom(cx, read, states, &[])) {
        Ok(_) => Ok(true),
        Err(error) if error.is_unsupported() => Ok(false),
        Err(error) => Err(error),
    }
}

/// Finishes a search of `cx` that ended with `row` and `trace`: without a
/// violation it checks `properties`, and with one it says whether they are
/// known to have a value on the initial states ([`initially_defined`]).
///
/// The flag is for [`Finding::initial_temporal`](crate::session::Finding).
/// It needs the initial states of `cx` as a set. An engine without one sets
/// the field to `false` and does not call this.
///
/// # Errors
///
/// As [`check`].
pub(crate) fn finish(
    cx: &mut Cx<'_>,
    properties: &[Property],
    row: &mut Row,
    mut trace: Option<Trace>,
) -> Result<Option<(Trace, bool)>, Error> {
    if trace.is_none() && !properties.is_empty() {
        trace = step(cx, properties, row)?;
    }
    let Some(trace) = trace else {
        return Ok(None);
    };
    let deferring = cx.model.deferring.take();
    let defined = initially_defined(cx, properties);
    cx.model.deferring = deferring;
    Ok(Some((trace, defined?)))
}

/// Searches the closed search of `cx` for a behavior that violates one of
/// `properties`, in their order: `row` then reports it, and the trace is its
/// candidate. A row without one names the properties that hold.
///
/// # Errors
///
/// As [`check`].
fn step(cx: &mut Cx<'_>, properties: &[Property], row: &mut Row) -> Result<Option<Trace>, Error> {
    // Usually decided before the search ([`at_start`]). The path search has
    // no such pass.
    if let Some(property) = properties.iter().find(|p| p.refuted == Refuted::Always) {
        let initial = cx.manager.and(&cx.model.initial, &cx.model.constraint)?;
        let bits: Vec<Bit> = cx.model.variables().collect();
        if let Some(bits) = cx.manager.pick(&initial, &bits)? {
            let (prefix, _) = one_expanded(cx, &initial, &bits)?;
            return Ok(Some(report(cx, &property.name, prefix, row)));
        }
    }
    // A finite prefix ends TLC's search before a lasso does, whichever
    // property it refutes.
    let mut shortest: Option<(&str, Prefix)> = None;
    let mut graphs = Vec::with_capacity(properties.len());
    for property in properties {
        if !matches!(property.refuted, Refuted::At(_)) {
            graphs.push(None);
            continue;
        }
        let graph = match graph(cx, property) {
            Ok(graph) => graph,
            // Refused below, unless an earlier property has a lasso.
            Err(error) if error.is_unsupported() => {
                graphs.push(None);
                continue;
            }
            Err(error) => return Err(error),
        };
        if let Some(prefix) = refuting(cx, property, &graph)?
            && shortest
                .as_ref()
                .is_none_or(|(_, s)| prefix.states.len() < s.states.len())
        {
            shortest = Some((&property.name, prefix));
        }
        graphs.push(Some(graph));
    }
    if let Some((name, prefix)) = shortest {
        return Ok(Some(report(cx, name, prefix, row)));
    }
    for (property, graph) in properties.iter().zip(graphs) {
        let graph = match graph {
            Some(graph) => graph,
            None => self::graph(cx, property)?,
        };
        let Some(lasso) = fair_cycle(cx, property, &graph)? else {
            continue;
        };
        let ending = cycle_ending(&lasso);
        row.insert("verdict", ending.verdict())
            .insert("ending", ending.to_json());
        return Ok(Some(Trace {
            variables: cx.model.names.clone(),
            states: lasso.states,
            ending,
        }));
    }
    row.insert("temporal_properties", held(properties));
    Ok(None)
}

fn cycle_ending(lasso: &Lasso) -> Ending {
    let property = lasso.property.clone();
    if lasso.stuttering {
        Ending::Stuttering { property }
    } else {
        Ending::Lasso {
            back_to: lasso.back_to,
            property,
        }
    }
}

/// The names of `properties`, each once.
fn held(properties: &[Property]) -> Json {
    // One refinement property can have several temporal conjuncts.
    let mut listed = std::collections::BTreeSet::new();
    let names = properties
        .iter()
        .filter(|property| listed.insert(&property.name))
        .map(|property| Json::from(property.name.as_str()))
        .collect();
    Json::Array(names)
}
