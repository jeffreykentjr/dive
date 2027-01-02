//! Instance substitutions, specialized away.
//!
//! `InChan == INSTANCE Channel WITH chan <- in` and `OutChan == INSTANCE
//! Channel WITH chan <- out` bind one declaration to different variables, so
//! [`Ir::with_renamings_resolved`] cannot write `chan` as either. Evaluating
//! `InChan!Send(m)` reads `chan` through the dynamic substitution context:
//! in `Send`'s body and in every definition of `Channel` it calls.
//! [`Ir::with_instances_specialized`] writes each such evaluation out: the
//! substitution node becomes its body with `chan` written as `in`, and every
//! definition that body reaches and that reads `chan` is cloned with the
//! same rewrite.
//!
//! A declaration bound to an expression reads that expression, and its
//! primed reads prime it. A declaration bound to an operator applies that
//! operator.
//!
//! Only what is exact is done. A bound expression must read nothing of the
//! frame around the instance: an instance with parameters, such as
//! `I(p) == INSTANCE M WITH x <- p`, stays refused. The substituted
//! reads must not sit under an `ENABLED` the binding is outside of (TLC cuts
//! the lookup off there) unless they are of a constant with a constant value,
//! or the question reads only variables that the instance renames apart
//! ([`Ir::question`]).
//! A variable bound to a constant is refused: its prime is an unknown of the
//! `ENABLED`, not that constant. An action that an `ENABLED` reads by a name,
//! a `LET` value or an operator's argument, is written out where it is named,
//! so the variables read in it must stay unknowns apart ([`Unknowns`]). A
//! variable also counts where an operator primes the argument it is in. A
//! `RECURSIVE` definition is not cloned. A clone has its own copies of the
//! `LET` definitions and `LAMBDA`s written in it. Anything else is an
//! [`Unspecialized`] reason, and at most
//! [`MAX_SPECIALIZED_DEFINITIONS`] definitions are cloned.
//!
//! A configured replacement can make a definition call itself without
//! `RECURSIVE`: `Op <- B`, where `B` calls `I!Get` and `Get` calls `Op`. Its
//! clone then calls the clone.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::{
    Arg, BuiltinOp, ConstId, DeclId, Def, DefId, DefScope, Expr, ExprId, Ir, LocalRef, Node, OpRef,
    Origin, Slot, SlotKind, StdOp, VarId,
};

/// The most definitions [`Ir::with_instances_specialized`] clones before it
/// gives up.
pub const MAX_SPECIALIZED_DEFINITIONS: usize = 1024;

/// How deep a definition may be written out inside itself, each time under
/// other bindings, before the recursion is refused.
const MAX_NESTED_BINDINGS: usize = 32;

/// What the primed variables of an instance's action are to an `ENABLED` that
/// reads the action through an argument, as `En(Act)` with `En(A) == ENABLED A`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unknowns {
    /// Each is an unknown of its own, whatever the instance binds it to.
    /// This is what TLA+ says.
    Apart,
    /// Each is the expression it is bound to, written in the argument before
    /// the operator is applied, as TLC does.
    Written,
}

/// Why [`Ir::with_instances_specialized`] left a substitution in place.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unspecialized {
    /// A binding substitutes an operator of an enclosing frame, or a
    /// substituted definition is passed as an operator argument.
    OperatorBinding(String),
    /// A binding is an expression that reads the frame around the instance.
    ExpressionBinding(String),
    /// A substituted read sits under an `ENABLED` outside of which it is
    /// bound, or is passed to one.
    Enabled,
    /// A definition to clone is `RECURSIVE`, or calls itself under a new
    /// binding each time.
    Recursive(String),
    /// A definition to clone is one the configuration replaces by another
    /// definition, or a `LET` definition or `LAMBDA` read outside of the
    /// definition it is written in.
    Local(String),
    /// More than [`MAX_SPECIALIZED_DEFINITIONS`] definitions would be cloned.
    TooMany,
}

impl std::fmt::Display for Unspecialized {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::OperatorBinding(name) => write!(f, "operator instance binding of {name}"),
            Self::ExpressionBinding(name) => {
                write!(f, "instance binding of {name} to a local expression")
            }
            Self::Enabled => f.write_str("instance substitution under ENABLED"),
            Self::Recursive(name) => {
                write!(
                    f,
                    "recursive definition {name} under an instance substitution"
                )
            }
            Self::Local(name) => write!(
                f,
                "configured or nested definition {name} under an instance substitution"
            ),
            Self::TooMany => write!(
                f,
                "instance specialization past {MAX_SPECIALIZED_DEFINITIONS} definitions"
            ),
        }
    }
}

impl std::error::Error for Unspecialized {}

/// What a substituted declaration is written as.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Target {
    Var(VarId),
    Const(ConstId),
    /// Another expression, as written out in the output IR.
    Expr(ExprId),
    /// The operator a user definition is.
    Def(DefId),
    /// A standard operator.
    Std(StdOp),
    /// A built-in operator on values, such as `\cup`.
    Builtin(BuiltinOp),
}

/// Whether applying `op` is written as an [`Expr::Builtin`].
fn plain_builtin(op: BuiltinOp) -> bool {
    matches!(
        op,
        BuiltinOp::Eq
            | BuiltinOp::Neq
            | BuiltinOp::In
            | BuiltinOp::NotIn
            | BuiltinOp::Subseteq
            | BuiltinOp::Cup
            | BuiltinOp::Cap
            | BuiltinOp::SetMinus
            | BuiltinOp::PowerSet
            | BuiltinOp::BigUnion
            | BuiltinOp::Domain
    )
}

/// An application of a built-in operator as the expression the parser writes
/// for it.
fn builtin_form(expr: Expr) -> Expr {
    match &expr {
        Expr::Apply {
            callee: OpRef::Builtin(op),
            args,
        } if plain_builtin(*op) => Expr::Builtin {
            op: *op,
            args: args
                .iter()
                .filter_map(|a| match a {
                    Arg::Expr { expr, .. } => Some(*expr),
                    Arg::Op { .. } => None,
                })
                .collect(),
        },
        _ => expr,
    }
}

/// One binding in force: its target, and whether an `ENABLED` entered since
/// it was made cuts it off.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Bound {
    target: Target,
    cut: bool,
}

type Env = BTreeMap<DeclId, Bound>;

/// A definition and the bindings it is written out under.
type DefKey = (DefId, Vec<(DeclId, Bound)>);

/// An instance, what it binds a declaration to, and the bindings in force
/// around it that evaluating the value can read.
type ValueKey = (ExprId, DeclId, ExprId, Vec<(DeclId, Bound)>);

/// What evaluating a definition can read: the substituted declarations it
/// or anything it uses names, and whether a substitution node or an `ENABLED`
/// is among them.
#[derive(Debug, Clone, Default)]
struct Reads {
    decls: BTreeSet<DeclId>,
    substitutes: bool,
    enables: bool,
}

/// The definitions a node refers to: through `Def`, `LET` and operator
/// references.
fn referenced(expr: &Expr, out: &mut Vec<DefId>) {
    match expr {
        Expr::Def(d) => out.push(*d),
        Expr::Let { defs, .. } => out.extend(defs.iter().copied()),
        _ => {}
    }
    for r in expr.op_refs() {
        if let OpRef::Def(d) = r {
            out.push(*d);
        }
    }
}

/// The substituted declarations that evaluating the tree at `e` can read,
/// given those of each definition it uses.
fn tree_reads<'a>(
    ir: &Ir,
    e: ExprId,
    definition: impl Fn(DefId) -> Option<&'a BTreeSet<DeclId>>,
) -> BTreeSet<DeclId> {
    let mut out = BTreeSet::new();
    let mut used = Vec::new();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        let Some(node) = ir.exprs.get(e.index()) else {
            continue;
        };
        if let Expr::SubstRef { decl, .. } = &node.expr {
            out.insert(*decl);
        }
        for r in node.expr.op_refs() {
            if let OpRef::Subst(d) = r {
                out.insert(*d);
            }
        }
        referenced(&node.expr, &mut used);
        node.expr.for_each_child(|child| stack.push(child));
    }
    out.extend(used.into_iter().filter_map(definition).flatten());
    out
}

/// Every definition's [`Reads`], to a fixed point over the definitions it
/// uses.
fn reads(ir: &Ir) -> Vec<Reads> {
    let mut direct = vec![Reads::default(); ir.defs.len()];
    let mut uses: Vec<Vec<DefId>> = vec![Vec::new(); ir.defs.len()];
    for (i, def) in ir.defs.iter().enumerate() {
        if def.std.is_some() {
            continue;
        }
        let mut stack = vec![def.body];
        while let Some(e) = stack.pop() {
            let Some(node) = ir.exprs.get(e.index()) else {
                continue;
            };
            match &node.expr {
                Expr::SubstRef { decl, .. } => {
                    direct[i].decls.insert(*decl);
                }
                Expr::Subst { .. } => direct[i].substitutes = true,
                Expr::Enabled(_) => direct[i].enables = true,
                _ => {}
            }
            for r in node.expr.op_refs() {
                if let OpRef::Subst(d) = r {
                    direct[i].decls.insert(*d);
                }
            }
            referenced(&node.expr, &mut uses[i]);
            node.expr.for_each_child(|child| stack.push(child));
        }
    }
    let mut out = direct;
    loop {
        let mut changed = false;
        for (i, used) in uses.iter().enumerate() {
            for &d in used {
                let Some(other) = out.get(d.index()).cloned() else {
                    continue;
                };
                let this = &mut out[i];
                let before = (this.decls.len(), this.substitutes, this.enables);
                this.decls.extend(other.decls);
                this.substitutes |= other.substitutes;
                this.enables |= other.enables;
                changed |= before != (this.decls.len(), this.substitutes, this.enables);
            }
        }
        if !changed {
            return out;
        }
    }
}

/// What is made of a name whose meaning is not in the trees at hand.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Open {
    /// There is no such name.
    #[default]
    None,
    /// It is read.
    Read,
    /// It is an operator, applied or passed on.
    Applied,
}

/// What reading some trees can meet, in them, in the `LET` values they name and
/// in every definition they use.
#[derive(Debug, Default)]
struct Met {
    /// An `ENABLED` that is written. That of a `WF` or `SF` is asked by the
    /// temporal planner, which reads the formula in the source.
    enables: bool,
    /// A parameter read in the next state, as `p'`.
    primes_names: bool,
    /// The most made of a parameter of a definition around the trees, or of an
    /// operator bound by an instance.
    open: Open,
    /// The declarations and the variables read in the next state.
    decls: BTreeSet<DeclId>,
    vars: BTreeSet<VarId>,
    /// The declarations among them that no caller's argument alone reads.
    written: BTreeSet<DeclId>,
    /// The declarations among those that are read through a `LET` value.
    named: BTreeSet<DeclId>,
}

/// A tree still to be read by [`Specializer::met`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Visit {
    tree: ExprId,
    /// The definition whose names it reads.
    within: Option<DefId>,
    /// Whether it is read in the next state.
    primed: bool,
    /// Whether it is read through a `LET` value.
    named: bool,
    /// Who passes it, for what a parameter around the trees can hold.
    caller: Caller,
    /// Whether an `ENABLED` in it is left out: it has its own unknowns.
    closed: bool,
}

/// Where a tree of a [`Visit`] is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Caller {
    /// In the definition being written out, or one it uses.
    Here,
    /// In an argument that this definition passes, or a tree of none.
    Passed(Option<DefId>),
}

/// One application of a definition: what it passes, and the definition whose
/// names that reads.
type Call<'a> = (&'a [Arg], Option<DefId>);

/// One argument, and the definition whose names it reads.
type Held<'a> = (&'a Arg, Option<DefId>);

/// Every application of each definition. A definition that is also passed to
/// an operator or bound by an instance has `None`: what it is applied to there
/// is not followed. Nor is one that the configuration gives an operator
/// constant, so an application of such a constant makes them all unknown.
fn calls(ir: &Ir) -> HashMap<DefId, Option<Vec<Call<'_>>>> {
    let mut out: HashMap<DefId, Option<Vec<Call<'_>>>> = HashMap::new();
    let mut note = |e: ExprId, within: Option<DefId>| {
        let node = &ir.exprs[e.index()].expr;
        let applied = match node {
            Expr::Apply {
                callee: OpRef::Def(def),
                args,
            } => {
                if let Some(calls) = out.entry(*def).or_insert_with(|| Some(Vec::new())) {
                    calls.push((args, within));
                }
                1
            }
            _ => 0,
        };
        for op in node.op_refs().into_iter().skip(applied) {
            if let OpRef::Def(def) = op {
                out.insert(*def, None);
            }
        }
    };
    let mut owned = vec![false; ir.exprs.len()];
    for (i, def) in ir.defs.iter().enumerate() {
        let mut seen = BTreeSet::new();
        let mut stack = vec![def.body];
        while let Some(e) = stack.pop() {
            if seen.insert(e) {
                owned[e.index()] = true;
                note(e, Some(DefId::from_index(i)));
                ir.exprs[e.index()].expr.for_each_child(|c| stack.push(c));
            }
        }
    }
    for (i, _) in owned.iter().enumerate().filter(|(_, owned)| !**owned) {
        note(ExprId::from_index(i), None);
    }
    let constant = |op: &&OpRef| matches!(op, OpRef::Const(_));
    if ir
        .exprs
        .iter()
        .any(|node| node.expr.op_refs().iter().any(constant))
    {
        out.extend((0..ir.defs.len()).map(|i| (DefId::from_index(i), None)));
    }
    out
}

/// The trees [`Specializer::met`] reads again in the next state once it finds
/// that what they are given to reads them there, as `w` in `Set(w, 1)` with
/// `Set(q, k) == q' = k`.
#[derive(Debug, Default)]
struct Given {
    /// The parameters read in the next state, by the definition and the slot.
    primed: BTreeSet<(DefId, Slot)>,
    /// What each other parameter stands for.
    arguments: BTreeMap<(DefId, Slot), Vec<Visit>>,
    /// The arguments of an operator that is itself an argument, and those of a
    /// standard operator that applies one. Which operator that is has not been
    /// traced, so they count as primed when any parameter is.
    untraced: Vec<Visit>,
    /// An operator that is not in the trees is applied, and can read its
    /// argument in the next state.
    primes_unseen: bool,
    /// The functions that an `EXCEPT` updates.
    updated: Vec<Visit>,
    /// An `@` read in the next state.
    primes_at: bool,
}

impl Given {
    /// The trees to read again, each once.
    fn again(&mut self) -> Vec<Visit> {
        let mut out = Vec::new();
        for slot in &self.primed {
            out.extend(self.arguments.remove(slot).unwrap_or_default());
        }
        if self.primes_unseen || !self.primed.is_empty() {
            out.append(&mut self.untraced);
        }
        if self.primes_at {
            out.append(&mut self.updated);
        }
        for at in &mut out {
            at.primed = true;
        }
        out
    }
}

/// A tree under the bindings in force.
type Tree = (ExprId, Vec<(DeclId, Bound)>);

/// The clones of the definitions written inside one definition: its `LET`
/// definitions and `LAMBDA`s, each of which reads the frame of the clone.
#[derive(Debug, Default)]
struct Frame {
    /// The clone they are written in, or `None` outside of one.
    owner: Option<DefId>,
    defs: HashMap<DefKey, DefId>,
}

struct Specializer<'a> {
    original: &'a Ir,
    unknowns: Unknowns,
    /// Whether the specification has an `ENABLED` at all.
    asks: bool,
    /// What each definition is applied to.
    calls: HashMap<DefId, Option<Vec<Call<'a>>>>,
    /// The definitions whose bodies are being written out, the innermost
    /// last.
    within: Vec<DefId>,
    out: Ir,
    reads: Vec<Reads>,
    fixed: &'a BTreeSet<DefId>,
    defs: HashMap<DefKey, DefId>,
    /// The definitions being written out, each with its clone and whether a
    /// call inside its own body refers to that clone.
    open: HashMap<DefKey, (DefId, bool)>,
    /// The definition being cloned.
    frame: Frame,
    /// Each tree already written out under an environment and in a clone, so
    /// a tree reached twice under the same bindings is written out once.
    exprs: HashMap<(Option<DefId>, Tree), ExprId>,
    /// Each node written for a node of `original`. A tree written the same
    /// way twice is one tree: an engine finds the next-state relation in the
    /// `SPECIFICATION` by its expression.
    pushed: HashMap<(ExprId, Expr), ExprId>,
    /// Each bound value already written out in a clone. A recursion that
    /// passes through an instance binds it again, and is seen to repeat by
    /// its one target.
    values: HashMap<(Option<DefId>, ValueKey), Target>,
    /// The definition made for each written value that binds names.
    named: HashMap<ExprId, DefId>,
    /// The definition each body is the body of.
    owners: HashMap<ExprId, DefId>,
    /// The definition whose frame each value bound by an instance reads. A
    /// substitution written around a part of an instantiated formula
    /// ([`Ir::with_substitution`]) is no definition's body and has the
    /// values of the one it copies.
    binders: HashMap<ExprId, DefId>,
    /// The source of each primed variable's prime in `original`, the first
    /// recorded one where a node has several, so a copy keeps its origin
    /// without a scan per node.
    prime_origins: HashMap<ExprId, Origin>,
    cloned: usize,
}

impl Specializer<'_> {
    fn decl_name(&self, decl: DeclId) -> String {
        self.original
            .decls
            .get(decl.index())
            .map_or_else(|| "?".to_owned(), |d| d.name.clone())
    }

    fn def_name(&self, def: DefId) -> String {
        self.original
            .defs
            .get(def.index())
            .map_or_else(|| "?".to_owned(), |d| d.name.clone())
    }

    /// Appends a node like `like`'s with expression `expr`.
    fn push(&mut self, like: ExprId, expr: Expr) -> ExprId {
        let key = (like, expr);
        if let Some(&id) = self.pushed.get(&key) {
            return id;
        }
        let expr = key.1.clone();
        let id = ExprId::from_index(self.out.exprs.len());
        self.pushed.insert(key, id);
        let node = &self.original.exprs[like.index()];
        self.out.exprs.push(Node {
            expr,
            origin: node.origin,
            level: node.level,
            effects: node.effects,
        });
        if let Some(&sema) = self.original.sema_nodes.get(like.index()) {
            self.out.sema_nodes.push(sema);
        }
        if let Some(&origin) = self.prime_origins.get(&like) {
            self.out.prime_origins.push((id, origin));
        }
        if let Some(reference) = self.original.lexical_at(like) {
            self.out.lexical_at.insert(id, reference);
        }
        id
    }

    /// The bindings of `env` that evaluating `def` can read.
    fn relevant(&self, def: DefId, env: &Env) -> Vec<(DeclId, Bound)> {
        let Some(reads) = self.reads.get(def.index()) else {
            return Vec::new();
        };
        env.iter()
            .filter(|(d, _)| reads.decls.contains(d))
            .map(|(d, b)| (*d, *b))
            .collect()
    }

    /// `def` as evaluated under `env`: itself, or a clone that reads the
    /// bindings directly.
    fn def(&mut self, def: DefId, env: &Env) -> Result<DefId, Unspecialized> {
        // A Java override's body is never evaluated, nor is that of a
        // definition the consumer replaces by its value.
        let opaque = self
            .original
            .defs
            .get(def.index())
            .is_none_or(|d| d.std.is_some());
        if opaque || self.fixed.contains(&def) {
            return Ok(def);
        }
        let relevant = self.relevant(def, env);
        let substitutes = self.reads.get(def.index()).is_some_and(|r| r.substitutes);
        let nested = self.original.defs[def.index()].scope != DefScope::TopLevel;
        if nested && (self.frame.owner.is_some() || !relevant.is_empty() || substitutes) {
            return self.nested(def, relevant, env);
        }
        if relevant.is_empty() && !substitutes {
            return Ok(def);
        }
        let key = (def, relevant);
        if let Some(&done) = self.defs.get(&key) {
            return Ok(done);
        }
        let d = &self.original.defs[def.index()];
        if d.recursive {
            return Err(Unspecialized::Recursive(d.name.clone()));
        }
        if self.original.bound_defs.contains_key(&def) {
            return Err(Unspecialized::Local(d.name.clone()));
        }
        if key.1.iter().any(|(_, b)| b.cut) {
            return Err(Unspecialized::Enabled);
        }
        if let Some((id, called)) = self.open.get_mut(&key) {
            // The bindings are the same, so the call is of the clone itself.
            *called = true;
            return Ok(*id);
        }
        if self.open.keys().filter(|(open, _)| *open == def).count() >= MAX_NESTED_BINDINGS {
            return Err(Unspecialized::Recursive(d.name.clone()));
        }
        let inner: Env = key.1.iter().copied().collect();
        let id = self.reserve(d)?;
        self.open.insert(key.clone(), (id, false));
        let outer = std::mem::replace(
            &mut self.frame,
            Frame {
                owner: Some(id),
                defs: HashMap::from([((def, Vec::new()), id)]),
            },
        );
        self.within.push(def);
        let body = self.expr(d.body, &inner);
        self.within.pop();
        let frame = std::mem::replace(&mut self.frame, outer);
        let called = self.open.remove(&key).is_some_and(|(_, called)| called);
        let body = body?;
        if body == d.body && !called {
            // Nothing refers to the reserved clone.
            self.cloned -= 1;
            self.defs.insert(key, def);
            return Ok(def);
        }
        self.finish(id, d, body, &frame.defs);
        self.defs.insert(key, id);
        Ok(id)
    }

    /// Appends a copy of `d` whose body is still to be written.
    fn reserve(&mut self, d: &Def) -> Result<DefId, Unspecialized> {
        self.cloned += 1;
        if self.cloned > MAX_SPECIALIZED_DEFINITIONS {
            return Err(Unspecialized::TooMany);
        }
        let id = DefId::from_index(self.out.defs.len());
        self.out.defs.push(d.clone());
        Ok(id)
    }

    /// Gives the clone `id` of `d` its body, and its frame the clones of the
    /// `LET` values it holds.
    fn finish(&mut self, id: DefId, d: &Def, body: ExprId, nested: &HashMap<DefKey, DefId>) {
        let clone = &mut self.out.defs[id.index()];
        clone.body = body;
        for slot in &mut clone.frame {
            if let SlotKind::LetValue(value) = &mut slot.kind
                && let Some(&new) = nested.get(&(*value, Vec::new()))
            {
                *value = new;
            }
        }
        // The clone's body is plain: it is no longer an instantiated body.
        if matches!(self.original.exprs[d.body.index()].expr, Expr::Subst { .. }) {
            clone.source = None;
        }
    }

    /// `def`, a `LET` definition or a `LAMBDA`, in the definition being
    /// written out. In a clone each one is cloned, since it reads the frame
    /// of the clone. Everything in a clone is read under the bindings of the
    /// clone, so one copy serves each use.
    fn nested(
        &mut self,
        def: DefId,
        relevant: Vec<(DeclId, Bound)>,
        env: &Env,
    ) -> Result<DefId, Unspecialized> {
        if relevant.iter().any(|(_, b)| b.cut) {
            return Err(Unspecialized::Enabled);
        }
        let cloning = self.frame.owner.is_some();
        let (key, inner) = if cloning {
            ((def, Vec::new()), env.clone())
        } else {
            let inner = relevant.iter().copied().collect();
            ((def, relevant), inner)
        };
        if let Some(&done) = self.frame.defs.get(&key) {
            return Ok(done);
        }
        let d = &self.original.defs[def.index()];
        if d.recursive {
            return Err(Unspecialized::Recursive(d.name.clone()));
        }
        if self.original.bound_defs.contains_key(&def) {
            return Err(Unspecialized::Local(d.name.clone()));
        }
        let mut copy = d.clone();
        if let DefScope::Local { parent }
        | DefScope::Inline { parent }
        | DefScope::LetValue { parent, .. } = &mut copy.scope
            && cloning
        {
            // A name read outside the definition it is written in.
            *parent = *self
                .frame
                .defs
                .get(&(*parent, Vec::new()))
                .ok_or_else(|| Unspecialized::Local(d.name.clone()))?;
        }
        let id = self.reserve(&copy)?;
        self.frame.defs.insert(key, id);
        self.within.push(def);
        let body = self.expr(d.body, &inner);
        self.within.pop();
        let body = body?;
        let nested = std::mem::take(&mut self.frame.defs);
        self.finish(id, d, body, &nested);
        self.frame.defs = nested;
        Ok(id)
    }

    /// The definitions of a `LET` that are still written in it: all but the
    /// ones an `INSTANCE` in it brought and nothing in the `LET` reads. A
    /// module brings every definition it has, also those of the standard
    /// modules, and TLC evaluates none of them before it is read. A slot
    /// counts as read where any frame's slot of that number is.
    fn read_in_let(&self, defs: &[DefId], body: ExprId) -> Vec<DefId> {
        let brought = |d: DefId| {
            let body = self.original.defs[d.index()].body;
            matches!(self.original.exprs[body.index()].expr, Expr::Subst { .. })
        };
        let mut kept: BTreeSet<DefId> = defs.iter().copied().filter(|d| !brought(*d)).collect();
        if kept.len() == defs.len() {
            return defs.to_vec();
        }
        let mut stack = vec![body];
        stack.extend(kept.iter().map(|d| self.original.defs[d.index()].body));
        let mut seen = BTreeSet::new();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let node = &self.original.exprs[e.index()].expr;
            let mut used = Vec::new();
            referenced(node, &mut used);
            if let Expr::Local(local) = node {
                used.extend(defs.iter().copied().filter(|d| {
                    matches!(self.original.defs[d.index()].scope,
                        DefScope::LetValue { slot, .. } if slot == local.slot)
                }));
            }
            for d in used {
                let def = &self.original.defs[d.index()];
                if def.scope != DefScope::TopLevel {
                    kept.insert(d);
                    stack.push(def.body);
                }
            }
            node.for_each_child(|child| stack.push(child));
        }
        defs.iter().copied().filter(|d| kept.contains(d)).collect()
    }

    /// Writes out the definitions `defs` of a `LET` with `body`. Says whether
    /// that changed them.
    fn let_defs(
        &mut self,
        defs: &mut Box<[DefId]>,
        body: ExprId,
        env: &Env,
    ) -> Result<bool, Unspecialized> {
        let mut written = self.read_in_let(defs, body);
        for d in &mut written {
            *d = self.let_value(*d, env)?;
        }
        let changed = *written != **defs;
        *defs = written.into();
        Ok(changed)
    }

    /// [`Self::def`] for a definition written in a `LET`. TLC puts its own
    /// operators in place of the definitions in the modules, and not of the
    /// copies an instance brings into a `LET`. There a value such as `I!Nat`
    /// has the body that the standard module gives it, for Core too, unless
    /// [`Ir::with_let_number_sets`] gave it another.
    fn let_value(&mut self, def: DefId, env: &Env) -> Result<DefId, Unspecialized> {
        let d = &self.original.defs[def.index()];
        if d.std.is_some() && matches!(d.scope, DefScope::LetValue { .. }) {
            let relevant = self.relevant(def, env);
            return self.nested(def, relevant, env);
        }
        self.def(def, env)
    }

    /// The definition `decl` applies when it is bound to `def`. A `LAMBDA`
    /// that reads nothing of the frame it is written in is one with a frame
    /// of its own, as a top-level definition is.
    fn operator(&mut self, decl: DeclId, def: DefId) -> Result<DefId, Unspecialized> {
        let mut named = self.out.defs[def.index()].clone();
        if named.scope == DefScope::TopLevel {
            return Ok(def);
        }
        let captures = self.reads(named.body, named.depth, |out, _| out >= 1);
        if captures {
            return Err(Unspecialized::OperatorBinding(self.decl_name(decl)));
        }
        named.scope = DefScope::TopLevel;
        named.depth = 0;
        let id = DefId::from_index(self.out.defs.len());
        self.out.defs.push(named);
        Ok(id)
    }

    /// Whether `target` has one value in every state, so that `ENABLED` reads
    /// a constant bound to it as any other formula does. The tree decides: a
    /// recorded level can be lower than what the expression reads.
    fn rigid(&self, target: Target) -> bool {
        match target {
            Target::Var(_) => false,
            Target::Const(_) | Target::Std(_) | Target::Builtin(_) => true,
            Target::Expr(e) => self.stateless(e),
            Target::Def(d) => self.stateless(self.out.defs[d.index()].body),
        }
    }

    /// Whether the tree at `e` of the output, and each definition it uses,
    /// reads no variable, substituted declaration or operator parameter.
    fn stateless(&self, e: ExprId) -> bool {
        let mut seen = BTreeSet::new();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            let node = &self.out.exprs[e.index()].expr;
            if matches!(
                node,
                Expr::Var { .. } | Expr::SubstRef { .. } | Expr::Subst { .. } | Expr::Enabled(_)
            ) || node
                .op_refs()
                .iter()
                .any(|r| matches!(r, OpRef::Subst(_) | OpRef::Param(_)))
            {
                return false;
            }
            let mut used = Vec::new();
            referenced(node, &mut used);
            stack.extend(
                used.into_iter()
                    .filter(|d| seen.insert(*d))
                    .map(|d| self.out.defs[d.index()].body),
            );
            node.for_each_child(|child| stack.push(child));
        }
        true
    }

    /// Whether an operator passed to `callee` is applied under the bindings
    /// it is named under: `callee` adds none of its own and asks no
    /// `ENABLED`.
    fn transparent(&self, callee: &OpRef) -> bool {
        match callee {
            OpRef::Std(_) | OpRef::Builtin(_) => true,
            OpRef::Def(d) => self
                .reads
                .get(d.index())
                .is_some_and(|reads| !reads.substitutes && !reads.enables),
            _ => false,
        }
    }

    fn op(&mut self, op: &OpRef, env: &Env, argument: bool) -> Result<OpRef, Unspecialized> {
        Ok(match op {
            OpRef::Def(d) => {
                let new = self.def(*d, env)?;
                if argument
                    && new != *d
                    && (!self.relevant(*d, env).is_empty() || self.reads[d.index()].substitutes)
                {
                    // An operator argument is applied in another context.
                    return Err(Unspecialized::OperatorBinding(self.def_name(*d)));
                }
                OpRef::Def(new)
            }
            OpRef::Subst(decl) if env.contains_key(decl) => match env[decl] {
                Bound { cut: true, .. } => return Err(Unspecialized::Enabled),
                Bound {
                    target: Target::Def(d),
                    ..
                } => OpRef::Def(d),
                Bound {
                    target: Target::Std(op),
                    ..
                } => OpRef::Std(op),
                Bound {
                    target: Target::Builtin(op),
                    ..
                } => OpRef::Builtin(op),
                _ => return Err(Unspecialized::OperatorBinding(self.decl_name(*decl))),
            },
            other => other.clone(),
        })
    }

    /// The tree at `e` under `env`: itself when nothing in it changes.
    fn expr(&mut self, e: ExprId, env: &Env) -> Result<ExprId, Unspecialized> {
        let bindings = env.iter().map(|(d, b)| (*d, *b)).collect::<Vec<_>>();
        let key = (self.frame.owner, (e, bindings));
        if let Some(&done) = self.exprs.get(&key) {
            return Ok(done);
        }
        let done = self.written(e, env)?;
        self.exprs.insert(key, done);
        Ok(done)
    }

    /// The bindings of `env` that evaluating the original tree at `e` can
    /// read.
    fn relevant_to(&self, e: ExprId, env: &Env) -> Vec<(DeclId, Bound)> {
        let read = tree_reads(self.original, e, |def| {
            self.reads.get(def.index()).map(|reads| &reads.decls)
        });
        env.iter()
            .filter(|(d, _)| read.contains(d))
            .map(|(d, b)| (*d, *b))
            .collect()
    }

    /// [`Self::written_value`], once for each value and what it reads.
    fn value(
        &mut self,
        instance: ExprId,
        decl: DeclId,
        expr: ExprId,
        env: &Env,
    ) -> Result<Target, Unspecialized> {
        let relevant = self.relevant_to(expr, env);
        let inner: Env = relevant.iter().copied().collect();
        let key = (self.frame.owner, (instance, decl, expr, relevant));
        if let Some(&target) = self.values.get(&key) {
            return Ok(target);
        }
        let target = self.written_value(instance, decl, expr, &inner)?;
        self.values.insert(key, target);
        Ok(target)
    }

    /// What `decl` is written as when the instance at `instance` binds it
    /// to `expr`. A variable or a constant is written in place. Another
    /// expression is too, unless it binds names: those live in the frame of
    /// the definition around the instance, so it becomes a definition with
    /// that frame.
    fn written_value(
        &mut self,
        instance: ExprId,
        decl: DeclId,
        expr: ExprId,
        env: &Env,
    ) -> Result<Target, Unspecialized> {
        let value = self.expr(expr, env)?;
        Ok(match self.out.exprs[value.index()].expr {
            Expr::Var { var, primed: false } => Target::Var(var),
            Expr::Const(c) => Target::Const(c),
            _ if !self.reads_frame(value) => Target::Expr(value),
            _ if self.named.contains_key(&value) => {
                Target::Expr(self.push(expr, Expr::Def(self.named[&value])))
            }
            _ => {
                // Its binders use slots of the definition around the
                // instance; a parameter of that definition has no value here.
                let owner = self
                    .owners
                    .get(&instance)
                    .or_else(|| self.binders.get(&expr))
                    .and_then(|d| self.original.defs.get(d.index()))
                    .filter(|d| d.scope == DefScope::TopLevel && !self.reads_parameter(value, d))
                    .ok_or_else(|| Unspecialized::ExpressionBinding(self.decl_name(decl)))?;
                let mut named: Def = owner.clone();
                named.params.clear();
                named.body = value;
                named.source = None;
                let id = DefId::from_index(self.out.defs.len());
                self.out.defs.push(named);
                self.named.insert(value, id);
                Target::Expr(self.push(expr, Expr::Def(id)))
            }
        })
    }

    /// Whether the tree at `e` of the output reads a frame slot or an
    /// operator parameter, also through a definition written inside it.
    fn reads_frame(&self, e: ExprId) -> bool {
        self.reads(e, 0, |_, _| true)
    }

    /// Whether the tree at `e` of the output reads a parameter of `owner`.
    fn reads_parameter(&self, e: ExprId, owner: &Def) -> bool {
        self.reads(e, owner.depth, |out, slot| {
            out > 0
                || slot.is_none_or(|slot| {
                    owner
                        .frame
                        .get(slot.0 as usize)
                        .is_none_or(|slot| slot.kind == SlotKind::Param)
                })
        })
    }

    /// Whether the tree at `e`, evaluated in a frame at nesting `depth`, or
    /// a `LET` definition or `LAMBDA` in it, reads that frame or one around
    /// it as `found` says. `found` is given how many frames out of `e`'s the
    /// read goes, and the slot, or `None` for an operator parameter.
    fn reads(&self, e: ExprId, depth: u32, found: impl Fn(i64, Option<Slot>) -> bool) -> bool {
        let mut seen = BTreeSet::new();
        // Each expression with the nesting of its frame below `e`'s.
        let mut stack = vec![(e, 0_i64)];
        while let Some((e, level)) = stack.pop() {
            let node = &self.out.exprs[e.index()].expr;
            let outer = |local: &LocalRef| i64::from(local.up) - level;
            if let Expr::Local(local) = node
                && outer(local) >= 0
                && found(outer(local), Some(local.slot))
            {
                return true;
            }
            let mut defs = Vec::new();
            match node {
                Expr::Def(d) => defs.push(*d),
                Expr::Let { defs: written, .. } => defs.extend(written.iter().copied()),
                _ => {}
            }
            for reference in node.op_refs() {
                match reference {
                    OpRef::Param(local) if outer(local) >= 0 && found(outer(local), None) => {
                        return true;
                    }
                    OpRef::Def(d) => defs.push(*d),
                    _ => {}
                }
            }
            for d in defs {
                let def = &self.out.defs[d.index()];
                if def.scope != DefScope::TopLevel && seen.insert(d) {
                    stack.push((def.body, i64::from(def.depth) - i64::from(depth)));
                }
            }
            node.for_each_child(|child| stack.push((child, level)));
        }
        false
    }

    /// The frames around `def`, its own first.
    fn chain(&self, def: Option<DefId>) -> BTreeSet<DefId> {
        let first = def.map(|def| self.original.framed(def));
        std::iter::successors(first, |def| self.original.around(*def)).collect()
    }

    /// `tree`, read where the definition being written out is.
    fn visit(&self, tree: ExprId, primed: bool) -> Visit {
        Visit {
            tree,
            within: self.within.last().copied(),
            primed,
            named: false,
            caller: Caller::Here,
            closed: false,
        }
    }

    /// What a parameter of a definition around the trees can hold: what every
    /// application of that definition passes for it. `None` when that is not
    /// known, and nothing for a name with its meaning in the trees.
    fn held(&self, local: LocalRef, at: Visit) -> Option<Vec<Held<'_>>> {
        let (frame, kind) = self.original.slot(local, at.within)?;
        let home = match at.caller {
            Caller::Here => self.within.last().copied(),
            Caller::Passed(by) => by,
        };
        if !matches!(kind, SlotKind::Param) || !self.chain(home).contains(&frame) {
            return Some(Vec::new());
        }
        let Some(calls) = self.calls.get(&frame) else {
            return Some(Vec::new());
        };
        calls
            .as_ref()?
            .iter()
            .map(|(args, within)| Some((args.get(local.slot.index())?, *within)))
            .collect()
    }

    /// Reads on in what the name `local` stands for.
    fn follow(&self, local: LocalRef, at: Visit, met: &mut Met, stack: &mut Vec<Visit>) {
        match self.original.slot(local, at.within) {
            Some((_, SlotKind::LetValue(value))) => {
                stack.push(Visit {
                    tree: self.original.defs[value.index()].body,
                    within: Some(*value),
                    named: true,
                    ..at
                });
                return;
            }
            Some((_, SlotKind::Bound | SlotKind::FcnName)) => return,
            _ => met.primes_names |= at.primed,
        }
        let Some(held) = self.held(local, at) else {
            met.open = met.open.max(Open::Read);
            return;
        };
        for (arg, within) in held {
            match arg {
                Arg::Expr { expr, .. } => stack.push(Visit {
                    tree: *expr,
                    within,
                    caller: Caller::Passed(within),
                    named: false,
                    ..at
                }),
                Arg::Op { .. } => met.open = met.open.max(Open::Read),
            }
        }
    }

    /// Reads on in every operator the parameter `local` can be.
    fn follow_operator(
        &self,
        local: LocalRef,
        at: Visit,
        env: &Env,
        met: &mut Met,
        stack: &mut Vec<Visit>,
    ) {
        let mut names = vec![(local, at)];
        let mut seen = BTreeSet::new();
        while let Some((local, at)) = names.pop() {
            if !seen.insert((at.within, local.up, local.slot)) {
                continue;
            }
            let Some(held) = self.held(local, at) else {
                met.open = Open::Applied;
                return;
            };
            for (arg, within) in held {
                let at = Visit {
                    within,
                    caller: Caller::Passed(within),
                    ..at
                };
                match arg {
                    Arg::Op {
                        op: OpRef::Param(local),
                        ..
                    } => names.push((*local, at)),
                    Arg::Op {
                        op: OpRef::Def(def),
                        ..
                    } => {
                        let body = &self.original.defs[def.index()];
                        if body.std.is_none() {
                            stack.push(Visit {
                                tree: body.body,
                                within: Some(*def),
                                ..at
                            });
                        }
                    }
                    Arg::Op {
                        op: OpRef::Subst(decl),
                        ..
                    } if !self.quiet(*decl, env) => met.open = Open::Applied,
                    Arg::Op { .. } => {}
                    Arg::Expr { .. } => met.open = Open::Applied,
                }
            }
        }
    }

    /// Whether `def` reads its parameter at `slot` in an `ENABLED` only, so
    /// that the variables an argument primes are unknowns of that one.
    fn encloses(&self, def: DefId, slot: usize) -> bool {
        let mut asked = BTreeSet::new();
        let mut params = vec![(def, slot)];
        while let Some((def, slot)) = params.pop() {
            if !asked.insert((def, slot)) {
                continue;
            }
            if self.original.defs[def.index()].std.is_some() {
                return false;
            }
            let ours = |local: LocalRef, within| {
                self.original
                    .slot(local, Some(within))
                    .is_none_or(|(frame, _)| frame == def && local.slot.index() == slot)
            };
            let mut seen = BTreeSet::new();
            let mut stack = vec![(self.original.defs[def.index()].body, def)];
            while let Some((e, within)) = stack.pop() {
                if !seen.insert((e, within)) {
                    continue;
                }
                let node = &self.original.exprs[e.index()].expr;
                match node {
                    Expr::Enabled(_) => continue,
                    Expr::Local(local) if ours(*local, within) => return false,
                    _ => {}
                }
                if node
                    .op_refs()
                    .iter()
                    .any(|op| matches!(op, OpRef::Param(local) if ours(*local, within)))
                {
                    return false;
                }
                let mut used = Vec::new();
                referenced(node, &mut used);
                stack.extend(used.into_iter().filter_map(|used| {
                    let body = &self.original.defs[used.index()];
                    (body.std.is_none() && !matches!(body.scope, DefScope::TopLevel))
                        .then_some((body.body, used))
                }));
                if let Expr::Apply {
                    callee: OpRef::Def(callee),
                    args,
                } = node
                {
                    for (i, arg) in args.iter().enumerate() {
                        let Arg::Expr { expr, .. } = arg else {
                            continue;
                        };
                        match &self.original.exprs[expr.index()].expr {
                            Expr::Local(local) if ours(*local, within) => {
                                params.push((*callee, i));
                            }
                            _ => stack.push((*expr, within)),
                        }
                    }
                } else {
                    node.for_each_child(|child| stack.push((child, within)));
                }
            }
        }
        true
    }

    /// Whether `env` binds `decl` to an operator that reaches no `ENABLED`.
    fn quiet(&self, decl: DeclId, env: &Env) -> bool {
        let mut stack = match env.get(&decl).map(|bound| bound.target) {
            Some(Target::Std(_) | Target::Builtin(_)) => return true,
            Some(Target::Def(def)) => vec![self.out.defs[def.index()].body],
            _ => return false,
        };
        let mut seen = BTreeSet::new();
        while let Some(e) = stack.pop() {
            let node = &self.out.exprs[e.index()].expr;
            if matches!(node, Expr::Enabled(_))
                || node
                    .op_refs()
                    .iter()
                    .any(|op| matches!(op, OpRef::Subst(_)))
            {
                return false;
            }
            let mut used = Vec::new();
            referenced(node, &mut used);
            for def in used.into_iter().filter(|def| seen.insert(*def)) {
                stack.push(self.out.defs[def.index()].body);
            }
            node.for_each_child(|child| stack.push(child));
        }
        true
    }

    /// Whether the operator `env` binds `decl` to can read its argument in the
    /// next state.
    fn primes_arguments(&self, decl: DeclId, env: &Env) -> bool {
        let mut stack = match env.get(&decl).map(|bound| bound.target) {
            Some(Target::Std(_) | Target::Builtin(_)) => return false,
            Some(Target::Def(def)) => vec![self.out.defs[def.index()].body],
            _ => return true,
        };
        let mut seen = BTreeSet::new();
        while let Some(e) = stack.pop() {
            let node = &self.out.exprs[e.index()].expr;
            if matches!(
                node,
                Expr::Prime(_)
                    | Expr::Unchanged(_)
                    | Expr::StepBox { .. }
                    | Expr::StepAngle { .. }
                    | Expr::Wf { .. }
                    | Expr::Sf { .. }
                    | Expr::Subst { .. }
            ) || node
                .op_refs()
                .iter()
                .any(|op| matches!(op, OpRef::Subst(_)))
            {
                return true;
            }
            let mut used = Vec::new();
            referenced(node, &mut used);
            for def in used.into_iter().filter(|def| seen.insert(*def)) {
                stack.push(self.out.defs[def.index()].body);
            }
            node.for_each_child(|child| stack.push(child));
        }
        false
    }

    /// Notes what `args`, read at `at`, are given to. What is read in the next
    /// state already is not noted.
    fn given(&self, (callee, args): (&OpRef, &[Arg]), at: Visit, env: &Env, given: &mut Given) {
        if at.primed {
            return;
        }
        let values = args.iter().enumerate().filter_map(|(i, arg)| match arg {
            Arg::Expr { expr, .. } => Some((i, Visit { tree: *expr, ..at })),
            Arg::Op { .. } => None,
        });
        match callee {
            OpRef::Def(def) if self.original.defs[def.index()].std.is_none() => {
                let slots: Vec<_> = (self.original.defs[def.index()].frame.iter().enumerate())
                    .filter(|(_, slot)| slot.kind == SlotKind::Param)
                    .filter_map(|(i, _)| u32::try_from(i).ok().map(Slot))
                    .collect();
                for (i, value) in values {
                    match slots.get(i) {
                        Some(slot) => given
                            .arguments
                            .entry((*def, *slot))
                            .or_default()
                            .push(value),
                        None => given.untraced.push(value),
                    }
                }
            }
            // `applied` tells whether the operator is in the trees.
            OpRef::Param(_) => given.untraced.extend(values.map(|(_, value)| value)),
            OpRef::Subst(decl) if self.primes_arguments(*decl, env) => {
                // The operator is read in the output, and not here.
                given.untraced.extend(values.map(|(_, value)| value));
                given.primes_unseen = true;
            }
            _ if args.iter().any(|arg| matches!(arg, Arg::Op { .. })) => {
                given.untraced.extend(values.map(|(_, value)| value));
            }
            _ => {}
        }
    }

    /// Reads on in the operators that `node`, read at `at`, applies by a name.
    /// Notes in `met` one that is not known, and in `given` that it can read
    /// its arguments in the next state.
    fn applied(
        &self,
        node: &Expr,
        at: Visit,
        env: &Env,
        met: &mut Met,
        stack: &mut Vec<Visit>,
        given: &mut Given,
    ) {
        for op in node.op_refs() {
            match op {
                OpRef::Param(local) => {
                    let open = std::mem::take(&mut met.open);
                    self.follow_operator(*local, at, env, met, stack);
                    given.primes_unseen |= met.open == Open::Applied;
                    met.open = met.open.max(open);
                }
                OpRef::Subst(decl) if !self.quiet(*decl, env) => {
                    met.open = Open::Applied;
                }
                _ => {}
            }
        }
    }

    /// Reads on in the parts of `node`, read at `at`.
    fn parts(&self, node: &Expr, at: Visit, stack: &mut Vec<Visit>) {
        let mut read = |tree: ExprId, primed: bool| stack.push(Visit { tree, primed, ..at });
        match node {
            Expr::Prime(a) | Expr::Unchanged(a) => read(*a, true),
            Expr::StepBox { action, sub }
            | Expr::StepAngle { action, sub }
            | Expr::Wf { action, sub }
            | Expr::Sf { action, sub } => {
                read(*action, at.primed);
                read(*sub, true);
            }
            Expr::Subst { bindings, body } => {
                // The instance can prime what it binds.
                for binding in bindings {
                    if let Arg::Expr { expr, .. } = &binding.value {
                        read(*expr, true);
                    }
                }
                read(*body, at.primed);
            }
            Expr::Apply {
                callee: OpRef::Def(callee),
                args,
            } if at.closed && !at.primed => {
                for (i, arg) in args.iter().enumerate() {
                    if let Arg::Expr { expr, .. } = arg
                        && !self.encloses(*callee, i)
                    {
                        read(*expr, at.primed);
                    }
                }
            }
            _ => node.for_each_child(|child| read(child, at.primed)),
        }
    }

    /// What evaluating `trees`, under the bindings `env`, can read.
    fn met(&self, trees: Vec<Visit>, env: &Env) -> Met {
        let mut met = Met::default();
        let mut seen = BTreeSet::new();
        let mut stack = trees;
        let mut given = Given::default();
        loop {
            let Some(at) = stack.pop() else {
                stack = given.again();
                if stack.is_empty() {
                    break;
                }
                continue;
            };
            if !seen.insert(at) {
                continue;
            }
            let Some(node) = self.original.exprs.get(at.tree.index()) else {
                continue;
            };
            let node = &node.expr;
            match node {
                Expr::Local(local) => {
                    self.follow(*local, at, &mut met, &mut stack);
                    if at.primed
                        && let Some((frame, SlotKind::Param)) =
                            self.original.slot(*local, at.within)
                    {
                        given.primed.insert((frame, local.slot));
                    }
                }
                Expr::Apply { callee, args } => {
                    self.given((callee, args), at, env, &mut given);
                }
                Expr::Except { base, .. } => given.updated.push(Visit { tree: *base, ..at }),
                Expr::ExceptAt => given.primes_at |= at.primed,
                Expr::Var { var, primed } if *primed || at.primed => {
                    met.vars.insert(*var);
                }
                // An instance around an application binds its own names.
                Expr::Subst { .. } if at.caller != Caller::Here => met.open = Open::Applied,
                Expr::SubstRef { decl, primed } if *primed || at.primed => {
                    met.decls.insert(*decl);
                    if at.caller == Caller::Here {
                        met.written.insert(*decl);
                        if at.named {
                            met.named.insert(*decl);
                        }
                    } else if !env.contains_key(decl) {
                        met.open = Open::Applied;
                    }
                }
                Expr::Enabled(_) => {
                    met.enables = true;
                    if at.closed && !at.primed {
                        continue;
                    }
                }
                _ => {}
            }
            self.applied(node, at, env, &mut met, &mut stack, &mut given);
            let mut used = Vec::new();
            referenced(node, &mut used);
            for def in used {
                let body = &self.original.defs[def.index()];
                // A `LET` value is read where it is named.
                if body.std.is_none() && !matches!(body.scope, DefScope::LetValue { .. }) {
                    stack.push(Visit {
                        tree: body.body,
                        within: Some(def),
                        ..at
                    });
                }
            }
            self.parts(node, at, &mut stack);
        }
        met
    }

    /// Whether what `env` binds each of `decls` to is an unknown of its own
    /// beside `vars` once it is read in the next state.
    fn apart<'d>(
        &self,
        decls: impl IntoIterator<Item = &'d DeclId>,
        mut vars: BTreeSet<VarId>,
        env: &Env,
    ) -> bool {
        decls.into_iter().all(|decl| {
            let variable = self
                .original
                .decls
                .get(decl.index())
                .is_none_or(|decl| decl.variable);
            env.get(decl).is_none_or(|bound| match bound.target {
                Target::Var(var) => variable && vars.insert(var),
                target => !variable && self.rigid(target),
            })
        })
    }

    /// Whether the variables that `ENABLED action` binds are unknowns apart
    /// under `env`, each a variable of the root module, so that its action
    /// reads them as any other action does.
    fn decided(&self, action: ExprId, env: &Env) -> bool {
        self.unknowns == Unknowns::Apart
            && self
                .original
                .question(&[action], self.within.last().copied())
                .is_some_and(|question| {
                    question.parameters.is_empty()
                        && question.reads.iter().all(|decl| env.contains_key(decl))
                        && self.apart(&question.reads, question.vars, env)
                })
    }

    /// Refuses `ENABLED action` when it reads the instance's variables through
    /// a `LET` value, already written out, and they are not unknowns apart
    /// there. One it reads itself is cut. TLC can find such an action enabled
    /// in `Next` where it is not, so nothing is read that way for it.
    fn asked(&self, action: ExprId, env: &Env) -> Result<(), Unspecialized> {
        if env.is_empty() {
            return Ok(());
        }
        let met = self.met(vec![self.visit(action, false)], env);
        if !met.named.iter().any(|decl| env.contains_key(decl))
            || (self.unknowns == Unknowns::Apart
                && met.open == Open::None
                && self.apart(&met.decls, met.vars, env))
        {
            Ok(())
        } else {
            Err(Unspecialized::Enabled)
        }
    }

    /// Refuses `args`, about to be written out under `env` and passed to
    /// `callee`, when an `ENABLED` there would ask another question of them:
    /// two of the variables the instance binds, or one of them and a root
    /// variable, would be one unknown, or an unknown would be an expression.
    fn passed(&self, callee: &OpRef, args: &[Arg], env: &Env) -> Result<(), Unspecialized> {
        if !self.asks || env.is_empty() || args.is_empty() {
            return Ok(());
        }
        let mut applied = Vec::new();
        let mut open = Open::None;
        for op in std::iter::once(callee).chain(args.iter().filter_map(|arg| match arg {
            Arg::Op { op, .. } => Some(op),
            Arg::Expr { .. } => None,
        })) {
            match op {
                OpRef::Def(def) => {
                    let body = &self.original.defs[def.index()];
                    if body.std.is_none() {
                        applied.push(Visit {
                            tree: body.body,
                            within: Some(*def),
                            primed: false,
                            named: false,
                            caller: Caller::Here,
                            closed: false,
                        });
                    }
                }
                OpRef::Subst(decl) if self.quiet(*decl, env) => {}
                OpRef::Param(local) => {
                    let mut found = Met::default();
                    let at = self.visit(ExprId::from_index(0), false);
                    self.follow_operator(*local, at, env, &mut found, &mut applied);
                    open = open.max(found.open);
                }
                OpRef::Subst(_) => open = Open::Applied,
                _ => {}
            }
        }
        let inside = self.met(applied.clone(), env);
        open = open.max(inside.open);
        if !inside.enables && open != Open::Applied {
            return Ok(());
        }
        let primed = inside.primes_names || open == Open::Applied;
        let mut given: Vec<Visit> = args
            .iter()
            .filter_map(|arg| match arg {
                Arg::Expr { expr, .. } => Some(Visit {
                    closed: self.unknowns == Unknowns::Apart,
                    ..self.visit(*expr, primed)
                }),
                Arg::Op { .. } => None,
            })
            .collect();
        let own = matches!(callee, OpRef::Def(d) if self.original.defs[d.index()].std.is_none());
        given.extend(applied.into_iter().skip(usize::from(own)));
        let given = self.met(given, env);
        // TLC writes an argument out itself, but not a `LET` value in it.
        let read = match self.unknowns {
            Unknowns::Apart => &given.written,
            Unknowns::Written => &given.named,
        };
        if !read.iter().any(|decl| env.contains_key(decl)) {
            return Ok(());
        }
        let vars = given.vars.union(&inside.vars).copied().collect();
        if open.max(given.open) == Open::None
            && self.apart(given.decls.union(&inside.decls), vars, env)
        {
            Ok(())
        } else {
            Err(Unspecialized::Enabled)
        }
    }

    /// The reference `e` to `decl`, as what `env` binds it to.
    fn reference(
        &mut self,
        e: ExprId,
        decl: DeclId,
        primed: bool,
        env: &Env,
    ) -> Result<ExprId, Unspecialized> {
        match env.get(&decl) {
            None => Ok(e),
            Some(bound) if bound.cut => Err(Unspecialized::Enabled),
            Some(bound) => match bound.target {
                Target::Var(var) => Ok(self.push(e, Expr::Var { var, primed })),
                // A constant is the same in either state.
                Target::Const(c) => Ok(self.push(e, Expr::Const(c))),
                Target::Expr(value) if primed => Ok(self.push(e, Expr::Prime(value))),
                Target::Expr(value) => Ok(value),
                Target::Def(_) | Target::Std(_) | Target::Builtin(_) => {
                    Err(Unspecialized::OperatorBinding(self.decl_name(decl)))
                }
            },
        }
    }

    fn written(&mut self, e: ExprId, env: &Env) -> Result<ExprId, Unspecialized> {
        let node = self.original.exprs[e.index()].expr.clone();
        match node {
            Expr::SubstRef { decl, primed } => self.reference(e, decl, primed, env),
            Expr::Subst { bindings, body } => {
                let mut inner = env.clone();
                for b in &bindings {
                    // The value is evaluated outside the substitution.
                    let target = match &b.value {
                        Arg::Expr { expr, .. } => self.value(e, b.decl, *expr, env)?,
                        Arg::Op { op, .. } => match self.op(op, env, false)? {
                            OpRef::Def(d) => Target::Def(self.operator(b.decl, d)?),
                            OpRef::Std(op) => Target::Std(op),
                            OpRef::Builtin(op) if plain_builtin(op) => Target::Builtin(op),
                            _ => {
                                return Err(Unspecialized::OperatorBinding(self.decl_name(b.decl)));
                            }
                        },
                    };
                    inner.insert(b.decl, Bound { target, cut: false });
                }
                self.expr(body, &inner)
            }
            Expr::Enabled(a) => {
                let decided = self.decided(a, env);
                if !decided {
                    self.asked(a, env)?;
                }
                let inner: Env = env
                    .iter()
                    .map(|(d, b)| {
                        let variable = self
                            .original
                            .decls
                            .get(d.index())
                            .is_none_or(|decl| decl.variable);
                        let cut = b.cut || !decided && (variable || !self.rigid(b.target));
                        (*d, Bound { cut, ..*b })
                    })
                    .collect();
                let new = self.expr(a, &inner)?;
                Ok(if new == a {
                    e
                } else {
                    self.push(e, Expr::Enabled(new))
                })
            }
            Expr::Def(d) => {
                let new = self.def(d, env)?;
                Ok(if new == d {
                    e
                } else {
                    self.push(e, Expr::Def(new))
                })
            }
            mut other => {
                let mut changed = false;
                if let Expr::Let { defs, body } = &mut other {
                    changed |= self.let_defs(defs, *body, env)?;
                }
                if let Expr::Apply { callee, args } = &mut other {
                    self.passed(callee, args, env)?;
                    let elsewhere = !self.transparent(callee);
                    let new = self.op(callee, env, false)?;
                    changed |= new != *callee;
                    *callee = new;
                    for a in &mut **args {
                        if let Arg::Op { op, .. } = a {
                            let new = self.op(op, env, elsewhere)?;
                            changed |= new != *op;
                            *op = new;
                        }
                    }
                }
                let mut failure = None;
                children_mut(&mut other, &mut |child| {
                    if failure.is_some() {
                        return;
                    }
                    match self.expr(*child, env) {
                        Ok(new) => {
                            changed |= new != *child;
                            *child = new;
                        }
                        Err(why) => failure = Some(why),
                    }
                });
                if let Some(why) = failure {
                    return Err(why);
                }
                Ok(if changed {
                    self.push(e, builtin_form(other))
                } else {
                    e
                })
            }
        }
    }
}

/// Visits the direct expression children of `expr` mutably, in the order of
/// [`Expr::try_for_each_child`].
#[allow(
    clippy::too_many_lines,
    reason = "one ordered arm per expression variant"
)]
fn children_mut(expr: &mut Expr, visit: &mut dyn FnMut(&mut ExprId)) {
    match expr {
        Expr::Bool(_)
        | Expr::Num(_)
        | Expr::Decimal { .. }
        | Expr::Str(_)
        | Expr::Var { .. }
        | Expr::Const(_)
        | Expr::Local(_)
        | Expr::SubstRef { .. }
        | Expr::Def(_)
        | Expr::ExceptAt
        | Expr::Unbound(_)
        | Expr::Unevaluable(_) => {}
        Expr::Apply { args, .. } => {
            for a in &mut **args {
                if let Arg::Expr { expr, .. } = a {
                    visit(expr);
                }
            }
        }
        Expr::Builtin { args: items, .. }
        | Expr::Junction { items, .. }
        | Expr::SetEnum(items)
        | Expr::Tuple(items)
        | Expr::Cartesian(items) => {
            for item in &mut **items {
                visit(item);
            }
        }
        Expr::Not(a)
        | Expr::Selected(a)
        | Expr::Prime(a)
        | Expr::Unchanged(a)
        | Expr::Enabled(a)
        | Expr::Always(a)
        | Expr::Eventually(a) => visit(a),
        Expr::Implies(a, b)
        | Expr::Equiv(a, b)
        | Expr::Cdot(a, b)
        | Expr::LeadsTo(a, b)
        | Expr::WhilePlus(a, b) => {
            visit(a);
            visit(b);
        }
        Expr::If { cond, then, other } => {
            visit(cond);
            visit(then);
            visit(other);
        }
        Expr::Case { arms, other } => {
            for a in &mut **arms {
                visit(&mut a.guard);
                visit(&mut a.value);
            }
            if let Some(other) = other {
                visit(other);
            }
        }
        Expr::Quant { bounds, body, .. }
        | Expr::FcnCons { bounds, body }
        | Expr::RecFcn { bounds, body, .. } => {
            for b in &mut **bounds {
                if let Some(domain) = &mut b.domain {
                    visit(domain);
                }
            }
            visit(body);
        }
        Expr::SetFilter { bound, pred } => {
            if let Some(domain) = &mut bound.domain {
                visit(domain);
            }
            visit(pred);
        }
        Expr::SetMap { expr, bounds } => {
            for b in &mut **bounds {
                if let Some(domain) = &mut b.domain {
                    visit(domain);
                }
            }
            visit(expr);
        }
        Expr::Record(fields) | Expr::RecordSet(fields) => {
            for f in &mut **fields {
                visit(&mut f.value);
            }
        }
        Expr::FcnSet { domain, range } => {
            visit(domain);
            visit(range);
        }
        Expr::FcnApply { fcn, arg } => {
            visit(fcn);
            visit(arg);
        }
        Expr::RecordSelect { record, .. } => visit(record),
        Expr::Except { base, updates } => {
            visit(base);
            for u in &mut **updates {
                for step in &mut *u.path {
                    visit(step);
                }
                visit(&mut u.value);
            }
        }
        Expr::Let { body, .. } | Expr::Label { body, .. } | Expr::TemporalQuant { body, .. } => {
            visit(body);
        }
        Expr::Subst { bindings, body } => {
            for b in &mut **bindings {
                if let Arg::Expr { expr, .. } = &mut b.value {
                    visit(expr);
                }
            }
            visit(body);
        }
        Expr::StepBox { action, sub } | Expr::StepAngle { action, sub } => {
            visit(action);
            visit(sub);
        }
        Expr::Wf { sub, action } | Expr::Sf { sub, action } => {
            visit(sub);
            visit(action);
        }
    }
}

impl Ir {
    /// The definition around the instance that binds each value.
    fn binders(&self) -> HashMap<ExprId, DefId> {
        let mut out = HashMap::new();
        for (i, def) in self.defs.iter().enumerate() {
            let Some(Expr::Subst { bindings, .. }) =
                self.exprs.get(def.body.index()).map(|node| &node.expr)
            else {
                continue;
            };
            for binding in bindings {
                if let Arg::Expr { expr, .. } = &binding.value {
                    out.entry(*expr).or_insert(DefId::from_index(i));
                }
            }
        }
        out
    }

    /// Writes what evaluating `pending` reads of the root module's own
    /// declarations as the variable or constant each one is, if it enters no
    /// instance. A module can be extended by the root and also instantiated,
    /// so that its declarations are read both ways. The definitions in `fixed`
    /// are not read. Says whether it wrote any.
    fn name_the_root(&mut self, mut pending: Vec<ExprId>, fixed: &BTreeSet<DefId>) -> bool {
        let mut seen = BTreeSet::new();
        let mut entered = BTreeSet::new();
        let mut found = Vec::new();
        while let Some(e) = pending.pop() {
            if !seen.insert(e) {
                continue;
            }
            let node = &self.exprs[e.index()].expr;
            if let Expr::SubstRef { decl, primed } = *node {
                let decl = &self.decls[decl.index()];
                let own = match (decl.var, decl.constant) {
                    (Some(var), _) => Some(Expr::Var { var, primed }),
                    // A constant is the same in either state.
                    (None, Some(constant)) if decl.arity == 0 => Some(Expr::Const(constant)),
                    _ => None,
                };
                found.extend(own.map(|own| (e, own)));
            }
            if matches!(node, Expr::Subst { .. }) {
                return false;
            }
            let mut used = Vec::new();
            referenced(node, &mut used);
            node.for_each_child(|child| pending.push(child));
            for def in used {
                let used = &self.defs[def.index()];
                if used.std.is_none() && !fixed.contains(&def) && entered.insert(def) {
                    pending.push(used.body);
                }
            }
        }
        let wrote = !found.is_empty();
        for (e, own) in found {
            self.exprs[e.index()].expr = own;
        }
        wrote
    }

    /// A copy in which evaluating each of `roots` from the root module's
    /// context reads no instance substitution of a plain variable or
    /// constant, with the root each one now is, in order. Existing nodes and
    /// definitions keep their ids and meaning; the specialized ones are
    /// appended (see [`crate::specialize`]). The definitions in `bodies`
    /// are the exception: each one's body is written out in place, so that
    /// a consumer reading it, such as the `SPECIFICATION` that names the
    /// next-state relation, finds the same written-out roots. The definitions in `fixed`,
    /// which the consumer replaces by their values, are read as they are.
    /// So is a Java override. A copy that cannot read any
    /// substitution loses its instance marker ([`Def::source`]). Once no
    /// substitution is left, a reference to a variable or constant of the root
    /// module that some instance also binds names the root's own, in place.
    ///
    /// `unknowns` says what an `ENABLED` asks of an action passed to it.
    ///
    /// Meant, like [`Ir::with_renamings_resolved`] and after it, for
    /// consumers that do not model dynamic substitution.
    ///
    /// # Errors
    /// [`Unspecialized`] names the first substitution reached from a root
    /// that cannot be written out exactly.
    ///
    /// ```
    /// use dive_ir::{Expr, Unknowns, lower};
    /// use dive_sema::Options;
    ///
    /// let inner = "---- MODULE Cell ----\nEXTENDS Naturals\nVARIABLE c\nInc == c' = c + 1\n====\n";
    /// let outer = "---- MODULE Two ----\nEXTENDS Naturals\nVARIABLES a, b\n\
    ///              A == INSTANCE Cell WITH c <- a\nB == INSTANCE Cell WITH c <- b\n\
    ///              Next == A!Inc /\\ B!Inc\n====\n";
    /// let dir = std::env::temp_dir().join(format!("dive-ir-specialize-{}", std::process::id()));
    /// std::fs::create_dir_all(&dir)?;
    /// std::fs::write(dir.join("Cell.tla"), inner)?;
    /// std::fs::write(dir.join("Two.tla"), outer)?;
    /// let analysis = dive_sema::analyze_file(&dir.join("Two.tla"), &Options::default())?;
    /// let ir = lower(&analysis).map_err(|e| format!("{e:?}"))?.with_renamings_resolved();
    /// let next = ir.def(ir.root_def("Next").ok_or("Next")?).body;
    /// let (specialized, roots) = ir.with_instances_specialized(&[next], &[], &Default::default(), Unknowns::Apart)?;
    /// let mut stack = vec![roots[0]];
    /// while let Some(e) = stack.pop() {
    ///     let node = specialized.expr(e);
    ///     assert!(!matches!(node, Expr::Subst { .. } | Expr::SubstRef { .. }));
    ///     if let Expr::Def(d) = node {
    ///         stack.push(specialized.def(*d).body);
    ///     }
    ///     stack.extend(node.children());
    /// }
    /// # std::fs::remove_dir_all(&dir)?;
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn with_instances_specialized(
        &self,
        roots: &[ExprId],
        bodies: &[DefId],
        fixed: &BTreeSet<DefId>,
        unknowns: Unknowns,
    ) -> Result<(Ir, Vec<ExprId>), Unspecialized> {
        let asks = self
            .exprs
            .iter()
            .any(|node| matches!(node.expr, Expr::Enabled(_)));
        let mut s = Specializer {
            original: self,
            unknowns,
            asks,
            calls: if asks { calls(self) } else { HashMap::new() },
            within: Vec::new(),
            out: self.clone(),
            reads: reads(self),
            fixed,
            defs: HashMap::new(),
            open: HashMap::new(),
            exprs: HashMap::new(),
            pushed: HashMap::new(),
            named: HashMap::new(),
            values: HashMap::new(),
            owners: self
                .defs
                .iter()
                .enumerate()
                .map(|(i, d)| (d.body, DefId::from_index(i)))
                .collect(),
            binders: self.binders(),
            frame: Frame::default(),
            prime_origins: HashMap::new(),
            cloned: 0,
        };
        for &(expr, origin) in &self.prime_origins {
            s.prime_origins.entry(expr).or_insert(origin);
        }
        let env = Env::new();
        let roots = roots
            .iter()
            .map(|&root| s.expr(root, &env))
            .collect::<Result<Vec<_>, _>>()?;
        for &def in bodies {
            let Some(old) = self.defs.get(def.index()).map(|d| d.body) else {
                continue;
            };
            let new = s.expr(old, &env)?;
            if new != old {
                let d = &mut s.out.defs[def.index()];
                d.body = new;
                if matches!(self.exprs[old.index()].expr, Expr::Subst { .. }) {
                    d.source = None;
                }
            }
        }
        // A root is written out without a copy of the definition it is the
        // body of, so a slot of that definition's frame names the written-out
        // `LET` value. It has the value it had.
        for ((old, bindings), new) in &s.frame.defs {
            if let DefScope::LetValue { parent, slot, .. } = self.defs[old.index()].scope
                && bindings.is_empty()
                && let Some(info) = s.out.defs[parent.index()].frame.get_mut(slot.index())
            {
                info.kind = SlotKind::LetValue(*new);
            }
        }
        // A named copy can have a source even when its module has
        // nothing to substitute. Keep each copy's distinct id and calls.
        // Include indirect callees: a plain caller needs no rewriting
        // and so the specializer need never have visited its body.
        for (i, reads) in s.reads.iter().enumerate() {
            let d = &mut s.out.defs[i];
            if d.source.is_some()
                && d.std.is_none()
                && !fixed.contains(&DefId::from_index(i))
                && !reads.substitutes
                && reads.decls.is_empty()
            {
                d.source = None;
            }
        }
        let mut out = s.out;
        let written = bodies
            .iter()
            .filter_map(|def| out.defs.get(def.index()).map(|d| d.body));
        let read = roots.iter().copied().chain(written).collect();
        let named = out.name_the_root(read, fixed);
        if named || out.exprs.len() != self.exprs.len() || out.defs.len() != self.defs.len() {
            crate::analysis::compute_effects(&mut out);
            crate::analysis::compute_hashes(&mut out);
        }
        Ok((out, roots))
    }
}
