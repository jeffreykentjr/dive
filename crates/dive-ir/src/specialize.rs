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
//! the lookup off there). An argument is read where the operator uses it, so
//! one that an `ENABLED` of the operator can read must keep the unknowns of
//! the instance apart ([`Unknowns`]). A definition is cloned only when it is a
//! non-recursive top-level one without `LET` or `LAMBDA` definitions. Anything
//! else is an [`Unspecialized`] reason, and at most
//! [`MAX_SPECIALIZED_DEFINITIONS`] definitions are cloned.
//!
//! A configured replacement can make a definition call itself without
//! `RECURSIVE`: `Op <- B`, where `B` calls `I!Get` and `Get` calls `Op`. Its
//! clone then calls the clone.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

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
    /// A definition to clone has `LET` or `LAMBDA` definitions, is one, or
    /// is one the configuration replaces by another definition.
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
                "definition {name} with LET or LAMBDA under an instance substitution"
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
/// or anything it uses names, and whether a substitution node is among them.
#[derive(Debug, Clone, Default)]
struct Reads {
    decls: BTreeSet<DeclId>,
    substitutes: bool,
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
                let before = (this.decls.len(), this.substitutes);
                this.decls.extend(other.decls);
                this.substitutes |= other.substitutes;
                changed |= before != (this.decls.len(), this.substitutes);
            }
        }
        if !changed {
            return out;
        }
    }
}

/// What reading some trees can meet, in them and in every definition they use.
#[derive(Debug, Default)]
struct Met {
    /// An `ENABLED`.
    enables: bool,
    /// A name of a frame read in the next state, as `p'`.
    primes_names: bool,
    /// An operator that is itself a parameter or is bound by an instance.
    unknown: bool,
    /// The declarations and the variables read in the next state.
    decls: BTreeSet<DeclId>,
    vars: BTreeSet<VarId>,
    /// The names read, except inside another top-level definition.
    names: HashSet<LocalRef>,
}

struct Specializer<'a> {
    original: &'a Ir,
    unknowns: Unknowns,
    /// Whether the specification has an `ENABLED` at all.
    asks: bool,
    /// The definitions whose bodies are being written out, the innermost
    /// last.
    within: Vec<DefId>,
    out: Ir,
    reads: Vec<Reads>,
    fixed: &'a BTreeSet<DefId>,
    defs: HashMap<DefKey, DefId>,
    /// The definitions being written out, each with its clone once a call
    /// inside its own body needs it.
    open: HashMap<DefKey, Option<DefId>>,
    /// Each tree already written out under an environment, so a tree
    /// reached twice under the same bindings is written out once.
    exprs: HashMap<(ExprId, Vec<(DeclId, Bound)>), ExprId>,
    /// Each bound value already written out. A recursion that passes through
    /// an instance binds it again, and is seen to repeat by its one target.
    values: HashMap<ValueKey, Target>,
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
        let id = ExprId::from_index(self.out.exprs.len());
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
        if d.scope != DefScope::TopLevel || self.original.bound_defs.contains_key(&def) {
            return Err(Unspecialized::Local(d.name.clone()));
        }
        if key.1.iter().any(|(_, b)| b.cut) {
            return Err(Unspecialized::Enabled);
        }
        if let Some(&clone) = self.open.get(&key) {
            // The bindings are the same, so the call is of the clone itself.
            let id = clone.unwrap_or_else(|| {
                let id = DefId::from_index(self.out.defs.len());
                self.out.defs.push(d.clone());
                id
            });
            self.open.insert(key, Some(id));
            return Ok(id);
        }
        if self.open.keys().filter(|(open, _)| *open == def).count() >= MAX_NESTED_BINDINGS {
            return Err(Unspecialized::Recursive(d.name.clone()));
        }
        let inner: Env = key.1.iter().copied().collect();
        self.open.insert(key.clone(), None);
        self.within.push(def);
        let body = self.expr(d.body, &inner);
        self.within.pop();
        let called = self.open.remove(&key).flatten();
        let body = body?;
        if body == d.body && called.is_none() {
            self.defs.insert(key, def);
            return Ok(def);
        }
        if self.local_definitions(body) {
            return Err(Unspecialized::Local(self.def_name(def)));
        }
        self.cloned += 1;
        if self.cloned > MAX_SPECIALIZED_DEFINITIONS {
            return Err(Unspecialized::TooMany);
        }
        let mut clone: Def = d.clone();
        clone.body = body;
        // The clone's body is plain: it is no longer an instantiated body.
        if matches!(self.original.exprs[d.body.index()].expr, Expr::Subst { .. }) {
            clone.source = None;
        }
        let id = if let Some(id) = called {
            self.out.defs[id.index()] = clone;
            id
        } else {
            self.out.defs.push(clone);
            DefId::from_index(self.out.defs.len() - 1)
        };
        self.defs.insert(key, id);
        Ok(id)
    }

    /// Whether the tree at `e` of the output has a `LET` or a reference to
    /// a definition that is not top level.
    fn local_definitions(&self, e: ExprId) -> bool {
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            let node = &self.out.exprs[e.index()].expr;
            let mut defs = Vec::new();
            referenced(node, &mut defs);
            if matches!(node, Expr::Let { .. })
                || defs
                    .iter()
                    .any(|d| self.out.defs[d.index()].scope != DefScope::TopLevel)
            {
                return true;
            }
            node.for_each_child(|child| stack.push(child));
        }
        false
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

    fn op(&mut self, op: &OpRef, env: &Env, argument: bool) -> Result<OpRef, Unspecialized> {
        Ok(match op {
            OpRef::Def(d) => {
                let new = self.def(*d, env)?;
                if argument && new != *d {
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
        let key = (e, env.iter().map(|(d, b)| (*d, *b)).collect::<Vec<_>>());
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
        let key = (instance, decl, expr, relevant);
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
            _ => {
                // Its binders use slots of the definition around the
                // instance; a parameter of that definition has no value here.
                let owner = self
                    .owners
                    .get(&instance)
                    .or_else(|| self.binders.get(&expr))
                    .and_then(|d| self.original.defs.get(d.index()))
                    .filter(|d| !self.reads_parameter(value, d))
                    .ok_or_else(|| Unspecialized::ExpressionBinding(self.decl_name(decl)))?;
                let mut named: Def = owner.clone();
                named.params.clear();
                named.body = value;
                named.source = None;
                let id = DefId::from_index(self.out.defs.len());
                self.out.defs.push(named);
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

    /// What evaluating `trees` can read, each in the next state when `primed`.
    fn met(&self, trees: &[ExprId], primed: bool) -> Met {
        let mut met = Met::default();
        let mut seen = BTreeSet::new();
        // The last field: whether the tree is in the frame of `trees`.
        let mut stack: Vec<(ExprId, bool, bool)> =
            trees.iter().map(|&e| (e, primed, true)).collect();
        while let Some((e, primed, here)) = stack.pop() {
            if !seen.insert((e, primed, here)) {
                continue;
            }
            let Some(node) = self.original.exprs.get(e.index()) else {
                continue;
            };
            let node = &node.expr;
            let mut names = Vec::new();
            match node {
                Expr::Var { var, primed: own } if *own || primed => {
                    met.vars.insert(*var);
                }
                Expr::SubstRef { decl, primed: own } if *own || primed => {
                    met.decls.insert(*decl);
                }
                Expr::Local(local) => names.push(*local),
                Expr::Enabled(_) => met.enables = true,
                _ => {}
            }
            for op in node.op_refs() {
                match op {
                    OpRef::Param(local) => {
                        met.unknown = true;
                        names.push(*local);
                    }
                    OpRef::Subst(_) => met.unknown = true,
                    _ => {}
                }
            }
            met.primes_names |= primed && !names.is_empty();
            if here {
                met.names.extend(names);
            }
            let mut used = Vec::new();
            referenced(node, &mut used);
            for def in used
                .iter()
                .filter_map(|d| self.original.defs.get(d.index()))
            {
                if def.std.is_none() {
                    // A `LET` definition or `LAMBDA` also reads the frame
                    // around it, with other numbers for the frames.
                    let local = def.scope != DefScope::TopLevel;
                    stack.push((def.body, primed, here && local));
                }
            }
            match node {
                Expr::Prime(a) | Expr::Unchanged(a) => stack.push((*a, true, here)),
                Expr::StepBox { action, sub }
                | Expr::StepAngle { action, sub }
                | Expr::Wf { action, sub }
                | Expr::Sf { action, sub } => {
                    stack.push((*action, primed, here));
                    stack.push((*sub, true, here));
                }
                Expr::Subst { bindings, body } => {
                    // The instance can prime what it binds.
                    for binding in bindings {
                        if let Arg::Expr { expr, .. } = &binding.value {
                            stack.push((*expr, true, here));
                        }
                    }
                    stack.push((*body, primed, here));
                }
                _ => node.for_each_child(|child| stack.push((child, primed, here))),
            }
        }
        met
    }

    /// Whether `local`, read in the definition being written out, is bound by
    /// a quantifier or another binder and so has a value. Any other name can
    /// stand for an action.
    fn holds_a_value(&self, local: LocalRef) -> bool {
        local.up == 0
            && self
                .within
                .last()
                .and_then(|def| {
                    self.original.defs[def.index()]
                        .frame
                        .get(local.slot.0 as usize)
                })
                .is_some_and(|slot| !matches!(slot.kind, SlotKind::Param | SlotKind::LetValue(_)))
    }

    /// Refuses `args`, about to be written out under `env` and passed to
    /// `callee`, when an `ENABLED` there would ask another question of them:
    /// two of the variables the instance binds, or one of them and a root
    /// variable, would be one unknown, or an unknown would be an expression.
    fn passed(&self, callee: &OpRef, args: &[ExprId], env: &Env) -> Result<(), Unspecialized> {
        if self.unknowns == Unknowns::Written || !self.asks || env.is_empty() || args.is_empty() {
            return Ok(());
        }
        let operator = match callee {
            OpRef::Std(_) | OpRef::Builtin(_) | OpRef::Const(_) => return Ok(()),
            OpRef::Def(d) => {
                let def = &self.original.defs[d.index()];
                if def.std.is_some() {
                    return Ok(());
                }
                self.met(&[def.body], false)
            }
            _ => Met {
                unknown: true,
                ..Met::default()
            },
        };
        if !operator.enables && !operator.unknown {
            return Ok(());
        }
        let given = self.met(args, operator.primes_names || operator.unknown);
        if !given.decls.iter().any(|d| env.contains_key(d)) {
            return Ok(());
        }
        let mut vars: BTreeSet<VarId> = given.vars.union(&operator.vars).copied().collect();
        let apart = !operator.unknown
            && !given.unknown
            && given.names.iter().all(|&name| self.holds_a_value(name))
            && given.decls.union(&operator.decls).all(|decl| {
                env.get(decl).is_none_or(|bound| match bound.target {
                    Target::Var(var) => vars.insert(var),
                    Target::Const(_) => !self
                        .original
                        .decls
                        .get(decl.index())
                        .is_none_or(|decl| decl.variable),
                    _ => false,
                })
            });
        if apart {
            Ok(())
        } else {
            Err(Unspecialized::Enabled)
        }
    }

    fn written(&mut self, e: ExprId, env: &Env) -> Result<ExprId, Unspecialized> {
        let node = self.original.exprs[e.index()].expr.clone();
        match node {
            Expr::SubstRef { decl, primed } => match env.get(&decl) {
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
            },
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
                let inner: Env = env
                    .iter()
                    .map(|(d, b)| (*d, Bound { cut: true, ..*b }))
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
                if let Expr::Apply { callee, args } = &mut other {
                    let given: Vec<ExprId> = args
                        .iter()
                        .filter_map(|a| match a {
                            Arg::Expr { expr, .. } => Some(*expr),
                            Arg::Op { .. } => None,
                        })
                        .collect();
                    self.passed(callee, &given, env)?;
                    let new = self.op(callee, env, false)?;
                    changed |= new != *callee;
                    *callee = new;
                    for a in &mut **args {
                        if let Arg::Op { op, .. } = a {
                            let new = self.op(op, env, true)?;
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
    /// substitution loses its instance marker ([`Def::source`]).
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
        let mut s = Specializer {
            original: self,
            unknowns,
            asks: self
                .exprs
                .iter()
                .any(|node| matches!(node.expr, Expr::Enabled(_))),
            within: Vec::new(),
            out: self.clone(),
            reads: reads(self),
            fixed,
            defs: HashMap::new(),
            open: HashMap::new(),
            exprs: HashMap::new(),
            values: HashMap::new(),
            owners: self
                .defs
                .iter()
                .enumerate()
                .map(|(i, d)| (d.body, DefId::from_index(i)))
                .collect(),
            binders: self.binders(),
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
        if out.exprs.len() != self.exprs.len() || out.defs.len() != self.defs.len() {
            crate::analysis::compute_effects(&mut out);
            crate::analysis::compute_hashes(&mut out);
        }
        Ok((out, roots))
    }
}
