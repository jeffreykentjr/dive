//! `dive-ir`: the resolved core IR shared by every backend.
//!
//! [`lower`] turns an accepted [`dive_sema::Analysis`] into an [`Ir`]: one
//! immutable arena per specification holding every module's definitions,
//! declarations and expressions. Names are resolved to ids and frame slots,
//! SANY's `$`-named built-ins become explicit [`Expr`] variants, and the IR
//! records what TLC's evaluation depends on:
//!
//! - **laziness points** ([`Pass`]): operator arguments, zero-arity `LET`
//!   definitions and instance substitutions, exactly where TLC creates
//!   `LazyValue`s;
//! - **instances** as substitution nodes ([`Expr::Subst`], [`Expr::SubstRef`]),
//!   not expanded;
//! - **recursion** ([`Def::recursive`], [`Expr::RecFcn`]);
//! - **Java overrides** ([`StdOp`]), matched as TLC matches them, and
//!   refusals of the ones dive does not implement ([`Refusal`]);
//! - **effects** ([`Effects`]);
//! - **origins** with SANY's line and column ([`Origin`]) and levels
//!   ([`Level`]) for every node.
//!
//! The IR holds no values and no configuration: constants, overrides and
//! roles are bound by `dive-model`.
//!
//! # Example
//!
//! ```
//! use dive_ir::{Expr, lower};
//! use dive_sema::{analyze_source, Options};
//!
//! let src = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\n\
//!            Init == x = 0\nNext == x' = x + 1\n====\n";
//! let analysis = analyze_source("M.tla", src, &Options::default());
//! let ir = lower(&analysis).expect("SANY accepts it");
//! let next = ir.root_def("Next").expect("defined");
//! let body = ir.expr(ir.def(next).body);
//! assert!(matches!(body, Expr::Builtin { .. })); // `=`
//! assert_eq!(ir.vars().len(), 1);
//! ```
#![forbid(unsafe_code)]

/// The SHA-256 of this crate's covered sources, computed by its build script
/// (ADR 0175). The symbolic implementation identity combines it with the
/// other covered crates' digests, so a stored receipt, seal or obligation
/// cache from a build with other sources authorizes nothing.
pub const SOURCE_DIGEST: &str = env!("DIVE_SOURCE_DIGEST");

pub mod actions;
mod analysis;
pub mod certain;
pub mod effects;
pub mod expr;
pub mod ids;
mod intern;
mod lower;
pub mod origin;
mod prefix;
mod pretty;
mod question;
mod renaming;
pub mod specialize;
pub mod std_op;
pub mod subscript;
pub mod tables;
mod unbounded;
pub mod validate;

pub use dive_sema::hashtable;
pub use effects::Effects;
pub use expr::{
    Arg, Bound, BuiltinOp, CaseArm, ExceptUpdate, Expr, Field, JunctionKind, LocalRef, OpRef, Pass,
    QuantKind, SubstBinding, Unevaluable,
};
pub use ids::{ConstId, DeclId, DefId, ExprId, FileId, ModuleId, Slot, VarId};
pub use lower::{LowerError, lower};
pub use origin::{FileInfo, Origin};
pub use prefix::PrefixEquation;
pub use question::Question;
pub use renaming::{OwnState, OwnVariable};
pub use specialize::{MAX_SPECIALIZED_DEFINITIONS, Unknowns, Unspecialized};
pub use std_op::{OrderRead, StdKind, StdOp, StdSupport};

use serde::{Deserialize, Serialize};

/// A TLA+ level (SANY's order: constant < state < action < temporal).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Level {
    /// Constant level.
    Constant,
    /// State level: depends on unprimed variables.
    State,
    /// Action level: depends on primed variables.
    Action,
    /// Temporal level.
    Temporal,
}

impl From<dive_sema::Level> for Level {
    fn from(l: dive_sema::Level) -> Self {
        match l {
            dive_sema::Level::Constant => Self::Constant,
            dive_sema::Level::State => Self::State,
            dive_sema::Level::Action => Self::Action,
            dive_sema::Level::Temporal => Self::Temporal,
        }
    }
}

/// One lowered specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ir {
    pub(crate) files: Vec<FileInfo>,
    pub(crate) modules: Vec<Module>,
    pub(crate) root: ModuleId,
    pub(crate) defs: Vec<Def>,
    pub(crate) exprs: Vec<Node>,
    pub(crate) decls: Vec<Decl>,
    pub(crate) vars: Vec<DeclId>,
    /// The state variables in TLC's order (`varLoc`), as [`Ir::tlc_var_order`].
    pub(crate) tlc_vars: Vec<VarId>,
    pub(crate) consts: Vec<DeclId>,
    pub(crate) refusals: Vec<Refusal>,
    /// The names SANY's lexer interns, first occurrences, in parse order
    /// ([`Ir::lexical_names`]).
    pub(crate) lexical_names: Vec<Box<str>>,
    /// For each expression, the index of the `dive-sema` node it was lowered
    /// from (`dive_sema::NodeId::index`).
    pub(crate) sema_nodes: Vec<u32>,
    /// The operand origin of a primed variable, before prime folding.
    pub(crate) prime_origins: Vec<(ExprId, Origin)>,
    /// The frame slot of each lexically resolved EXCEPT `@`.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub(crate) lexical_at: std::collections::BTreeMap<ExprId, LocalRef>,
    /// The definitions a configuration substitutes for constants
    /// ([`Ir::bind_effects`]).
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub(crate) bound_consts: std::collections::BTreeMap<ConstId, DefId>,
    /// The definitions a configuration substitutes for definitions.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub(crate) bound_defs: std::collections::BTreeMap<DefId, DefId>,
    /// Function constructors evaluated during binding, including those
    /// whose SANY level is higher than constant.
    #[serde(default, skip_serializing_if = "std::collections::BTreeSet::is_empty")]
    pub(crate) precomputed_functions: std::collections::BTreeSet<DefId>,
    /// The applications of a Java-implemented operator that name another
    /// `INSTANCE` copy of it than the root module's (`I!Len`).
    #[serde(default, skip_serializing_if = "std::collections::BTreeSet::is_empty")]
    pub(crate) other_std_uses: std::collections::BTreeSet<(ExprId, u32)>,
    /// The root definitions [`Ir::split_std_uses`] has set apart.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) split_std: Vec<DefId>,
    /// The references [`Ir::with_walked_replacements`] marked, with the
    /// definition each stands for.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub(crate) walked: std::collections::BTreeMap<ExprId, DefId>,
    /// The bodies [`Ir::with_operator_tables`] wrote, with the operator each
    /// is the table of.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub(crate) tables: std::collections::BTreeMap<ExprId, String>,
}

/// An expression node with its annotations.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Node {
    /// The expression.
    pub expr: Expr,
    /// Where it comes from.
    pub origin: Origin,
    /// SANY's level, from level checking.
    pub level: Level,
    /// Its effects, including those of the definitions it uses.
    pub effects: Effects,
}

/// A module, file-level or inner.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Module {
    /// The name.
    pub name: String,
    /// The file it is in.
    pub file: Option<FileId>,
    /// 0 for a file's top module.
    pub nesting: u32,
    /// The module this one is nested in.
    pub parent: Option<ModuleId>,
    /// One of the embedded standard modules.
    pub standard: bool,
    /// Some module instantiates it.
    pub instantiated: bool,
    /// Directly extended modules.
    pub extends: Vec<ModuleId>,
    /// The module's context in SANY's insertion order: every symbol visible
    /// in it, including extended and instantiated definitions and `LOCAL`
    /// ones. This is what TLC's `ModuleNode.getOpDefs` and the configuration
    /// look names up in.
    pub context: Vec<(String, Symbol)>,
    /// The `ASSUME`s, including extended ones, in order.
    pub assumptions: Vec<DefId>,
    /// The `THEOREM` statements, including extended ones, in order. TLC never
    /// evaluates them, but it does process their literals at start-up.
    pub theorems: Vec<DefId>,
    /// For each of [`Module::assumptions`], whether it is written `AXIOM`.
    /// TLC never checks those (`Tool.checkAssumptions`, `getAssumptionIsAxiom`).
    pub axioms: Vec<bool>,
    /// The module's `CONSTANT` declarations, including extended and
    /// instantiated ones, in SANY's order (`ModuleNode.getConstantDecls`):
    /// the order in which TLC binds and processes them
    /// (`SpecProcessor.processSpec`, `processConstantDefns`).
    pub tlc_constants: Vec<DeclId>,
}

/// What a name in a module's context denotes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Symbol {
    /// A definition.
    Def(DefId),
    /// A `CONSTANT` or `VARIABLE`.
    Decl(DeclId),
    /// An instance name `I` of `I == INSTANCE M`; its definitions are the
    /// `I!Op` entries.
    Instance,
}

/// A `CONSTANT` or `VARIABLE` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Decl {
    /// The name.
    pub name: String,
    /// The module that declares it.
    pub module: ModuleId,
    /// `VARIABLE` rather than `CONSTANT`.
    pub variable: bool,
    /// The arity (`CONSTANT F(_, _)` has 2).
    pub arity: u32,
    /// Its id as a root state variable, if it is one.
    pub var: Option<VarId>,
    /// Its id as a constant, if it is one.
    pub constant: Option<ConstId>,
    /// Some instance substitutes it, so references are
    /// [`Expr::SubstRef`]/[`OpRef::Subst`].
    pub substituted: bool,
    /// Where it is declared.
    pub origin: Origin,
    /// SANY's level.
    pub level: Level,
}

/// What kind of definition a [`Def`] is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DefKind {
    /// An operator definition `Op(p) == e`.
    Operator,
    /// A function definition `f[x \in S] == e`; the body is an
    /// [`Expr::FcnCons`] or [`Expr::RecFcn`].
    Function,
    /// A `LAMBDA`.
    Lambda,
    /// A named or unnamed theorem.
    Theorem,
    /// A named or unnamed assumption.
    Assumption,
}

/// Where a definition sits, which decides its frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DefScope {
    /// A module-level definition, assumption or theorem: its own frame, with
    /// no parent.
    TopLevel,
    /// A `LET` operator with parameters: its own frame, whose parent is the
    /// frame the `LET` was evaluated in (its closure).
    Local {
        /// The definition whose frame is the parent.
        parent: DefId,
    },
    /// A definition lowered at its single point of use, with its own frame
    /// whose parent is the frame of the use: a `LAMBDA`, or a `LET`
    /// definition reached through a subexpression selector from outside its
    /// `LET` (`Op(1)!(2)!F(3)`). TLC finds neither in its context and
    /// evaluates the body in the context of the use, so names the selector
    /// binds are visible in it. [`Expr::Def`] of a zero-arity one evaluates
    /// the body in a fresh frame.
    Inline {
        /// The definition whose frame is the parent.
        parent: DefId,
    },
    /// A zero-arity `LET` definition: a thunk in `slot` of the frame of
    /// `parent`, created each time the `LET` is evaluated
    /// (`Tool.java:1849-1861`). Its body is evaluated in that frame.
    LetValue {
        /// The definition whose frame holds the slot.
        parent: DefId,
        /// The slot.
        slot: Slot,
        /// Whether the thunk may be evaluated eagerly.
        pass: Pass,
    },
}

/// A parameter.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Param {
    /// The name.
    pub name: String,
    /// 0 for an ordinary parameter, the arity of an operator parameter.
    pub arity: u32,
}

/// What a frame slot holds.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SlotKind {
    /// A parameter: a thunk, or an operator for an operator parameter.
    Param,
    /// A bound variable of a quantifier, set constructor, function or
    /// `CHOOSE`: a value.
    Bound,
    /// A zero-arity `LET` definition: a thunk.
    LetValue(DefId),
    /// The name of a recursive function inside its own body.
    FcnName,
}

/// One slot of a frame.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SlotInfo {
    /// The source name.
    pub name: String,
    /// What it holds.
    pub kind: SlotKind,
}

/// A definition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Def {
    /// The name, qualified for instantiated definitions (`I!Op`). `LAMBDA`
    /// for a `LAMBDA`; empty for an unnamed assumption or theorem.
    pub name: String,
    /// The module whose context it belongs to.
    pub module: ModuleId,
    /// What it is.
    pub kind: DefKind,
    /// Where it sits.
    pub scope: DefScope,
    /// Frame nesting depth: 0 for top-level definitions, the parent's depth
    /// plus one for [`DefScope::Local`] and [`DefScope::Inline`], the parent's depth for
    /// [`DefScope::LetValue`].
    pub depth: u32,
    /// The parameters; they are slots `0..params.len()` of the frame.
    pub params: Vec<Param>,
    /// The frame's slots. Empty for [`DefScope::LetValue`], whose slots
    /// belong to the parent's frame.
    pub frame: Vec<SlotInfo>,
    /// The body. For a [`StdOp`] this is the TLA+ definition, kept for
    /// documentation; it is never evaluated.
    pub body: ExprId,
    /// Declared `RECURSIVE`. The definition call graph is cyclic only
    /// through these.
    pub recursive: bool,
    /// `LOCAL`.
    pub local: bool,
    /// The Java override TLC uses instead of the body.
    pub std: Option<StdOp>,
    /// For an instantiated definition, the definition it instantiates.
    pub source: Option<DefId>,
    /// Where it comes from.
    pub origin: Origin,
    /// SANY's level.
    pub level: Level,
    /// The effects of evaluating its body, to a fixed point over the
    /// definitions it uses.
    pub effects: Effects,
    /// A hash of its lowered body that ignores origins and ids (see
    /// [`crate::Ir::def_hash`]).
    pub hash: u64,
}

/// A use of a construct dive refuses. The model
/// refuses the specification as `unsupported`, naming the feature, if a
/// refused node is reachable from a role.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Refusal {
    /// What is refused.
    pub feature: Feature,
    /// The expression that uses it.
    pub expr: ExprId,
    /// The definition it is in.
    pub def: DefId,
}

/// A feature dive refuses.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[non_exhaustive]
pub enum Feature {
    /// A Java-overridden operator outside dive's standard library.
    StdOp(StdOp),
    /// A Java-overridden operator read through an `INSTANCE` with
    /// parameters. TLC passes it the instance's arguments too and stops.
    InstanceOperator(StdOp),
}

impl Feature {
    /// A user-facing name for the feature.
    #[must_use]
    pub fn name(&self) -> String {
        match self {
            Self::StdOp(op) => format!("{} ({})", op.qualified_name(), op.support().describe()),
            Self::InstanceOperator(op) => format!(
                "{} through an INSTANCE with parameters",
                op.qualified_name()
            ),
        }
    }
}

impl Ir {
    /// The source files.
    #[must_use]
    pub fn files(&self) -> &[FileInfo] {
        &self.files
    }

    /// The modules: each file-level module after the modules it depends on,
    /// its inner modules before it.
    #[must_use]
    pub fn modules(&self) -> &[Module] {
        &self.modules
    }

    /// One module.
    ///
    /// # Panics
    ///
    /// If the id is not from this IR.
    #[must_use]
    pub fn module(&self, id: ModuleId) -> &Module {
        &self.modules[id.index()]
    }

    /// The root module.
    #[must_use]
    pub fn root(&self) -> ModuleId {
        self.root
    }

    /// Every definition.
    #[must_use]
    pub fn defs(&self) -> &[Def] {
        &self.defs
    }

    /// One definition.
    ///
    /// # Panics
    ///
    /// If the id is not from this IR.
    #[must_use]
    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id.index()]
    }

    /// Records that binding produced a function value for this definition.
    /// Its body and SANY level are unchanged.
    ///
    /// ```
    /// # fn example(ir: &mut dive_ir::Ir, f: dive_ir::DefId) {
    /// ir.mark_precomputed_function(f);
    /// assert!(ir.is_precomputed_function(f));
    /// # }
    /// ```
    pub fn mark_precomputed_function(&mut self, id: DefId) {
        self.precomputed_functions.insert(id);
    }

    /// Whether binding marked this function as a value. See
    /// [`Self::mark_precomputed_function`].
    #[must_use]
    pub fn is_precomputed_function(&self, id: DefId) -> bool {
        self.precomputed_functions.contains(&id)
    }

    /// A copy of this IR with one new expression: the conjunction of
    /// `items`, in order. It takes the first item's source location and the
    /// highest of their levels. `None` when `items` is empty or names an
    /// expression this IR does not have.
    ///
    /// A behavior specification can have several initial predicates, as in
    /// `Init /\\ Positive /\\ [][Next]_v`, and a consumer that reads one
    /// takes their conjunction.
    #[must_use]
    pub fn with_conjunction(&self, items: &[ExprId]) -> Option<(Self, ExprId)> {
        let first = *items.first()?;
        let mut level = self.exprs.get(first.index())?.level;
        for item in items {
            level = level.max(self.exprs.get(item.index())?.level);
        }
        let mut out = self.clone();
        let id = ExprId::from_index(out.exprs.len());
        let node = &self.exprs[first.index()];
        out.exprs.push(Node {
            expr: Expr::Junction {
                kind: JunctionKind::And,
                bulleted: true,
                items: items.into(),
            },
            origin: node.origin,
            level,
            effects: node.effects,
        });
        if let Some(&sema) = self.sema_nodes.get(first.index()) {
            out.sema_nodes.push(sema);
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        Some((out, id))
    }

    /// A copy of this IR with one more expression: the instance substitution
    /// `wrapper` around `body`, an expression `wrapper` already reaches
    /// without passing a second substitution. `None` when `wrapper` is no
    /// substitution or does not reach `body` that way.
    ///
    /// A consumer that takes apart a formula found under an instance, as TLC
    /// takes apart a property `Spec` of an instance, gives each part its
    /// substitution this way.
    #[must_use]
    pub fn with_substitution(&self, wrapper: ExprId, body: ExprId) -> Option<(Self, ExprId)> {
        let Expr::Subst { body: whole, .. } = &self.exprs.get(wrapper.index())?.expr else {
            return None;
        };
        let mut pending = vec![*whole];
        let mut seen = std::collections::HashSet::new();
        while let Some(e) = pending.pop() {
            if e == body {
                return self.under_substitution(wrapper, body);
            }
            if !seen.insert(e) {
                continue;
            }
            match self.expr(e) {
                Expr::Subst { .. } => {}
                Expr::Def(d) => pending.push(self.def(*d).body),
                other => other.for_each_child(|child| pending.push(child)),
            }
        }
        None
    }

    /// As [`Self::with_substitution`], for a `body` that `wrapper` reaches in
    /// any way, such as through an operator it applies. The caller knows that
    /// `wrapper` is the only substitution in force there. `None` when `wrapper`
    /// is no substitution.
    #[must_use]
    pub fn under_substitution(&self, wrapper: ExprId, body: ExprId) -> Option<(Self, ExprId)> {
        let node = self.exprs.get(wrapper.index())?;
        let Expr::Subst { bindings, .. } = &node.expr else {
            return None;
        };
        self.exprs.get(body.index())?;
        let mut out = self.clone();
        let id = ExprId::from_index(out.exprs.len());
        out.exprs.push(Node {
            expr: Expr::Subst {
                bindings: bindings.clone(),
                body,
            },
            origin: node.origin,
            level: node.level,
            effects: node.effects,
        });
        if let Some(&sema) = self.sema_nodes.get(wrapper.index()) {
            out.sema_nodes.push(sema);
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        Some((out, id))
    }

    /// A copy of this IR with one more expression: the quantifier or `LET`
    /// `binder` with `body` for its own. `None` when `binder` is neither or an
    /// expression is not of this IR.
    ///
    /// A consumer that takes `\A k \in S : P /\ Q` apart, as TLC does for a
    /// property, gives each part its bound variables this way. The caller
    /// knows that `binder` binds them where it finds `body`.
    #[must_use]
    pub fn with_binder(&self, binder: ExprId, body: ExprId) -> Option<(Self, ExprId)> {
        let node = self.exprs.get(binder.index())?;
        self.exprs.get(body.index())?;
        let mut expr = node.expr.clone();
        match &mut expr {
            Expr::Quant { body: own, .. } | Expr::Let { body: own, .. } => *own = body,
            _ => return None,
        }
        let mut out = self.clone();
        let id = ExprId::from_index(out.exprs.len());
        out.exprs.push(Node {
            expr,
            origin: node.origin,
            level: node.level,
            effects: node.effects,
        });
        if let Some(&sema) = self.sema_nodes.get(binder.index()) {
            out.sema_nodes.push(sema);
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        Some((out, id))
    }

    /// A copy of this IR with one more expression, the conjunction of
    /// `e = e` for each `e` of `items`. It holds in every state where they
    /// all have values and fails to evaluate where one does not. `None` when
    /// `items` is empty or names an expression this IR does not have.
    ///
    /// A consumer that must evaluate expressions it does not use, as TLC
    /// evaluates a `VIEW`, checks this as one more invariant.
    #[must_use]
    pub fn with_self_equalities(&self, items: &[ExprId]) -> Option<(Self, ExprId)> {
        let mut out = self.clone();
        let mut equal = Vec::with_capacity(items.len());
        for &e in items {
            let args = Box::new([e, e]);
            equal.push(out.push_like(
                e,
                Expr::Builtin {
                    op: BuiltinOp::Eq,
                    args,
                },
            )?);
        }
        let first = *items.first()?;
        let id = out.push_like(
            first,
            Expr::Junction {
                kind: JunctionKind::And,
                bulleted: true,
                items: equal.into(),
            },
        )?;
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        Some((out, id))
    }

    /// Appends `expr` with the source location and level of `like`.
    fn push_like(&mut self, like: ExprId, expr: Expr) -> Option<ExprId> {
        let node = self.exprs.get(like.index())?;
        let (origin, level, effects) = (node.origin, node.level, node.effects);
        let id = ExprId::from_index(self.exprs.len());
        self.exprs.push(Node {
            expr,
            origin,
            level,
            effects,
        });
        if let Some(&sema) = self.sema_nodes.get(like.index()) {
            self.sema_nodes.push(sema);
        }
        Some(id)
    }

    /// Installs an explicitly verified local-class override on a definition.
    ///
    /// Returns false without mutation for a missing id, a non-native operator,
    /// a mismatched defining module/name, or non-value/wrong-arity parameters.
    /// Instantiated copies are checked against their source definition.
    /// The caller must verify the class identity before calling this method.
    pub fn set_native_override(&mut self, id: DefId, op: StdOp) -> bool {
        if op.phase() != std_op::Phase::Native {
            return false;
        }
        let Some(def) = self.defs.get(id.index()) else {
            return false;
        };
        if i32::try_from(def.params.len()).ok() != Some(op.java_arity())
            || def.params.iter().any(|p| p.arity != 0)
        {
            return false;
        }
        let mut source = id;
        for _ in 0..=self.defs.len() {
            let Some(def) = self.defs.get(source.index()) else {
                return false;
            };
            if let Some(next) = def.source {
                source = next;
            } else {
                let Some(module) = self.modules.get(def.module.index()) else {
                    return false;
                };
                if module.name != op.module() || def.name != op.name() {
                    return false;
                }
                self.defs[id.index()].std = Some(op);
                return true;
            }
        }
        false
    }

    /// Whether [`Self::bind_effects`] with these substitutions would change
    /// an effect: some replacement has an effect its target lacks.
    ///
    /// ```
    /// # fn example(ir: &dive_ir::Ir) {
    /// assert!(!ir.binding_adds_effects(&Default::default(), &Default::default()));
    /// # }
    /// ```
    #[must_use]
    pub fn binding_adds_effects(
        &self,
        consts: &std::collections::BTreeMap<ConstId, DefId>,
        defs: &std::collections::BTreeMap<DefId, DefId>,
    ) -> bool {
        let of = |d: &DefId| {
            self.defs
                .get(d.index())
                .map_or(Effects::NONE, |d| d.effects.host())
        };
        if *consts == self.bound_consts && *defs == self.bound_defs {
            return false;
        }
        consts.values().any(|by| of(by) != Effects::NONE)
            || defs.iter().any(|(d, by)| !of(d).contains(of(by)))
    }

    /// Records the definitions a configuration substitutes for constants
    /// (`C <- D`) and for definitions (`Op <- Other`), and recomputes every
    /// effect with them: a use of the replaced name is impure where its
    /// replacement is ([`Effects::IMPURE`], [`Effects::LIVE_TLCGET`]), so a
    /// `RandomElement` reached only through a substitution marks the
    /// expressions that reach it. The other effects stay those of the
    /// source text.
    ///
    /// ```
    /// # fn example(ir: &mut dive_ir::Ir, c: dive_ir::ConstId, d: dive_ir::DefId) {
    /// ir.bind_effects([(c, d)].into(), Default::default());
    /// # }
    /// ```
    pub fn bind_effects(
        &mut self,
        consts: std::collections::BTreeMap<ConstId, DefId>,
        defs: std::collections::BTreeMap<DefId, DefId>,
    ) {
        self.bound_consts = consts;
        self.bound_defs = defs;
        analysis::compute_effects(self);
    }

    /// Recompute expression effects for a binding with known scalar definitions.
    /// The caller supplies non-native definitions whose values replace
    /// their original bodies for every use. A direct inspection of the replaced
    /// body still reports its original primitive operations.
    ///
    /// ```
    /// # fn example(ir: &dive_ir::Ir, fixed: dive_ir::DefId) {
    /// let flags = ir.effects_with_fixed_definitions(&[fixed].into());
    /// assert_eq!(flags.len(), ir.nodes().len());
    /// # }
    /// ```
    #[must_use]
    pub fn effects_with_fixed_definitions(
        &self,
        fixed: &std::collections::BTreeSet<DefId>,
    ) -> Vec<Effects> {
        analysis::effect_tables(self, |i| fixed.contains(&DefId::from_index(i))).0
    }

    /// Whether `a` and `b`, two operands in one scope, are the same
    /// expression with one value: written alike and referring to the same
    /// definitions, variables and bound names, below the action level, and
    /// without effects or a constant the configuration may bind. By Leibniz
    /// `a = b` is then TRUE, whatever that value is.
    ///
    /// ```
    /// # fn example(ir: &dive_ir::Ir, a: dive_ir::ExprId, b: dive_ir::ExprId) {
    /// if ir.same_pure_expression(a, b) {
    ///     // `a = b` holds without comparing the two values.
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn same_pure_expression(&self, a: ExprId, b: ExprId) -> bool {
        let unfit = Effects::IMPURE
            .union(Effects::LIVE_TLCGET)
            .union(Effects::OPEN);
        let fit = |e: ExprId| {
            self.exprs
                .get(e.index())
                .is_some_and(|n| n.level <= Level::State && !n.effects.intersects(unfit))
        };
        fit(a) && fit(b) && pretty::expr_text(self, a) == pretty::expr_text(self, b)
    }

    /// Every expression node.
    #[must_use]
    pub fn nodes(&self) -> &[Node] {
        &self.exprs
    }

    /// One expression node.
    ///
    /// # Panics
    ///
    /// If the id is not from this IR.
    #[must_use]
    pub fn node(&self, id: ExprId) -> &Node {
        &self.exprs[id.index()]
    }

    /// The variable operand's source location before a prime was folded
    /// into its node. TLC reports this location when reading an unassigned
    /// successor variable, while the node itself keeps the whole prime's
    /// origin for other diagnostics.
    #[must_use]
    pub fn prime_operand_origin(&self, id: ExprId) -> Option<Origin> {
        self.prime_origins
            .iter()
            .find_map(|(expr, origin)| (*expr == id).then_some(*origin))
    }

    /// The original declaration header of a definition, including formal
    /// parameters. Reuses the source lexer so comments, tabs and UTF-16
    /// columns retain their original positions. Synthetic origins return None.
    ///
    /// ```
    /// let analysis = dive_sema::analyze_source("M.tla",
    ///     "---- MODULE M ----\nEXTENDS Naturals\nN(x) == x+1\n====\n",
    ///     &dive_sema::Options::default());
    /// let ir = dive_ir::lower(&analysis).expect("valid source");
    /// let definition = ir.root_def("N").expect("N");
    /// let header = ir.definition_declaration_origin(definition).expect("source header");
    /// assert_eq!((header.begin, header.end), ((3, 1), (3, 4)));
    /// ```
    #[must_use]
    pub fn definition_declaration_origin(&self, id: DefId) -> Option<Origin> {
        let origin = self.defs.get(id.index())?.origin;
        let file = self.files.get(origin.file?.index())?;
        let text = file
            .source
            .get(origin.range.0 as usize..origin.range.1 as usize)?;
        let tokens = dive_syntax::tokens::tokenize_spec(text);
        let mut header = tokens
            .iter()
            .filter(|token| !token.kind.is_trivia())
            .skip_while(|token| token.kind == dive_syntax::SyntaxKind::LOCAL_KW)
            .take_while(|token| token.kind != dive_syntax::SyntaxKind::DEF_EQ);
        let first = header.next()?;
        let last = header.last().unwrap_or(first);
        let start = origin.range.0.checked_add(u32::from(first.range.start()))?;
        let end = origin.range.0.checked_add(u32::from(last.range.end()))?;
        let positions = origin::Positions::new(&file.source);
        Some(Origin {
            range: (start, end),
            begin: positions.position(&file.source, start as usize, false),
            end: positions.position(&file.source, end.checked_sub(1)? as usize, true),
            ..origin
        })
    }

    /// One expression.
    ///
    /// # Panics
    ///
    /// If the id is not from this IR.
    #[must_use]
    pub fn expr(&self, id: ExprId) -> &Expr {
        &self.node(id).expr
    }

    /// Every declaration.
    #[must_use]
    pub fn decls(&self) -> &[Decl] {
        &self.decls
    }

    /// One declaration.
    ///
    /// # Panics
    ///
    /// If the id is not from this IR.
    #[must_use]
    pub fn decl(&self, id: DeclId) -> &Decl {
        &self.decls[id.index()]
    }

    /// The root module's state variables, by [`VarId`].
    #[must_use]
    pub fn vars(&self) -> &[DeclId] {
        &self.vars
    }

    /// The root module's state variables in TLC's order: entry `i` is the
    /// variable whose `varLoc` is `i` (`SpecProcessor.processSpec`), a
    /// permutation of the [`VarId`]s.
    ///
    /// TLC keeps a state's values in this order. `TLCStateMut.fingerPrint`
    /// walks them in it, so TLC's state fingerprints need it, and TLC prints
    /// states in it. It is SANY's `ModuleNode.getVariableDecls`: the reverse of
    /// the enumeration order of the root module context's Java `Hashtable`
    /// ([`dive_sema::hashtable`]), which depends on every name in that context.
    /// The [`VarId`]s themselves stay in the context's insertion order.
    ///
    /// ```
    /// let src = "---- MODULE M ----\nVARIABLES x, y, z, pc, msgs\n====\n";
    /// let a = dive_sema::analyze_source("M.tla", src, &dive_sema::Options::default());
    /// let ir = dive_ir::lower(&a).unwrap();
    /// let names: Vec<&str> = ir
    ///     .tlc_var_order()
    ///     .iter()
    ///     .map(|&v| ir.decl(ir.vars()[v.index()]).name.as_str())
    ///     .collect();
    /// // As the pinned TLC numbers them.
    /// assert_eq!(names, ["msgs", "x", "y", "z", "pc"]);
    /// ```
    #[must_use]
    pub fn tlc_var_order(&self) -> &[VarId] {
        &self.tlc_vars
    }

    /// The token images SANY's lexer interns while it parses the
    /// specification, each at its first occurrence, in the order the files
    /// were parsed (the root module first, then each module as the loader
    /// finds it). Comments and whitespace are not interned; a string literal's
    /// image keeps its quotes, because SANY interns the token, not the string.
    ///
    /// TLC orders strings, model values and record fields by intern token,
    /// so this is the part of TLC's encounter order that the front
    /// end decides. `dive-model` builds the run's interner from it.
    #[must_use]
    pub fn lexical_names(&self) -> &[Box<str>] {
        &self.lexical_names
    }

    /// The constants of every module, by [`ConstId`].
    #[must_use]
    pub fn consts(&self) -> &[DeclId] {
        &self.consts
    }

    /// The index of the `dive-sema` node an expression was lowered from
    /// (`dive_sema::NodeId::index` in the analysis that was lowered).
    #[must_use]
    pub fn sema_node(&self, id: ExprId) -> Option<usize> {
        self.sema_nodes
            .get(id.index())
            .filter(|&&n| n != u32::MAX)
            .map(|&n| n as usize)
    }

    /// The lexical frame reference of an EXCEPT `@`.
    #[must_use]
    pub fn lexical_at(&self, id: ExprId) -> Option<LocalRef> {
        self.lexical_at.get(&id).copied()
    }

    /// Every use of a refused feature, in definition order.
    #[must_use]
    pub fn refusals(&self) -> &[Refusal] {
        &self.refusals
    }

    /// Looks up a name in a module's context.
    #[must_use]
    pub fn lookup(&self, module: ModuleId, name: &str) -> Option<Symbol> {
        self.modules
            .get(module.index())?
            .context
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, s)| *s)
    }

    /// Whether the specification applies another `INSTANCE` copy of the
    /// Java-implemented operator that `root_def` defines, so that
    /// [`Ir::split_std_uses`] has something to tell apart.
    #[must_use]
    pub fn uses_other_std_copy(&self, root_def: DefId) -> bool {
        let Some(op) = self.defs.get(root_def.index()).and_then(|d| d.std) else {
            return false;
        };
        self.other_std_uses.iter().any(|&(e, slot)| {
            let named = self.exprs.get(e.index()).and_then(|node| {
                let refs = node.expr.op_refs();
                refs.into_iter().nth(slot as usize)
            });
            named == Some(&OpRef::Std(op))
        })
    }

    /// Prepares for a configuration's global entry on `root_def`, a
    /// Java-implemented definition of the root module. TLC applies it to that
    /// definition only, not to the other `INSTANCE` copies of the operator.
    /// The root's uses, applied or passed on, come to name `root_def`; the
    /// copies' go on naming the operator.
    pub fn split_std_uses(&mut self, root_def: DefId) {
        let Some(op) = self.defs.get(root_def.index()).and_then(|d| d.std) else {
            return;
        };
        for (i, node) in self.exprs.iter_mut().enumerate() {
            #[allow(clippy::cast_possible_truncation, reason = "dense ids")]
            let e = ExprId(i as u32);
            let mut applied = false;
            // Callees, operator arguments and operator substitutions.
            for (slot, named) in (0u32..).zip(node.expr.op_refs_mut()) {
                if *named == OpRef::Std(op) && !self.other_std_uses.contains(&(e, slot)) {
                    *named = OpRef::Def(root_def);
                    applied |= slot == 0;
                }
            }
            // A definition's arguments are laziness points.
            if applied && let Expr::Apply { args, .. } = &mut node.expr {
                for arg in args.iter_mut() {
                    if let Arg::Expr { pass, .. } = arg {
                        *pass = Pass::Lazy;
                    }
                }
            }
        }
        self.split_std.push(root_def);
    }

    /// Whether an entry on `d` reaches the uses that name its operator: not
    /// when `d` is the root definition [`Ir::split_std_uses`] set apart.
    #[must_use]
    pub fn reaches_std_uses(&self, d: DefId) -> bool {
        !self.split_std.contains(&d)
    }

    /// Marks `d` recursive. A configuration's `Op <- B`, where `B` uses `Op`,
    /// makes `B` call itself although no `RECURSIVE` declares it.
    pub fn set_recursive(&mut self, d: DefId) {
        if let Some(def) = self.defs.get_mut(d.index()) {
            def.recursive = true;
        }
    }

    /// The definition `name` in the root module's context.
    #[must_use]
    pub fn root_def(&self, name: &str) -> Option<DefId> {
        match self.lookup(self.root, name)? {
            Symbol::Def(d) => Some(d),
            _ => None,
        }
    }

    /// Original token image of an expression, without whitespace or comments.
    /// This is the source-backed counterpart of SANY's
    /// `SyntaxTreeNode.getHumanReadableImage`, used for startup warnings.
    /// Synthetic nodes without source evidence return `None`.
    #[must_use]
    pub fn human_readable_image(&self, expr: ExprId) -> Option<String> {
        let origin = &self.node(expr).origin;
        let source = &self.files.get(origin.file?.index())?.source;
        let text = source.get(origin.range.0 as usize..origin.range.1 as usize)?;
        Some(
            dive_syntax::tokens::tokenize_spec(text)
                .into_iter()
                .filter(|token| !token.kind.is_trivia())
                .map(|token| &text[token.range])
                .collect(),
        )
    }

    /// SANY's location string for an origin, `line L, col C to line L2, col
    /// C2 of module M`, as TLC prints it.
    #[must_use]
    pub fn location(&self, origin: &Origin) -> String {
        let module = origin
            .file
            .and_then(|f| self.files.get(f.index()))
            .map_or("null", |f| f.module.as_str());
        origin::location_string(origin, module)
    }

    /// The structural hash of a definition: its lowered body with origins
    /// ignored and definitions, declarations and standard operators named
    /// rather than numbered. Equal for equal definitions across edits
    /// elsewhere in the specification.
    #[must_use]
    pub fn def_hash(&self, id: DefId) -> u64 {
        self.def(id).hash
    }

    /// A copy of this IR in which each listed definition's body is the
    /// Boolean beside it, whatever its parameters, as a configuration's
    /// `Op <- TRUE` or `Op <- FALSE` makes it. `None` when an entry names a
    /// definition this IR does not have.
    #[must_use]
    pub fn with_boolean_bodies(&self, bodies: &[(DefId, bool)]) -> Option<Self> {
        let mut out = self.clone();
        for &(id, value) in bodies {
            let body = out.defs.get(id.index())?.body;
            let like = self.exprs.get(body.index())?;
            let new = ExprId::from_index(out.exprs.len());
            out.exprs.push(Node {
                expr: Expr::Bool(value),
                origin: like.origin,
                level: Level::Constant,
                effects: like.effects,
            });
            if let Some(&sema) = self.sema_nodes.get(body.index()) {
                out.sema_nodes.push(sema);
            }
            let def = out.defs.get_mut(id.index())?;
            def.body = new;
            def.level = Level::Constant;
            def.recursive = false;
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        Some(out)
    }

    /// A copy of this IR with the constant `value` as a new expression, placed
    /// where `at` is in the source. `None` when this IR has no `at`.
    #[must_use]
    pub fn with_boolean(&self, value: bool, at: ExprId) -> Option<(Self, ExprId)> {
        let origin = self.exprs.get(at.index())?.origin;
        let mut out = self.clone();
        let new = ExprId::from_index(out.exprs.len());
        out.exprs.push(Node {
            expr: Expr::Bool(value),
            origin,
            level: Level::Constant,
            effects: Effects::default(),
        });
        if let Some(&sema) = self.sema_nodes.get(at.index()) {
            out.sema_nodes.push(sema);
        }
        Some((out, new))
    }

    /// Points every use of the standard operator `op` at `to`: applied,
    /// passed as an operator, or named in `WITH`.
    fn redirect_std(&mut self, op: StdOp, to: DefId) {
        for node in &mut self.exprs {
            if let Expr::Apply { callee, args } = &node.expr
                && *callee == OpRef::Std(op)
                && args.is_empty()
            {
                node.expr = Expr::Def(to);
                continue;
            }
            for named in node.expr.op_refs_mut() {
                if *named == OpRef::Std(op) {
                    *named = OpRef::Def(to);
                }
            }
        }
    }

    /// A copy of this IR in which `I!Nat` and `I!Int`, with `I` an instance
    /// written in a `LET`, are the sets that `Nat` and `Int` name. TLC
    /// evaluates the body of the standard module there, which is the
    /// placeholder `{ }` (D-094). Like `I!Nat` with `I` in a module, neither
    /// is the `Nat` that a configuration replaces in the root module. `None`
    /// when the specification has no such value.
    #[must_use]
    pub fn with_let_number_sets(&self) -> Option<Self> {
        let mut found = Vec::new();
        for def in &self.defs {
            let Some(op @ (StdOp::NaturalsNat | StdOp::IntegersNat | StdOp::IntegersInt)) = def.std
            else {
                continue;
            };
            if !matches!(def.scope, DefScope::LetValue { .. }) {
                continue;
            }
            let mut body = def.body;
            while let Expr::Subst { body: inner, .. } = self.expr(body) {
                body = *inner;
            }
            found.push((body, op));
        }
        if found.is_empty() {
            return None;
        }
        let mut out = self.clone();
        for (body, op) in found {
            out.exprs.get_mut(body.index())?.expr = Expr::Apply {
                callee: OpRef::Std(op),
                args: Box::default(),
            };
            out.other_std_uses.insert((body, 0));
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        Some(out)
    }

    /// A copy of this IR that no longer refuses a standard operator applied
    /// through an `INSTANCE` with parameters, such as `I(n)!Len(s)`. Its
    /// arguments are its own already, and no standard operator depends on
    /// what an instance substitutes. Where the operator itself is passed on
    /// it stays refused. `None` when there is none to change.
    #[must_use]
    pub fn with_instance_operators(&self) -> Option<Self> {
        let passed_on = ExprId(u32::MAX);
        let applied =
            |r: &Refusal| matches!(r.feature, Feature::InstanceOperator(_)) && r.expr != passed_on;
        self.refusals.iter().any(applied).then(|| {
            let mut out = self.clone();
            out.refusals.retain(|r| !applied(r));
            out
        })
    }

    /// A copy of this IR in which each `(from, to)` pair of `redirects` is
    /// written out: `from` is defined as `to` is, under its own name, as a
    /// configuration's `from <- to` makes it. A consumer that reads
    /// definitions then needs no redirection table. Where `from` is a
    /// standard operator, such as `Nat`, its applications name `to`
    /// instead. `None` when a pair names a definition this IR does not have.
    #[must_use]
    pub fn with_redirects(&self, redirects: &[(DefId, DefId)]) -> Option<Self> {
        let mut out = self.clone();
        for &(from, to) in redirects {
            let mut def = self.defs.get(to.index())?.clone();
            let slot = out.defs.get_mut(from.index())?;
            def.name.clone_from(&slot.name);
            let replaced = slot.std;
            *slot = def;
            // A definition set apart from the other copies of its operator
            // is named by its own uses, which have the new body already.
            if let Some(op) = replaced
                && self.reaches_std_uses(from)
            {
                out.redirect_std(op, to);
            }
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        Some(out)
    }

    /// A copy in which each application of a constant operator `c` names
    /// the definition `to` the configuration replaces it with (`c <- to`),
    /// also where the operator is passed as an argument or to an instance.
    #[must_use]
    pub fn with_constant_operators(&self, replacements: &[(ConstId, DefId)]) -> Self {
        let mut out = self.clone();
        for &(c, to) in replacements {
            for node in &mut out.exprs {
                if let Expr::Subst { bindings, .. } = &mut node.expr {
                    for binding in bindings.iter_mut() {
                        if let Arg::Op { op, .. } = &mut binding.value
                            && *op == OpRef::Const(c)
                        {
                            *op = OpRef::Def(to);
                        }
                    }
                }
                let Expr::Apply { callee, args } = &mut node.expr else {
                    continue;
                };
                for arg in args.iter_mut() {
                    if let Arg::Op { op, .. } = arg
                        && *op == OpRef::Const(c)
                    {
                        *op = OpRef::Def(to);
                    }
                }
                if *callee == OpRef::Const(c) {
                    *callee = OpRef::Def(to);
                }
            }
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        out
    }

    /// Marks the references an action walks because the configuration
    /// replaces them with a definition that can yield several witnesses.
    /// Other uses still read the value. [`Ir::walked`] reads these marks.
    #[must_use]
    pub fn with_walked_replacements(
        &self,
        constants: &[(ConstId, DefId)],
        definitions: &[DefId],
    ) -> Self {
        let mut out = self.clone();
        let target = |e| match self.expr(e) {
            Expr::Const(c) => constants.iter().find(|(from, _)| from == c).map(|x| x.1),
            Expr::Def(d) => definitions.contains(d).then_some(*d),
            _ => None,
        };
        for i in 0..self.exprs.len() {
            let expr = ExprId::from_index(i);
            let Some(mut to) = target(expr) else {
                continue;
            };
            // A chain K <- H, H == L, L <- G also gives G's constructor
            // when K is applied. Stop at an ordinary (unreplaced) name.
            for _ in 0..constants.len() + definitions.len() {
                let Some(next) = target(self.def(to).body) else {
                    break;
                };
                to = next;
            }
            let choice = |e| {
                matches!(
                    self.expr(e),
                    Expr::Junction {
                        kind: JunctionKind::Or,
                        ..
                    } | Expr::Quant {
                        kind: QuantKind::Exists,
                        ..
                    } | Expr::FcnCons { .. }
                        | Expr::RecFcn { .. }
                        // A local or passed argument may itself be a lazy
                        // expression. Only the walk has its binding.
                        | Expr::Local(_)
                        | Expr::Apply {
                            callee: OpRef::Param(_) | OpRef::Const(_),
                            ..
                        }
                )
            };
            if self.guard_contains(self.def(to).body, choice, target) {
                out.walked.insert(expr, to);
            }
        }
        out
    }

    /// The definition an action walks at `e`, if the configuration put one
    /// there ([`Ir::with_walked_replacements`]).
    #[must_use]
    pub fn walked(&self, e: ExprId) -> Option<DefId> {
        self.walked.get(&e).copied()
    }

    /// Whether an action walks a replacement inside this guard. A
    /// conjunction or implication can hide the replaced reference from a
    /// caller that would otherwise read the whole guard as one test.
    #[must_use]
    pub fn walks_replacement(&self, e: ExprId) -> bool {
        !self.walked.is_empty() && self.guard_contains(e, |e| self.walked(e).is_some(), |_| None)
    }

    /// Follow only positions walked as actions. Conditions and ordinary
    /// references are values. Substitutions may refer back to one another.
    fn guard_contains(
        &self,
        e: ExprId,
        matches: impl Fn(ExprId) -> bool,
        target: impl Fn(ExprId) -> Option<DefId>,
    ) -> bool {
        let mut pending = vec![e];
        let mut seen = std::collections::HashSet::new();
        while let Some(e) = pending.pop() {
            if !seen.insert(e) {
                continue;
            }
            if matches(e) {
                return true;
            }
            match self.expr(e) {
                Expr::Junction { items, .. } => pending.extend(items.iter().copied()),
                Expr::Apply {
                    callee: OpRef::Def(def),
                    ..
                } if self.def(*def).std.is_none() => pending.push(self.def(*def).body),
                Expr::Label { body, .. }
                | Expr::Selected(body)
                | Expr::Let { body, .. }
                | Expr::Implies(_, body)
                | Expr::FcnApply { fcn: body, .. }
                | Expr::Quant {
                    kind: QuantKind::Forall,
                    body,
                    ..
                } => pending.push(*body),
                Expr::If { then, other, .. } => pending.extend([*then, *other]),
                Expr::Case { arms, other } => {
                    pending.extend(arms.iter().map(|a| a.value));
                    pending.extend(*other);
                }
                _ => {
                    if let Some(def) = target(e) {
                        pending.push(self.def(def).body);
                    }
                }
            }
        }
        false
    }

    /// A copy in which each use of a constant `c` without parameters reads
    /// the definition `to` the configuration replaces it with (`c <- to`),
    /// so that a consumer evaluates what is written rather than a value.
    #[must_use]
    pub fn with_constant_definitions(&self, replacements: &[(ConstId, DefId)]) -> Self {
        let mut out = self.clone();
        for node in &mut out.exprs {
            if let Expr::Const(c) = node.expr
                && let Some(&(_, to)) = replacements.iter().find(|(from, _)| *from == c)
            {
                node.expr = Expr::Def(to);
            }
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        out
    }

    /// The definitions reachable from `roots`: through uses, `LET`s and
    /// operator arguments, but not into the TLA+ bodies of Java overrides,
    /// which are never evaluated. Indexed by [`DefId`].
    #[must_use]
    pub fn reachable_defs(&self, roots: &[DefId]) -> Vec<bool> {
        let mut seen = vec![false; self.defs.len()];
        let mut work: Vec<DefId> = roots.to_vec();
        while let Some(d) = work.pop() {
            let Some(s) = seen.get_mut(d.index()) else {
                continue;
            };
            if *s {
                continue;
            }
            *s = true;
            let def = self.def(d);
            if def.std.is_some() {
                continue;
            }
            let mut exprs = vec![def.body];
            while let Some(e) = exprs.pop() {
                let node = self.node(e);
                if let Expr::Def(x) = &node.expr {
                    work.push(*x);
                }
                if let Expr::Let { defs, .. } = &node.expr {
                    work.extend(defs.iter().copied());
                }
                for r in node.expr.op_refs() {
                    if let OpRef::Def(x) = r {
                        work.push(*x);
                    }
                }
                node.expr.for_each_child(|child| exprs.push(child));
            }
        }
        seen
    }

    /// Points every use of `d` at a new definition of the same name, and
    /// returns it. A configuration entry on the uses of `d` is bound to the
    /// new one, so that `d` itself keeps its body for an `H <- d`, which TLC
    /// gives that body. The new definition must be replaced: its own body is
    /// never to be evaluated.
    pub fn split_uses(&mut self, d: DefId) -> DefId {
        #[allow(clippy::cast_possible_truncation, reason = "dense ids")]
        let uses = DefId(self.defs.len() as u32);
        for node in &mut self.exprs {
            if let Expr::Def(x) = &mut node.expr
                && *x == d
            {
                *x = uses;
            }
            for op in node.expr.op_refs_mut() {
                if *op == OpRef::Def(d) {
                    *op = OpRef::Def(uses);
                }
            }
        }
        let mut copy = self.def(d).clone();
        let mut placeholder = self.node(copy.body).clone();
        placeholder.expr = Expr::Bool(false);
        #[allow(clippy::cast_possible_truncation, reason = "dense ids")]
        let body = ExprId(self.exprs.len() as u32);
        self.exprs.push(placeholder);
        let sema = self.sema_nodes.get(copy.body.index()).copied();
        self.sema_nodes.extend(sema);
        copy.body = body;
        copy.recursive = false;
        self.defs.push(copy);
        uses
    }

    /// [`Ir::split_uses`] for a Java-implemented definition whose uses have a
    /// module-scoped substitution: every copy's uses name the new, ordinary
    /// definition, and `d` and its operator keep the built-in meaning, which
    /// is what TLC gives an `H <- d`.
    pub fn split_std_target(&mut self, d: DefId) -> Option<DefId> {
        let op = self.defs.get(d.index())?.std?;
        let uses = self.split_uses(d);
        for node in &mut self.exprs {
            let mut applied = false;
            for (slot, named) in (0u32..).zip(node.expr.op_refs_mut()) {
                if *named == OpRef::Std(op) {
                    *named = OpRef::Def(uses);
                    applied |= slot == 0;
                }
            }
            if applied && let Expr::Apply { args, .. } = &mut node.expr {
                for arg in args.iter_mut() {
                    if let Arg::Expr { pass, .. } = arg {
                        *pass = Pass::Lazy;
                    }
                }
            }
        }
        self.defs.get_mut(uses.index())?.std = None;
        Some(uses)
    }

    /// For each expression, the definition whose frame it is evaluated in
    /// (the innermost one, for nodes inside `LET` operators and `LAMBDA`s).
    /// Indexed by [`ExprId`]; `None` for a node no definition reaches.
    #[must_use]
    pub fn expr_frames(&self) -> Vec<Option<DefId>> {
        let mut out = vec![None; self.exprs.len()];
        analysis::walk_frames(self, |e, stack| {
            if let Some(o) = out.get_mut(e.index()) {
                *o = stack.last().copied();
            }
        });
        out
    }

    /// For each expression, the zero-arity `LET` definition that it reads.
    /// Indexed by [`ExprId`]; `None` for every other expression.
    #[must_use]
    pub fn let_reads(&self) -> Vec<Option<DefId>> {
        let read = |kind| match kind {
            Some(analysis::LocalKind::Let(d)) => Some(d),
            _ => None,
        };
        analysis::local_kinds(self).into_iter().map(read).collect()
    }

    /// The names of the frames around `expr` that it reads or applies, with
    /// [`LocalRef::up`] counted from the frame `expr` is evaluated in, whose
    /// definition is `def`. A `LET` value defined in `expr` is left out.
    /// `None` when `expr` applies a `LET` operator defined around it, whose
    /// body may read more names.
    #[must_use]
    pub fn outer_names(&self, def: DefId, expr: ExprId) -> Option<Vec<LocalRef>> {
        let mut names = Vec::new();
        let mut inside = Vec::new();
        let mut operators = Vec::new();
        analysis::walk_from(self, def, expr, |e, stack| {
            let Some(node) = self.exprs.get(e.index()) else {
                return;
            };
            if let Expr::Let { defs, .. } = &node.expr {
                inside.extend_from_slice(defs);
            }
            let mut name = |r: &LocalRef| {
                if let Some(up) = (r.up as usize + 1).checked_sub(stack.len()) {
                    #[allow(clippy::cast_possible_truncation, reason = "at most `r.up`")]
                    let up = up as u32;
                    names.push(LocalRef { up, slot: r.slot });
                }
            };
            match &node.expr {
                Expr::Local(r) => name(r),
                Expr::Def(d) => operators.push(*d),
                _ => {}
            }
            for op in node.expr.op_refs() {
                match op {
                    OpRef::Param(r) => name(r),
                    OpRef::Def(d) => operators.push(*d),
                    _ => {}
                }
            }
        });
        let around = operators.iter().any(|d| {
            !inside.contains(d)
                && self
                    .defs
                    .get(d.index())
                    .is_none_or(|def| matches!(def.scope, DefScope::Local { .. }))
        });
        if around {
            return None;
        }
        let mut frames = vec![Some(def)];
        names.retain(|r| {
            while frames.len() <= r.up as usize {
                let parent = frames.last().copied().flatten().and_then(|d| {
                    match self.defs.get(d.index())?.scope {
                        DefScope::Local { parent } | DefScope::Inline { parent } => Some(parent),
                        DefScope::TopLevel | DefScope::LetValue { .. } => None,
                    }
                });
                frames.push(parent);
            }
            let slot = frames
                .get(r.up as usize)
                .copied()
                .flatten()
                .and_then(|d| self.defs.get(d.index())?.frame.get(r.slot.index()));
            !matches!(slot, Some(SlotInfo { kind: SlotKind::LetValue(d), .. }) if inside.contains(d))
        });
        Some(names)
    }

    /// A deterministic, human-readable dump of the whole IR, for debugging
    /// and snapshot tests.
    #[must_use]
    pub fn pretty(&self) -> String {
        pretty::print(self)
    }
}
