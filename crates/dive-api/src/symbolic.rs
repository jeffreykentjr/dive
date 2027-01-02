//! The input document of the symbolic safety engine.
//!
//! [`SymbolicInput`] is one bound finite safety question: the lowered
//! specification, the values of its constants, and the expressions the
//! configuration names as `INIT`, `NEXT`, `INVARIANT` and `CONSTRAINT`.
//! [`export`] builds it from an analyzed specification and the text of a
//! model configuration; [`export_file`] reads both from disk.
//!
//! The JSON form (`serde`) is the interchange format the symbolic worker
//! reads. It is private to one checkout: build the worker and the exporter
//! from the same source. Object keys are written in sorted order.
//! Use [`check`] for file-backed checks and [`check_input`] for an exported
//! document. Public result rows identify their wire format in `format`.
//! The symbolic formats guide describes report and stored proof compatibility.
//!
//! Anything the symbolic engine does not model is refused with an
//! [`ExportError`] naming it; no partial document is produced.
//!
//! # Example
//!
//! ```
//! use dive_api::symbolic::{self, InputFormat, Profile, SymbolicInput};
//!
//! let analysis = dive_api::dive_sema::analyze_source(
//!     "Flag.tla",
//!     "---- MODULE Flag ----\n\
//!      VARIABLE on\n\
//!      Init == on = FALSE\n\
//!      Next == on' = ~on\n\
//!      TypeOK == on \\in BOOLEAN\n\
//!      ====\n",
//!     &dive_api::dive_sema::Options::default(),
//! );
//! let input = symbolic::export(
//!     &analysis,
//!     "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
//!     InputFormat::Safety,
//!     Profile::Default,
//! )?;
//! assert_eq!(input.invariants[0].name, "TypeOK");
//! assert!(input.check_deadlock);
//!
//! let json = serde_json::to_string(&input)?;
//! let read: SymbolicInput = serde_json::from_str(&json)?;
//! assert_eq!(read, input);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

mod action;
pub use action::test_action;
mod admission;
pub(in crate::symbolic) use admission::VIEW_OBLIGATION;
use admission::check_features;
use admission::safety_only;
use admission::{bind_viewing, check_config, check_substitutions, view_obligation};

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use dive_eval::ConstBinding;

pub use dive_ir::{ConstId, DeclId, DefId, ExprId, Ir};
pub use dive_symbolic::formats::{PATH_REPORT, SMT_REPORT, TERMINAL_REPORT};
use dive_symbolic::input::sorted_ir;
pub use dive_symbolic::input::{
    Constant, InputFormat, NamedExpr, Profile, SymbolicInput, Symmetry,
};
pub use dive_symbolic::{Json, Row};

/// The SHA-256 of this crate's symbolic sources, `src/symbolic.rs` and
/// `src/symbolic/`, computed by its build script (ADR 0175). [`IMPLEMENTATION`]
/// combines it with the other covered crates' digests.
pub const SOURCE_DIGEST: &str = env!("DIVE_SOURCE_DIGEST");

/// The implementation identity every receipt, seal and obligation cache of
/// this build is bound to: the crate version and the
/// [`combined`](dive_symbolic::formats::combined) digest of
/// [`formats::IMPLEMENTATION`](dive_symbolic::formats::IMPLEMENTATION) (the
/// decision diagrams, the IR and the symbolic engine) and the evaluator,
/// model, value, trace and `dive-api` symbolic sources (ADR 0175). The proof key
/// is bound to it ([`dive_symbolic::seal::bound_key`]) before any use, so an
/// artifact a build with other sources signed does not authenticate and its
/// obligations are discharged again.
pub static IMPLEMENTATION: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    format!(
        "dive-api {} sources {}",
        env!("CARGO_PKG_VERSION"),
        dive_symbolic::formats::combined(&[
            (
                "dive-symbolic",
                dive_symbolic::formats::IMPLEMENTATION.as_str()
            ),
            ("dive-eval", dive_eval::SOURCE_DIGEST),
            ("dive-model", dive_model::SOURCE_DIGEST),
            ("dive-value", dive_value::SOURCE_DIGEST),
            ("dive-trace", dive_trace::SOURCE_DIGEST),
            ("dive-api", SOURCE_DIGEST),
        ])
    )
});

mod budget;
mod check;
mod constants;
mod core_search;
mod exit;
mod family;
mod files;
pub mod finite;
mod fold;
mod guidance;
mod human;
mod initial;
mod keyfile;
mod obligations;
mod request;
mod run_dir;
mod select;
mod startup;
mod strategy;
mod temporal;
mod unknowns;
pub(crate) use unknowns::names_step;
mod usage;
mod validate;

pub use check::{check, check_input, check_with_progress};
pub use exit::ExitStatus;
pub use guidance::Guidance;
pub use human::render_human;
pub use obligations::source_obligations;
#[doc(hidden)]
pub use obligations::{NamedInduction, named_induction};
pub use request::{
    Ablation, Budget, CheckOptions, CheckRequest, Mode, ObligationRequest, Outcome, PathReceipt,
    ProofKey, Replay, Revision, SelectError, Status, Strategy, UsageError,
};
pub use select::{Selection, select};
pub use usage::{Flags, StrategyKind, int_like, parse_int, usage};
pub use validate::validate_trace;

/// What the engine of this build can do, for a caller that must agree with it
/// on a feature before using it.
///
/// ```
/// assert!(dive_api::symbolic::capabilities().contains(&"named-predicate-repair-v1"));
/// ```
#[must_use]
pub fn capabilities() -> &'static [&'static str] {
    dive_symbolic::formats::CAPABILITIES
}

/// Why no document or report was produced.
///
/// `Display` prints the same text for every class: the message the exporter
/// prints.
///
/// ```
/// use dive_api::symbolic::{self, ExportError, InputFormat, Profile};
///
/// let analysis = dive_api::dive_sema::analyze_source(
///     "Flag.tla",
///     "---- MODULE Flag ----\nVARIABLE on\nInit == on = FALSE\nNext == on' = ~on\n====\n",
///     &dive_api::dive_sema::Options::default(),
/// );
/// let refused = symbolic::export(&analysis, "INIT Init\nNEXT Next\nPOSTCONDITION Next\n", InputFormat::Safety, Profile::Default);
/// let Err(ExportError::Unsupported { feature }) = refused else {
///     return Err("expected a named refusal".into());
/// };
/// assert_eq!(feature, "symbolic checking admits safety invariants and deadlock only");
///
/// let rejected = symbolic::export(&analysis, "INIT Missing\nNEXT Next\n", InputFormat::Safety, Profile::Default);
/// assert!(matches!(rejected, Err(ExportError::Rejected { .. })));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum ExportError {
    /// A file could not be read.
    Io {
        /// The file.
        path: PathBuf,
        /// The system's error text.
        message: String,
    },
    /// The specification or configuration has errors, or the model cannot
    /// be bound.
    Rejected {
        /// What is wrong.
        message: String,
    },
    /// The model is valid but uses something the symbolic engine does not
    /// model. Nothing was approximated.
    Unsupported {
        /// The feature, as the exporter names it.
        feature: String,
    },
    /// A supplied finite predicate is malformed: not the expected JSON
    /// shape, the wrong width, an unreadable value, or duplicate or
    /// inadmissible rows.
    Candidate {
        /// What is wrong.
        message: String,
    },
    /// The finite check did not establish its claim: the predicate is not
    /// closed or misses an initial state, or evaluation raised an error.
    Failed {
        /// What failed.
        message: String,
    },
    /// A state of the finite check makes a target invariant false or
    /// deadlocks.
    Violated {
        /// The invariant or the deadlock, and where.
        message: String,
    },
    /// TLC ends the check in the temporal properties, before it evaluates an
    /// `ASSUME` or an initial state: one is a tautology, or in the TLC
    /// profile a formula it cannot handle.
    Startup {
        /// TLC's error code.
        code: u32,
        /// The name of that code.
        name: &'static str,
        /// TLC's message.
        message: String,
    },
    /// A size limit of finite induction was reached.
    Limit {
        /// The limit.
        message: String,
    },
    /// An internal invariant did not hold. This is a bug in dive.
    Internal {
        /// What did not hold.
        message: String,
    },
}

impl ExportError {
    /// The reason, as the exporter prints it.
    ///
    /// ```
    /// use dive_api::symbolic::ExportError;
    ///
    /// let error = ExportError::Unsupported { feature: "VIEW".into() };
    /// assert_eq!(error.message(), "VIEW");
    /// assert_eq!(error.to_string(), "VIEW");
    /// ```
    #[must_use]
    pub fn message(&self) -> &str {
        match self {
            Self::Unsupported { feature: message }
            | Self::Io { message, .. }
            | Self::Rejected { message }
            | Self::Candidate { message }
            | Self::Failed { message }
            | Self::Violated { message }
            | Self::Startup { message, .. }
            | Self::Limit { message }
            | Self::Internal { message } => message,
        }
    }

    /// The same class of error with `prefix` before its message.
    fn prefixed(mut self, prefix: &str) -> Self {
        match &mut self {
            Self::Unsupported { feature: message }
            | Self::Io { message, .. }
            | Self::Rejected { message }
            | Self::Candidate { message }
            | Self::Failed { message }
            | Self::Violated { message }
            | Self::Startup { message, .. }
            | Self::Limit { message }
            | Self::Internal { message } => message.insert_str(0, prefix),
        }
        self
    }
}

impl std::fmt::Display for ExportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.message())
    }
}

impl std::error::Error for ExportError {}

fn io(path: &Path, error: &std::io::Error) -> ExportError {
    ExportError::Io {
        path: path.to_path_buf(),
        message: error.to_string(),
    }
}

fn rejected(message: impl Into<String>) -> ExportError {
    ExportError::Rejected {
        message: message.into(),
    }
}

fn unsupported(feature: impl Into<String>) -> ExportError {
    ExportError::Unsupported {
        feature: feature.into(),
    }
}

fn candidate(message: impl Into<String>) -> ExportError {
    ExportError::Candidate {
        message: message.into(),
    }
}

fn failed(message: impl Into<String>) -> ExportError {
    ExportError::Failed {
        message: message.into(),
    }
}

fn limit(message: impl Into<String>) -> ExportError {
    ExportError::Limit {
        message: message.into(),
    }
}

fn internal(message: impl Into<String>) -> ExportError {
    ExportError::Internal {
        message: message.into(),
    }
}

/// Whether evaluating `root` in `ir` can reach an instance substitution or
/// a substituted declaration: through its subexpressions, the definitions
/// it uses and their bodies.
fn reaches_substitution(m: &dive_model::Model, ir: &Ir, root: ExprId) -> bool {
    use dive_ir::{Expr, OpRef};
    let mut seen = vec![false; ir.defs().len()];
    let mut exprs = vec![root];
    while let Some(e) = exprs.pop() {
        let node = ir.expr(e);
        if matches!(node, Expr::Subst { .. } | Expr::SubstRef { .. }) {
            return true;
        }
        let mut defs = Vec::new();
        match node {
            Expr::Def(d) => defs.push(*d),
            Expr::Let { defs: local, .. } => defs.extend(local.iter().copied()),
            _ => {}
        }
        for r in node.op_refs() {
            match r {
                OpRef::Subst(_) => return true,
                OpRef::Def(d) => defs.push(*d),
                _ => {}
            }
        }
        for d in defs {
            if let Some(hit) = seen.get_mut(d.index())
                && !*hit
            {
                *hit = true;
                // As in specialization, neither a Java override nor a
                // configured value evaluates the original definition.
                let def = ir.def(d);
                if def.std.is_none() && !(def.params.is_empty() && m.evaluator.is_value_override(d))
                {
                    exprs.push(def.body);
                }
            }
        }
        node.for_each_child(|child| exprs.push(child));
    }
    false
}

/// The expressions of `named` in the exported specification.
fn predicates(
    m: &dive_model::Model,
    exported: &Exported,
    named: &[dive_model::Named],
) -> Result<Vec<ExprId>, ExportError> {
    named.iter().map(|p| role(m, exported, &p.pred)).collect()
}

/// The specification the engines read, and what each role's expression is
/// written as in it.
struct Exported {
    /// The specification with its renamings resolved
    /// ([`Ir::with_renamings_resolved`]) and the instances the roles reach
    /// specialized ([`Ir::with_instances_specialized`]).
    ir: Arc<Ir>,
    /// Each role's expression, by its expression in the model's IR.
    written: std::collections::HashMap<ExprId, ExprId>,
    /// Why the instances were left in place, if they were.
    unspecialized: Option<dive_ir::Unspecialized>,
    /// The parts of `Init`, as the roles they are read as.
    init: Vec<dive_model::Pred>,
    /// The next-state relation, likewise.
    next: Option<dive_model::Pred>,
}

/// The parts of the behavior and of the configured properties, each with the
/// instance substitution it was found under written around it.
struct Refined {
    ir: Ir,
    init: Vec<dive_model::Pred>,
    next: Option<dive_model::Pred>,
    invariants: Vec<dive_model::Named>,
    inits: Vec<dive_model::Named>,
    actions: Vec<dive_model::Named>,
    mixed: temporal::Mixed,
}

/// TLC takes a behavior or a property `Spec` of an instance apart and reads
/// each part under the instance's substitution, and under those of the
/// instances around it.
fn refined(m: &dive_model::Model, specification: Option<&str>) -> Result<Refined, ExportError> {
    let mut ir = (*m.ir).clone();
    let implied_inits = initial::parts(m, &mut ir, &m.implied_inits)?;
    let mut around = |pred: &mut dive_model::Pred, what: &str| {
        let named = m.evaluator.scope_instances(&pred.scope);
        let inside = pred.scope.has_substitutions();
        if inside && named.is_none() && pred.location == pred.expr {
            // Read outside its instance, a name could be the root's own.
            if reaches_substitution(m, &ir, pred.expr) {
                return Err(unsupported("unsupported captured role"));
            }
        } else if inside || pred.location != pred.expr {
            // Without instances the scope names, `location` must reach the
            // expression directly.
            let direct = named.is_none();
            for instance in named.unwrap_or(vec![pred.location]).into_iter().rev() {
                let (next, expr) = if direct {
                    ir.with_substitution(instance, pred.expr)
                } else {
                    ir.under_substitution(instance, pred.expr)
                }
                .ok_or_else(|| unsupported(format!("{what} found under nested instances")))?;
                ir = next;
                pred.expr = expr;
            }
        }
        Ok::<_, ExportError>(())
    };
    let mut init: Vec<_> = m.init.iter().map(|init| init.pred.clone()).collect();
    for pred in &mut init {
        around(pred, "an initial predicate")?;
    }
    let mut next = m.next.clone();
    if let Some(pred) = &mut next {
        around(pred, "a next-state relation")?;
    }
    let mut wrap = |roles: &[dive_model::Named]| {
        let mut out = roles.to_vec();
        for role in &mut out {
            around(&mut role.pred, "a property")?;
        }
        Ok::<_, ExportError>(out)
    };
    // `[]P` of a property is one of them.
    let invariants = wrap(&m.invariants)?;
    let inits = wrap(&implied_inits)?;
    let actions = wrap(&m.implied_actions)?;
    let mixed = temporal::mixed(m, specification, &mut ir)?;
    Ok(Refined {
        ir,
        init,
        next,
        invariants,
        inits,
        actions,
        mixed,
    })
}

/// The expression of a role, evaluated in the exported specification.
fn role(
    m: &dive_model::Model,
    exported: &Exported,
    p: &dive_model::Pred,
) -> Result<ExprId, ExportError> {
    let def = m.ir.def(p.scope.def());
    let expr = exported.written.get(&p.expr).copied().unwrap_or(p.expr);
    // A role found under an instance keeps its substitutions in its scope.
    // They cannot change its value once nothing it evaluates reads one.
    if !def.params.is_empty() || reaches_substitution(m, &exported.ir, expr) {
        if let Some(why) = &exported.unspecialized
            && def.params.is_empty()
        {
            return Err(unsupported(why.to_string()));
        }
        return Err(unsupported("unsupported captured role"));
    }
    for i in 0..def.frame.len() {
        let slot = dive_ir::Slot(u32::try_from(i).map_err(|e| internal(e.to_string()))?);
        let view = m
            .evaluator
            .scope_slot(&p.scope, dive_ir::LocalRef { up: 0, slot });
        if !matches!(view, dive_eval::SlotView::Unset) {
            return Err(unsupported("unsupported bound role slot"));
        }
    }
    Ok(expr)
}

fn named(
    m: &dive_model::Model,
    exported: &Exported,
    roles: &[dive_model::Named],
) -> Result<Vec<NamedExpr>, ExportError> {
    roles
        .iter()
        .map(|x| {
            Ok(NamedExpr {
                name: x.name.clone(),
                expr: role(m, exported, &x.pred)?,
            })
        })
        .collect()
}

/// The effects of a definition that need not have one value for a whole run.
const NOT_FIXED: dive_ir::Effects = dive_ir::Effects::IMPURE
    .union(dive_ir::Effects::LIVE_TLCGET)
    .union(dive_ir::Effects::READS_LEVEL);

/// The constant operators the configuration replaces by a definition
/// (`Op <- D`), each with that definition, where the engines can apply `D`
/// wherever `Op` is applied: `D` is a top-level pure definition of a module
/// that is not instantiated, with `Op`'s number of parameters. One that reads
/// a variable also has to be [`applied_at`] its own level.
fn operator_constants(
    m: &dive_model::Model,
    cfg: &dive_config::ModelConfig,
) -> Vec<(ConstId, DefId)> {
    let replaced = |decl: &DeclId| {
        let declared = m.ir.decl(*decl);
        let id = declared.constant?;
        if declared.arity == 0 || declared.substituted {
            return None;
        }
        let Some(ConstBinding::Def(target)) = m.evaluator.constant_binding(id) else {
            return None;
        };
        let target = m.evaluator.redirected(target);
        let def = m.ir.def(target);
        let applies = u32::try_from(def.params.len()) == Ok(declared.arity)
            && def.params.iter().all(|param| param.arity == 0)
            && def.scope == dive_ir::DefScope::TopLevel
            && def.std.is_none()
            && (def.level == dive_ir::Level::Constant || applied_at(m, cfg, id, def.level))
            && !def.effects.intersects(NOT_FIXED)
            && !m.ir.module(def.module).instantiated;
        applies.then_some((id, target))
    };
    m.ir.consts().iter().filter_map(replaced).collect()
}

/// The bodies of the definitions the configuration names for the run. `None`
/// when one of the names is no definition of the root module.
fn configured_bodies(ir: &Ir, cfg: &dive_config::ModelConfig) -> Option<Vec<ExprId>> {
    let single = [
        &cfg.init,
        &cfg.next,
        &cfg.specification,
        &cfg.view,
        &cfg.symmetry,
        &cfg.alias,
        &cfg.periodic,
        &cfg.rl_reward,
    ];
    let several = [
        &cfg.invariants,
        &cfg.properties,
        &cfg.constraints,
        &cfg.action_constraints,
        &cfg.postconditions,
        &cfg.possible,
    ];
    (single.into_iter().flatten())
        .chain(several.into_iter().flatten())
        .map(|name| Some(ir.def(ir.root_def(&name.text)?).body))
        .collect()
}

/// Whether a definition of `level` can take the place of the constant
/// operator `constant`. The level checker took the operator for a constant,
/// so each application must have that level by its arguments: a formula that
/// counts as a constant is evaluated once for a whole run. An `ENABLED`, a
/// fairness condition or a `\cdot` has unknowns of its own, which `unknowns`
/// does not judge for a variable read this way, so there must be none. Only
/// what the run reads counts. An `ASSUME` is evaluated in the source.
fn applied_at(
    m: &dive_model::Model,
    cfg: &dive_config::ModelConfig,
    constant: ConstId,
    level: dive_ir::Level,
) -> bool {
    use dive_ir::{Arg, Expr, OpRef};
    let ir = &m.ir;
    let Some(roots) = configured_bodies(ir, cfg).filter(|_| level <= dive_ir::Level::Action) else {
        return false;
    };
    // An instance can hand the operator on under a name of its own. Any
    // other way to pass it on is not followed.
    let mut bound: std::collections::HashSet<DeclId> = std::collections::HashSet::new();
    let ours = |op: &OpRef, bound: &std::collections::HashSet<DeclId>| match op {
        OpRef::Const(c) => *c == constant,
        OpRef::Subst(decl) => bound.contains(decl),
        _ => false,
    };
    loop {
        let before = bound.len();
        for node in ir.nodes() {
            if let Expr::Subst { bindings, .. } = &node.expr {
                for binding in bindings {
                    if matches!(&binding.value, Arg::Op { op, .. } if ours(op, &bound)) {
                        bound.insert(binding.decl);
                    }
                }
            }
        }
        if bound.len() == before {
            break;
        }
    }
    walk(m, roots).exprs.into_iter().all(|e| {
        let node = ir.node(e);
        match &node.expr {
            Expr::Enabled(_) | Expr::Wf { .. } | Expr::Sf { .. } | Expr::Cdot(..) => false,
            Expr::Apply { callee, args } => {
                let passed = |arg: &Arg| matches!(arg, Arg::Op { op, .. } if ours(op, &bound));
                !args.iter().any(passed) && (!ours(callee, &bound) || node.level >= level)
            }
            _ => true,
        }
    })
}

fn constants(
    m: &dive_model::Model,
    operators: &[(ConstId, DefId)],
    orbits: bool,
) -> Result<Vec<Constant>, ExportError> {
    // A constant of an instantiated module that every instance renames is
    // no longer read; it is written with the value of its target.
    let renamed = m.ir.renamed_constants();
    // One every instance substitutes by a closed expression is read as that
    // expression and never as itself, so any value leaves the meaning
    // unchanged; the empty set stands in for one, such as `Int`, that has
    // no finite form.
    let inlined = m.ir.inlined_constants();
    // A constant that only an instantiated module declares is read through
    // what each instance binds it to, which is written out in its place.
    let declared: std::collections::HashSet<_> =
        m.ir.module(m.ir.root())
            .context
            .iter()
            .filter_map(|(_, symbol)| match symbol {
                dive_ir::Symbol::Decl(decl) => Some(*decl),
                _ => None,
            })
            .collect();
    let mut constants = Vec::new();
    for &decl in m.ir.consts() {
        let c = m.ir.decl(decl);
        let id = c.constant.ok_or_else(|| internal("constant"))?;
        // An operator the export writes out is no longer read.
        if operators.iter().any(|(replaced, _)| *replaced == id)
            || m.evaluator.constant_binding(id).is_none()
                && (inlined.contains(&id)
                    || !declared.contains(&decl) && !renamed.contains_key(&id))
        {
            constants.push(Constant::Value(serde_json::json!({ "set": [] })));
            continue;
        }
        let binding = m.evaluator.constant_binding(id).or_else(|| {
            renamed
                .get(&id)
                .and_then(|target| m.evaluator.constant_binding(*target))
        });
        constants.push(match binding {
            Some(ConstBinding::Value(v)) => Constant::Value(
                dive_trace::value_json::to_json(&v, m.evaluator.options().ctx)
                    .map_err(unsupported)?,
            ),
            Some(ConstBinding::Def(target)) => Constant::Value(substituted(m, &c.name, target)?),
            None if orbits => Constant::Unbound {
                unbound: c.name.clone(),
            },
            _ => {
                return Err(unsupported(format!(
                    "unsupported constant binding {}",
                    c.name
                )));
            }
        });
    }
    Ok(constants)
}

/// The value of a constant the configuration replaces by a definition
/// (`C <- D`): the value of `D` (after any `D <- E` redirect), evaluated by
/// Core's evaluator.
///
/// Exact only when that value is one fixed value: `D` is an ordinary
/// zero-arity top-level definition of a module that is not instantiated,
/// it is constant-level, pure and does not read `TLCGet("level")`, and so
/// is every definition it reads, also through what the configuration binds a
/// constant or a definition to. Anything else is refused by name,
/// as are a `D` the configuration also assigns a value, an evaluation
/// error and output.
///
/// `m` is bound in the document's profile, so `D` takes the value Core gives
/// it in that profile: TLC's value order and 32-bit integer range under
/// `--compat=tlc`, dive's canonical order and range otherwise.
fn substituted(
    m: &dive_model::Model,
    name: &str,
    target: DefId,
) -> Result<serde_json::Value, ExportError> {
    let ir = &m.ir;
    let fixed = |id: DefId| {
        let def = ir.def(m.evaluator.redirected(id));
        def.level == dive_ir::Level::Constant && !def.effects.intersects(NOT_FIXED)
    };
    let id = m.evaluator.redirected(target);
    let def = ir.def(id);
    let refuse = |why: &str| {
        unsupported(format!(
            "unsupported constant substitution {name} <- {}: {why}",
            def.name
        ))
    };
    if !def.params.is_empty()
        || def.scope != dive_ir::DefScope::TopLevel
        || !matches!(
            def.kind,
            dive_ir::DefKind::Operator | dive_ir::DefKind::Function
        )
        || def.std.is_some()
        || ir.module(def.module).instantiated
    {
        return Err(refuse("not a zero-arity top-level definition"));
    }
    if !fixed(id) {
        return Err(refuse("not a constant-level pure definition"));
    }
    // The binder gives `C` the value assigned to `D`, as TLC does, so a
    // definition binding to an assigned `D` is unexpected: refuse it.
    if m.evaluator.is_value_override(id) {
        return Err(refuse("the target is also assigned a value"));
    }
    if !configured_reads(m, def.body).into_iter().all(fixed) {
        return Err(refuse(
            "a configured binding it reads is not constant-level and pure",
        ));
    }
    let value = m
        .evaluator
        .eval_def(id, &dive_eval::St::constant())
        .map_err(|e| refuse(&format!("evaluation error: {e}")))?;
    if !m.evaluator.take_output().is_empty() || m.evaluator.external_input_refusal().is_some() {
        return Err(refuse("evaluation produced output or read external input"));
    }
    dive_trace::value_json::to_json(&value, m.evaluator.options().ctx).map_err(unsupported)
}

/// The definitions the configuration puts in place of a constant or another
/// definition that evaluating `root` can read.
fn configured_reads(m: &dive_model::Model, root: ExprId) -> Vec<DefId> {
    walk(m, vec![root]).configured
}

/// What evaluating some expressions can read.
struct Walk {
    /// Every expression, in the definitions it uses too.
    exprs: Vec<ExprId>,
    /// See [`configured_reads`].
    configured: Vec<DefId>,
}

/// Reads on from `exprs` through each definition, with what the
/// configuration puts in its place.
fn walk(m: &dive_model::Model, mut exprs: Vec<ExprId>) -> Walk {
    use dive_ir::{Expr, OpRef};
    let ir = &m.ir;
    let mut configured = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut read = Vec::new();
    while let Some(e) = exprs.pop() {
        read.push(e);
        let node = ir.expr(e);
        let mut defs = Vec::new();
        let mut consts = Vec::new();
        // A substituted name can also be read as the root module's own.
        let mut declared = |decl: DeclId| consts.extend(ir.decl(decl).constant);
        match node {
            Expr::Def(d) => defs.push(*d),
            Expr::Let { defs: local, .. } => defs.extend(local.iter().copied()),
            Expr::SubstRef { decl, .. } => declared(*decl),
            _ => {}
        }
        for reference in node.op_refs() {
            match reference {
                OpRef::Def(d) => defs.push(*d),
                OpRef::Subst(decl) => declared(*decl),
                // A replaced standard operator is read by its own name.
                OpRef::Std(op) => defs.extend(
                    (0_u32..)
                        .zip(ir.defs())
                        .filter(|(_, def)| def.std == Some(*op))
                        .map(|(i, _)| DefId(i)),
                ),
                _ => {}
            }
        }
        if let Expr::Const(c) = node {
            consts.push(*c);
        }
        for reference in node.op_refs() {
            if let OpRef::Const(c) = reference {
                consts.push(*c);
            }
        }
        for c in consts {
            if let Some(ConstBinding::Def(d)) = m.evaluator.constant_binding(c) {
                configured.push(d);
                defs.push(d);
            }
        }
        for d in defs {
            let target = m.evaluator.redirected(d);
            if target != d {
                configured.push(d);
            }
            if seen.insert(target) && ir.def(target).std.is_none() {
                exprs.push(ir.def(target).body);
            }
        }
        node.for_each_child(|child| exprs.push(child));
    }
    Walk {
        exprs: read,
        configured,
    }
}

/// Boolean definitions the symbolic engines must read as a single test.
/// Besides configured operators with parameters, this includes a guard
/// SANY levels as state because of an operator argument, but which the
/// binder evaluated at start-up. If it needed the state, precomputation
/// failed and the action walk must still enumerate its witnesses.
fn bound_booleans(m: &dive_model::Model) -> Vec<(DefId, bool)> {
    (0..m.ir.defs().len())
        .filter_map(|i| u32::try_from(i).ok().map(DefId))
        .filter_map(|id| {
            let def = m.ir.def(id);
            let value = if !def.params.is_empty() {
                m.evaluator.value_override(id)?
            } else if def.level == dive_ir::Level::State
                && !m.evaluator.is_value_override(id)
                && m.evaluator.redirected(id) == id
            {
                m.evaluator.precomputed(id)?
            } else {
                return None;
            };
            match value {
                dive_value::Value::Bool(value) => Some((id, value)),
                _ => None,
            }
        })
        .collect()
}

fn value_overrides(
    m: &dive_model::Model,
) -> Result<BTreeMap<DefId, serde_json::Value>, ExportError> {
    let ctx = m.evaluator.options().ctx;
    let mut overrides = BTreeMap::new();
    for (i, _) in m.ir.defs().iter().enumerate() {
        let id = DefId(u32::try_from(i).map_err(|e| internal(e.to_string()))?);
        // `Op <- FALSE` for an operator with parameters is written into the
        // specification instead ([`bound_booleans`]).
        if let Some(v) = m.evaluator.value_override(id)
            && m.ir.def(id).params.is_empty()
        {
            overrides.insert(
                id,
                dive_trace::value_json::to_json(&v, ctx).map_err(unsupported)?,
            );
        }
    }
    Ok(overrides)
}

/// How `profile` reads a cfg file and binds a model.
fn profile_options(profile: Profile) -> (dive_config::Options, dive_model::BindOptions) {
    match profile {
        Profile::Tlc => (dive_config::Options::tlc(), dive_model::BindOptions::tlc()),
        Profile::Default => (
            dive_config::Options::dive(),
            dive_model::BindOptions::dive(),
        ),
    }
}

/// Binding can compute an entire function without reading a state variable
/// passed through an operator argument. Keep its indices and values intact
/// and let the action walk know when a lookup returns a single value.
fn mark_precomputed_functions(m: &dive_model::Model, resolved: &mut Ir) {
    for id in (0..m.ir.defs().len()).filter_map(|i| u32::try_from(i).ok().map(DefId)) {
        let def = m.ir.def(id);
        if def.level == dive_ir::Level::State
            && matches!(
                m.ir.expr(def.body),
                dive_ir::Expr::FcnCons { .. } | dive_ir::Expr::Record(_)
            )
            && def.params.is_empty()
            && !m.evaluator.is_value_override(id)
            && m.evaluator.redirected(id) == id
            && matches!(m.evaluator.precomputed(id), Some(dive_value::Value::Fcn(_)))
        {
            resolved.mark_precomputed_function(id);
        }
    }
}

/// The parts of `Init` and the next-state relation, each with the instance it
/// was found under where `resolved` still has that substitution.
///
/// The engines look for the next-state relation in the `SPECIFICATION`, so it
/// keeps its place there when the substitution was a plain renaming.
fn behavior(
    m: &dive_model::Model,
    refined: &Refined,
    resolved: &Ir,
) -> (Vec<dive_model::Pred>, Option<dive_model::Pred>) {
    let part = |bare: &dive_model::Pred, wrapped: &dive_model::Pred| {
        if matches!(resolved.expr(wrapped.expr), dive_ir::Expr::Subst { .. }) {
            wrapped.clone()
        } else {
            bare.clone()
        }
    };
    let bare = m.init.iter().map(|init| &init.pred);
    let init = bare.zip(&refined.init).map(|(b, w)| part(b, w)).collect();
    let next = m.next.as_ref().zip(refined.next.as_ref());
    (init, next.map(|(b, w)| part(b, w)))
}

/// Every expression a role reads.
fn roots(
    m: &dive_model::Model,
    refined: &Refined,
    init: &[dive_model::Pred],
    next: Option<&dive_model::Pred>,
) -> Vec<ExprId> {
    let mut roots: Vec<_> = init.iter().map(|p| p.expr).collect();
    roots.extend(next.iter().map(|p| p.expr));
    roots.extend(refined.invariants.iter().map(|x| x.pred.expr));
    roots.extend(m.constraints.iter().map(|p| p.pred.expr));
    roots.extend(m.action_constraints.iter().map(|p| p.pred.expr));
    roots.extend(refined.inits.iter().map(|x| x.pred.expr));
    roots.extend(refined.actions.iter().map(|x| x.pred.expr));
    roots.extend_from_slice(&refined.mixed.roots);
    roots
}

/// What an `ENABLED` of an instance asks of an action passed to it: TLC's
/// question in its own profile, TLA+'s otherwise.
fn unknowns(m: &dive_model::Model) -> dive_ir::Unknowns {
    if m.evaluator.options().is_tlc() {
        dive_ir::Unknowns::Written
    } else {
        dive_ir::Unknowns::Apart
    }
}

/// The specification the engines read: `ir` with its plain renamings
/// resolved, and each role with its instances of plain variables and
/// constants written out. `overrides` are the definitions the engines read
/// as values, and `operators` the replaced constant operators.
fn exported(
    ir: &Ir,
    refined: &Refined,
    m: &dive_model::Model,
    cfg: &dive_config::ModelConfig,
    operators: &[(ConstId, DefId)],
    overrides: Option<&BTreeMap<DefId, serde_json::Value>>,
) -> Exported {
    // `Op <- Other` defines `Op` as `Other` for every reader.
    let others: Vec<(DefId, DefId)> = (0..ir.defs().len())
        .filter_map(|i| u32::try_from(i).ok().map(DefId))
        .map(|id| (id, m.evaluator.redirected(id)))
        .filter(|(from, to)| from != to)
        .collect();
    // A use of a standard operator means the definition the root module
    // sees, so what the configuration says of that one comes first: it takes
    // the applications, and a module-scoped entry on a copy does not. A
    // value takes them only from such a competing entry.
    let root_standard = ir.module(ir.root()).context.iter().filter_map(|(name, s)| {
        let dive_ir::Symbol::Def(d) = *s else {
            return None;
        };
        let std = ir.def(d).std;
        let to = m.evaluator.redirected(d);
        let competing = || {
            use dive_config::ConstantEntry::{Assignment, Substitution};
            cfg.constants.iter().any(|entry| match entry {
                Assignment {
                    name: n, module, ..
                }
                | Substitution {
                    name: n, module, ..
                } => module.is_some() && n.text == *name,
            })
        };
        let configured = to != d || (m.evaluator.value_override(d).is_some() && competing());
        (!name.contains('!') && std.is_some() && configured).then_some((d, to))
    });
    let redirects: Vec<(DefId, DefId)> = root_standard.chain(others.iter().copied()).collect();
    let redirected = ir.with_redirects(&redirects);
    let redirected = redirected.as_ref().unwrap_or(ir);
    let replaced = redirected.with_boolean_bodies(&bound_booleans(m));
    let replaced = replaced.as_ref().unwrap_or(redirected);
    // TLC's lookup gives a replacement's definition itself, so an action
    // walks its body (#2271).
    let walkable = |id: DefId| {
        let def = replaced.def(id);
        def.params.is_empty()
            && def.std.is_none()
            && !def.recursive
            && def.scope == dive_ir::DefScope::TopLevel
            && def.level == dive_ir::Level::Constant
    };
    let constants: Vec<(ConstId, DefId)> =
        m.ir.consts()
            .iter()
            .filter_map(|&decl| {
                let declared = m.ir.decl(decl);
                let id = declared.constant?;
                let ConstBinding::Def(target) = m.evaluator.constant_binding(id)? else {
                    return None;
                };
                let target = m.evaluator.redirected(target);
                (declared.arity == 0 && walkable(target)).then_some((id, target))
            })
            .collect();
    let definitions: Vec<DefId> = others
        .iter()
        .map(|&(from, _)| from)
        .filter(|&from| walkable(from))
        .collect();
    let replaced = replaced
        .with_walked_replacements(&constants, &definitions)
        .with_constant_operators(operators);
    let mut resolved = replaced.with_renamings_resolved();
    mark_precomputed_functions(m, &mut resolved);
    let (init, next) = behavior(m, refined, &resolved);
    let roots = roots(m, refined, &init, next.as_ref());
    let fixed = overrides
        .map(|o| o.keys().copied().collect())
        .unwrap_or_default();
    // The engines find the next-state relation inside the `SPECIFICATION`
    // too, so its body is written out with the roles.
    let bodies: Vec<DefId> = cfg
        .specification
        .as_ref()
        .and_then(|name| resolved.root_def(&name.text))
        .into_iter()
        .collect();
    match resolved.with_instances_specialized(&roots, &bodies, &fixed, unknowns(m)) {
        Ok((specialized, written)) => Exported {
            ir: Arc::new(specialized),
            written: roots.into_iter().zip(written).collect(),
            unspecialized: None,
            init,
            next,
        },
        Err(why) => Exported {
            ir: Arc::new(resolved),
            written: std::collections::HashMap::new(),
            unspecialized: Some(why),
            init,
            next,
        },
    }
}

/// The specification with the one initial predicate the engines read: TLC
/// takes an initial state to satisfy every one the specification states, in
/// that order.
fn initial(m: &dive_model::Model, exported: &Exported) -> Result<(Arc<Ir>, ExprId), ExportError> {
    let inits = exported
        .init
        .iter()
        .map(|init| role(m, exported, init))
        .collect::<Result<Vec<_>, _>>()?;
    if let [one] = inits.as_slice() {
        return Ok((exported.ir.clone(), *one));
    }
    exported
        .ir
        .with_conjunction(&inits)
        .map(|(ir, id)| (Arc::new(ir), id))
        .ok_or_else(|| internal("initial predicates"))
}

/// Whether the configuration itself asks for deadlock checking, which
/// `-deadlock` overrides.
fn explicit_deadlock(cfg: &dive_config::ModelConfig, no_deadlock: bool) -> bool {
    !no_deadlock && cfg.check_deadlock.as_ref().is_some_and(|flag| flag.value)
}

/// The document and, only when it has assumptions or temporal properties, their
/// source evaluator.
/// On a refusal use exactly this binding, even if the source files change.
struct BoundInput {
    input: SymbolicInput,
    source: Option<Box<dive_model::Model>>,
    effectful: bool,
    print_only: bool,
    /// The run has temporal properties, so it ignores `SYMMETRY` (D-005).
    unreduced: bool,
}

impl BoundInput {
    /// Notes in `row` that the run did not apply `SYMMETRY`.
    fn note_unreduced(&self, row: &mut Row) {
        if self.unreduced {
            row.insert("not_applied", Json::Array(vec![Json::from("SYMMETRY")]));
        }
    }
}

/// Diagnostics may discard printed lines under D-066. Restrict this to
/// directly bound modules with no other host operation. Check operator
/// arguments too, including those in inactive branches.
fn only_print_effects(ir: &Ir, cfg: &dive_config::ModelConfig) -> bool {
    use dive_ir::{Expr, OpRef, StdOp, StdSupport};

    if cfg
        .constants
        .iter()
        .any(|entry| matches!(entry, dive_config::ConstantEntry::Substitution { .. }))
        || dive_model::reads_java_time(ir, cfg)
    {
        return false;
    }
    let native = ir.nodes().iter().flat_map(|node| {
        // Nullary operators may be read as a definition, without a call.
        let nullary = match node.expr {
            Expr::Def(id) => ir.def(id).std,
            _ => None,
        };
        let calls = node
            .expr
            .op_refs()
            .into_iter()
            .filter_map(|reference| match reference {
                OpRef::Std(op) => Some(*op),
                OpRef::Def(id) => ir.def(*id).std,
                _ => None,
            });
        nullary.into_iter().chain(calls)
    });
    let mut prints = false;
    for op in native {
        if matches!(op, StdOp::TlcPrint | StdOp::TlcPrintT) {
            prints = true;
        } else if op.impure() || matches!(op.support(), StdSupport::Io | StdSupport::Introspection)
        {
            return false;
        }
    }
    prints
}

/// Preserve the labels and declaration order of the bound assumptions.
fn assumptions(ir: &Ir, model: &dive_model::Model) -> Vec<NamedExpr> {
    model
        .assumptions
        .iter()
        .map(|id| {
            let def = ir.def(*id);
            NamedExpr {
                name: def.name.clone(),
                expr: def.body,
            }
        })
        .collect()
}

fn read_config(
    text: &str,
    reading: dive_config::Options,
) -> Result<dive_config::ModelConfig, ExportError> {
    let parsed = dive_config::parse_with(text, reading);
    let reason = parsed.error().map_or_else(
        || "invalid configuration".to_owned(),
        |error| format!("invalid configuration: {}", error.message),
    );
    parsed.into_config().ok_or_else(|| rejected(reason))
}

fn bind(
    ir: &Arc<Ir>,
    config: &str,
    format: InputFormat,
    profile: Profile,
    applies: Applies,
    cancel: admission::Cancel<'_>,
    no_deadlock: bool,
) -> Result<BoundInput, ExportError> {
    let orbits = format == InputFormat::OrbitProof;
    let (reading, mut binding) = profile_options(profile);
    binding.no_deadlock = no_deadlock;
    let cfg = read_config(config, reading)?;
    check_config(&cfg, orbits, profile, applies)?;
    // The engines read the values a configuration lists for an operator as
    // the definition the binder makes of them.
    let written = dive_model::with_operator_tables(ir, &cfg);
    let (ir, cfg) = written.unwrap_or_else(|| (ir.clone(), cfg));
    let ir = &ir;
    check_substitutions(&cfg, ir)?;
    let (m, viewed) = bind_viewing(ir, &cfg, &binding, applies, cancel)?;
    let symmetry = reduction(&m, &cfg, applies)?;
    check_features(&m, applies.temporal)?;
    check_output(&m, applies)?;
    if applies.temporal {
        startup::before_assumptions(&m)?;
    }
    // TLC's liveness under a `VIEW` is not the engine's.
    let temporal = applies.temporal && cfg.view.is_none();
    safety_only(&m, orbits, applies.action_properties, temporal)?;
    if m.init.is_empty() {
        return Err(unsupported("no initial predicate"));
    }
    if let Some(stateful) = m.stateful_checking() {
        return Err(unsupported(format!("stateful operator: {stateful}")));
    }
    // Refused, if at all, where it always was; the engines read each value
    // override in place of its definition.
    let overrides = value_overrides(&m);
    // The engines read the bound IR, which carries the Java overrides TLC
    // loads (the pinned Hanoi `Bits.class`) in place of the module's TLA+
    // bodies.
    let specification = cfg.specification.as_ref().map(|name| name.text.as_str());
    let refined = refined(&m, specification)?;
    let operators = operator_constants(&m, &cfg);
    let readable = overrides.as_ref().ok();
    let exported = exported(&refined.ir, &refined, &m, &cfg, &operators, readable);
    let (ir, init) = initial(&m, &exported)?;
    let next = role(
        &m,
        &exported,
        exported
            .next
            .as_ref()
            .ok_or_else(|| rejected("missing NEXT"))?,
    )?;
    let invariants = named(&m, &exported, &refined.invariants)?;
    let (read, invariants) = view_obligation(&m, ir.clone(), invariants, viewed)?;
    let assumptions = assumptions(&ir, &m);
    let constraints = predicates(&m, &exported, &m.constraints)?;
    let action_constraints = predicates(&m, &exported, &m.action_constraints)?;
    let constants = constants(&m, &operators, orbits)?;
    let overrides = overrides?;
    let step_properties = (orbits || !m.implied_actions.is_empty())
        .then(|| named(&m, &exported, &refined.actions))
        .transpose()?;
    let temporal = refined
        .mixed
        .finish(&m, &exported, &cfg, &binding, cancel)?;
    let input = SymbolicInput {
        temporal,
        action_constraints,
        assumptions,
        check_deadlock: m.settings.check_deadlock,
        constants,
        constraints,
        explicit_deadlock: explicit_deadlock(&cfg, no_deadlock),
        format,
        init,
        invariants,
        ir: read,
        next,
        overrides,
        profile,
        // The engine refuses a subscript that leaves a variable out. A run
        // that does not take the steps of `Next` was refused above.
        specification: cfg
            .specification
            .as_ref()
            .filter(|_| !m.output.iter().any(is_subscript_warning))
            .map(|n| n.text.clone()),
        init_properties: named(&m, &exported, &refined.inits)?,
        step_properties,
        symmetry,
    };
    let effectful = dive_runtime::admission::effectful(&m);
    let print_only = effectful && input.assumptions.is_empty() && only_print_effects(&m.ir, &cfg);
    let unreduced =
        cfg.symmetry.is_some() && !applies.drops_symmetry(&cfg) && !m.implied_temporals.is_empty();
    let source = (!input.assumptions.is_empty() || !input.temporal.is_empty()).then(|| Box::new(m));
    Ok(BoundInput {
        input,
        source,
        effectful,
        print_only,
        unreduced,
    })
}

/// Restores to `input` what binding evaluated, for a backend that reports
/// TLC's evaluation errors. The binder compares as TLA+ does, so it can give a
/// value where TLC ends with an error. A constant the configuration replaces
/// by a definition reads that definition again, and an invariant or constraint
/// binding took for the constant TRUE is listed again.
fn as_written(input: &mut SymbolicInput, text: &str) -> Result<(), ExportError> {
    let cfg = dive_config::parse_with(text, profile_options(input.profile).0)
        .into_config()
        .ok_or_else(|| rejected("unreadable configuration"))?;
    constant_definitions(input, &cfg)?;
    for name in &cfg.invariants {
        let name = name.text.as_str();
        if input.invariants.iter().any(|known| known.name == name) {
            continue;
        }
        if let Some(expr) = constant_body(input, &cfg, name)? {
            input.invariants.push(NamedExpr {
                name: name.to_owned(),
                expr,
            });
        }
    }
    for name in &cfg.constraints {
        if let Some(expr) = constant_body(input, &cfg, &name.text)?
            && input.ir.node(expr).level == dive_ir::Level::Constant
        {
            input.constraints.push(expr);
        }
    }
    Ok(())
}

/// Restore the body of each substitution unless its computed value is safe.
fn constant_definitions(
    input: &mut SymbolicInput,
    cfg: &dive_config::ModelConfig,
) -> Result<(), ExportError> {
    let mut replacements = Vec::new();
    for entry in &cfg.constants {
        let dive_config::ConstantEntry::Substitution {
            name,
            module,
            target,
        } = entry
        else {
            continue;
        };
        for &decl in input.ir.consts() {
            let constant = input.ir.decl(decl);
            let Some(id) = constant.constant else {
                continue;
            };
            // An operator with parameters is already written out.
            if constant.name != name.text || constant.arity != 0 {
                continue;
            }
            let definition = input.ir.root_def(&target.text);
            match definition {
                // With just this binding there can be no redirect or value
                // override on D or any of the operators it calls.
                Some(to)
                    if module.is_none()
                        && cfg.constants.len() == 1
                        && fold::use_value(&input.ir, to) => {}
                Some(to) if module.is_none() => replacements.push((id, to)),
                _ => {
                    return Err(unsupported(format!(
                        "the constant substitution {} <- {}",
                        name.text, target.text
                    )));
                }
            }
        }
    }
    if !replacements.is_empty() {
        input.ir = Arc::new(input.ir.with_constant_definitions(&replacements));
    }
    Ok(())
}

/// The expression of the definition a configured predicate `name` stands for,
/// or `None` where the configuration gives it a value.
fn constant_body(
    input: &SymbolicInput,
    cfg: &dive_config::ModelConfig,
    name: &str,
) -> Result<Option<ExprId>, ExportError> {
    let mut definition = name;
    for entry in &cfg.constants {
        match entry {
            dive_config::ConstantEntry::Assignment { name: of, .. } if of.text == name => {
                return Ok(None);
            }
            dive_config::ConstantEntry::Substitution {
                name: of, target, ..
            } if of.text == name => definition = &target.text,
            _ => {}
        }
    }
    input
        .ir
        .root_def(definition)
        .map(|id| input.ir.def(id))
        .filter(|def| def.params.is_empty())
        .map(|def| Some(def.body))
        .ok_or_else(|| unsupported(format!("the constant predicate {name}")))
}

fn lower(analysis: &dive_sema::Analysis) -> Result<Arc<Ir>, ExportError> {
    if !analysis.accepted() {
        return Err(rejected(format!(
            "semantic analysis: {}",
            crate::analyze::rejection_summary(analysis)
        )));
    }
    Ok(Arc::new(
        dive_ir::lower(analysis).map_err(|e| rejected(e.to_string()))?,
    ))
}

/// What `SYMMETRY` declares, as TLC reads it.
fn declared(
    m: &dive_model::Model,
    cfg: &dive_config::ModelConfig,
) -> Result<Option<dive_model::symmetry::Prepared>, dive_model::BindError> {
    m.prepare_symmetry(
        cfg,
        dive_model::symmetry::Mode::Checked,
        dive_model::symmetry::Limits::default(),
    )
}

/// The reduction the engine applies: none where TLC warns that the permuted
/// sets are too small for one, or where the run checks a temporal property.
fn reduction(
    m: &dive_model::Model,
    cfg: &dive_config::ModelConfig,
    applies: Applies,
) -> Result<Option<Symmetry>, ExportError> {
    let declared = declared(m, cfg).map_err(|e| rejected(e.to_string()))?;
    // A reduction can hide a violation of a property from TLC. Its operator
    // is still evaluated, so that a wrong declaration is an error.
    if applies.drops_symmetry(cfg) || !m.implied_temporals.is_empty() {
        return Ok(None);
    }
    let Some(reduction) = declared.and_then(|p| p.reduction) else {
        return Ok(None);
    };
    Ok(Some(Symmetry {
        atoms: reduction
            .universe()
            .iter()
            .map(|atom| atom.as_str().to_owned())
            .collect(),
        maps: reduction
            .maps()
            .iter()
            .map(|map| map.images().to_vec())
            .collect(),
    }))
}

/// Refuses a model whose binding printed anything but a
/// [startup warning](is_startup_warning), and a subscript that leaves out a
/// variable in a run that does not take the steps of `Next`.
fn check_output(m: &dive_model::Model, applies: Applies) -> Result<(), ExportError> {
    if !m.output.iter().all(is_startup_warning) {
        let printed: Vec<&str> = m
            .output
            .iter()
            .filter(|message| !is_startup_warning(message))
            .map(|message| match message {
                dive_model::Message::Print(text)
                | dive_model::Message::Warning { message: text, .. } => text.as_str(),
            })
            .collect();
        return Err(unsupported(format!(
            "unsupported startup output: {}",
            printed.join("; ")
        )));
    }
    if !applies.steps_of_next && m.output.iter().any(is_subscript_warning) {
        return Err(unsupported("stuttering subscript omits variables"));
    }
    Ok(())
}

/// Whether `message` is a warning after which TLC checks the model as it
/// would without it: of an invariant that is the constant TRUE, of a
/// `PROPERTY` that is a state predicate, which only the initial states have
/// to satisfy, of a `SYMMETRY` set too small to permute, or of a variable that
/// the subscript of `[][Next]_v` leaves out or may leave out, since TLC takes
/// its steps from `Next` alone. Anything else the binder prints is refused.
fn is_startup_warning(message: &dive_model::Message) -> bool {
    is_subscript_warning(message)
        || matches!(
            message,
            dive_model::Message::Warning {
                code: dive_model::Ec::TlcInvariantConstantLevel
                    | dive_model::Ec::TlcLiveFormulaStateLevel
                    | dive_model::Ec::TlcSymmetrySetTooSmall,
                ..
            }
        )
}

/// Whether `message` is TLC's warning that the subscript of `[][Next]_v`
/// leaves out a variable, or may.
fn is_subscript_warning(message: &dive_model::Message) -> bool {
    matches!(
        message,
        dive_model::Message::Warning {
            code: dive_model::Ec::TlcSubscriptContainNoStateVar
                | dive_model::Ec::TlcCouldNotDetermineSubscript,
            ..
        }
    )
}

/// What binding a model says before any state is explored, beyond what the
/// strategies report themselves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Startup {
    /// TLC's warnings for invariants that are the constant TRUE, for
    /// properties that are state predicates, for
    /// `SYMMETRY` sets too small to permute and for variables the subscript of `[][Next]_v` leaves out.
    Warnings(Vec<String>),
    /// A configured name is undefined or has an invalid constant value.
    /// `dive check` reports the binding error.
    CoreReports,
}

/// Binds `revision` and returns what [`Startup`] lists. Anything
/// else that is wrong with them yields no warnings here; the check reports it.
///
/// ```no_run
/// use dive_api::symbolic::{self, Profile, Revision, Startup};
///
/// let startup = symbolic::startup(&Revision::new("M.tla", "M.cfg"), Profile::Default);
/// assert_eq!(startup, Startup::Warnings(Vec::new()));
/// ```
#[must_use]
pub fn startup(revision: &Revision, profile: Profile) -> Startup {
    startup_for(revision, profile, Applies::default(), &Budget::default())
}

/// The process's resident size now, for `Budget::memory_base`.
#[doc(hidden)]
#[must_use]
pub fn memory_base() -> Option<u64> {
    dive_runtime::budget::resident_bytes()
}

impl CheckRequest {
    /// Collects [`Startup`] diagnostics with this strategy's binding policy.
    /// Occupancy needs the original quantifiers even on a domain too large
    /// to split into individual actions. The request's time limit, counted
    /// from this call, its memory limit and its cancel flag stop the binding,
    /// which then yields no warnings.
    ///
    /// ```no_run
    /// use dive_api::symbolic::{CheckRequest, Strategy};
    /// let request = CheckRequest::new("M.tla".into(), "M.cfg".into(), Strategy::occupancy(None));
    /// let diagnostics = request.startup(&request.revisions[0]);
    /// ```
    #[must_use]
    pub fn startup(&self, revision: &Revision) -> Startup {
        let applies = Applies {
            occupancy: matches!(self.strategy, Strategy::Occupancy { .. }),
            ..Applies::default()
        };
        startup_for(revision, self.profile(), applies, &self.budget)
    }
}

fn startup_for(
    revision: &Revision,
    profile: Profile,
    applies: Applies,
    budget: &Budget,
) -> Startup {
    let none = Startup::Warnings(Vec::new());
    // Without a watchdog the check fails to start as well, and says so.
    let Ok(watchdog) = budget::watch_startup(budget) else {
        return none;
    };
    let Ok(control) = budget::startup_control(watchdog.as_ref()) else {
        return none;
    };
    let Ok(analysis) = dive_sema::analyze_file(&revision.module, &search_options(revision)) else {
        return none;
    };
    let (Ok(ir), Ok(text)) = (lower(&analysis), revision.config_text()) else {
        return none;
    };
    let (reading, binding) = profile_options(profile);
    let Some(cfg) = dive_config::parse_with(&text, reading).into_config() else {
        return none;
    };
    let bind = || applies.bind_model(&ir, &cfg, &binding, control.clone());
    on_binding_stack(|| match bind() {
        Ok(model) => Startup::Warnings(
            model
                .output
                .iter()
                .chain(
                    declared(&model, &cfg)
                        .ok()
                        .flatten()
                        .iter()
                        .flat_map(|prepared| &prepared.warnings),
                )
                .filter(|message| is_startup_warning(message))
                .filter_map(|message| match message {
                    dive_model::Message::Warning { message, .. } => Some(message.clone()),
                    dive_model::Message::Print(_) => None,
                })
                .collect(),
        ),
        Err(dive_model::ControlledBindError::Binding(failure))
            if matches!(
                failure.error.kind,
                dive_model::ErrorKind::Tlc(
                    dive_model::Ec::TlcConfigIdHasValue
                        | dive_model::Ec::TlcConfigSpecifiedNotDefined
                )
            ) =>
        {
            Startup::CoreReports
        }
        Err(_) => Startup::Warnings(Vec::new()),
    })
}

/// The profile `DIVE_COMPAT` selects, by the rule of `dive check`'s
/// `--compat` ([`compat_tlc_from_env`](crate::compat_tlc_from_env)):
/// exactly `tlc` or `dive`, the default profile when it is unset or empty.
///
/// ```no_run
/// use dive_api::symbolic::{self, Profile};
///
/// let profile = symbolic::environment_profile()?;
/// println!("{}", if profile == Profile::Tlc { "TLC profile" } else { "default profile" });
/// # Ok::<(), String>(())
/// ```
///
/// # Errors
///
/// For any other value, such as `TLC` or `none`: "`DIVE_COMPAT` expects
/// `tlc` or `dive`, not `TLC`".
pub fn environment_profile() -> Result<Profile, String> {
    match crate::compat_tlc_from_env(None) {
        Ok(true) => Ok(Profile::Tlc),
        Ok(false) => Ok(Profile::Default),
        Err(unknown) => Err(unknown.to_string()),
    }
}

/// Builds the document for an analyzed specification and the text of its
/// model configuration, bound in `profile`: the cfg file is read and the
/// constants are evaluated as a check in that profile does, and the
/// document's counterexamples replay in it.
///
/// # Errors
///
/// The specification or configuration is rejected, the model cannot be
/// bound, or it uses something the symbolic engine does not model: temporal
/// properties (outside [`InputFormat::OrbitProof`]), `VIEW`, `ALIAS`, action
/// constraints, operator or scoped constant bindings, `C <- D` where `D` is
/// not a pure constant-level zero-arity definition, roles that read an
/// instance substitution that cannot be written out
/// ([`dive_ir::Unspecialized`]), or a `SYMMETRY`
/// that starts with a warning.
///
/// ```
/// use dive_api::symbolic::{self, Constant, InputFormat, Profile};
///
/// let analysis = dive_api::dive_sema::analyze_source(
///     "Pick.tla",
///     "---- MODULE Pick ----\n\
///      CONSTANT Values\n\
///      VARIABLE x\n\
///      Init == x \\in Values\n\
///      Next == x' \\in Values\n\
///      ====\n",
///     &dive_api::dive_sema::Options::default(),
/// );
/// let input = symbolic::export(
///     &analysis,
///     "INIT Init\nNEXT Next\nCONSTANT Values = {a, b}\n",
///     InputFormat::Safety,
///     Profile::Tlc,
/// )?;
/// assert_eq!(
///     input.constants,
///     [Constant::Value(serde_json::json!({"set": [{"model": "a"}, {"model": "b"}]}))]
/// );
/// # Ok::<(), symbolic::ExportError>(())
/// ```
pub fn export(
    analysis: &dive_sema::Analysis,
    config: &str,
    format: InputFormat,
    profile: Profile,
) -> Result<SymbolicInput, ExportError> {
    let ir = lower(analysis)?;
    on_binding_stack(|| {
        bind(
            &ir,
            config,
            format,
            profile,
            Applies::default(),
            None,
            false,
        )
    })
    .map(|bound| bound.input)
}

/// Reads a module and a model configuration from disk and builds the
/// document, as [`export`] does. Extended and instantiated modules are found
/// beside the root module.
///
/// # Errors
///
/// A file cannot be read, or [`export`] refuses the model.
///
/// ```no_run
/// use dive_api::symbolic::{self, InputFormat, Profile};
/// use std::path::{Path, PathBuf};
///
/// let input = symbolic::export_file(
///     Path::new("Spec.tla"),
///     Path::new("Spec.cfg"),
///     InputFormat::Safety,
///     Profile::Tlc,
/// )?;
/// println!("{}", serde_json::to_string(&input)?);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn export_file(
    module: &Path,
    config: &Path,
    format: InputFormat,
    profile: Profile,
) -> Result<SymbolicInput, ExportError> {
    export_revision(&Revision::new(module, config), format, profile)
}

/// [`export_file`] for a [`Revision`], with its module search directories.
///
/// # Errors
///
/// As [`export_file`].
pub fn export_revision(
    revision: &Revision,
    format: InputFormat,
    profile: Profile,
) -> Result<SymbolicInput, ExportError> {
    read_and_bind(revision, format, profile, Applies::default(), None).map(|bound| bound.input)
}

/// What the run that reads an export does with the parts of a configuration
/// that not every run honors.
#[derive(Clone, Copy, Default)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts about one run"
)]
pub(in crate::symbolic) struct Applies {
    /// The population engine reads the original quantified actions directly.
    pub(in crate::symbolic) occupancy: bool,
    /// It visits every reachable state of one revision, so it can evaluate a
    /// `VIEW` that could fail.
    pub(in crate::symbolic) failing_views: bool,
    /// It is the exhaustive symbolic search or `symbolic-path`, which alone
    /// apply an `ACTION_CONSTRAINT`.
    pub(in crate::symbolic) action_constraints: bool,
    /// It is one of those two or the compiled search, which check action
    /// properties.
    pub(in crate::symbolic) action_properties: bool,
    /// It is the exhaustive symbolic search, the compiled search or a
    /// `symbolic-path` check within its bound: those check temporal
    /// properties.
    pub(in crate::symbolic) temporal: bool,
    /// It is `symbolic-path`, which reports no counts that a reduction would
    /// change: with a property it searches the states without `SYMMETRY`.
    pub(in crate::symbolic) unreduced: bool,
    /// It takes the steps of `Next` from the initial states, as TLC does, so
    /// `[][Next]_v` may leave a variable out of `v`. An inductive proof is
    /// about the formula, which then lets that variable take any value while
    /// `v` keeps its own, and refuses it.
    pub(in crate::symbolic) steps_of_next: bool,
}

/// [`export_revision`], for a caller that also [`Applies`] what the engines
/// alone cannot take from the document.
pub(in crate::symbolic) fn read_and_bind(
    revision: &Revision,
    format: InputFormat,
    profile: Profile,
    applies: Applies,
    cancel: admission::Cancel<'_>,
) -> Result<BoundInput, ExportError> {
    read_input(revision, format, profile, applies, cancel).map(|(input, _)| input)
}

/// Retain the exact configuration used for binding so SMT can recover the
/// constant obligations from it without a second file read.
fn read_input(
    revision: &Revision,
    format: InputFormat,
    profile: Profile,
    applies: Applies,
    cancel: admission::Cancel<'_>,
) -> Result<(BoundInput, String), ExportError> {
    let (module, config) = (&revision.module, &revision.config);
    let analysis =
        dive_sema::analyze_file(module, &search_options(revision)).map_err(|e| io(module, &e))?;
    let ir = lower(&analysis)?;
    let text = revision.config_text().map_err(|e| io(config, &e))?;
    let input = on_binding_stack(|| {
        bind(
            &ir,
            &text,
            format,
            profile,
            applies,
            cancel,
            revision.no_deadlock,
        )
    })?;
    Ok((input, text))
}

fn smt_input(
    revision: &Revision,
    profile: Profile,
    cancel: admission::Cancel<'_>,
) -> Result<SymbolicInput, ExportError> {
    let (bound, text) = read_input(
        revision,
        InputFormat::Safety,
        profile,
        Applies::default(),
        cancel,
    )?;
    let mut input = bound.input;
    as_written(&mut input, &text)?;
    Ok(input)
}

/// [`dropped_fairness`](crate::config::dropped_fairness) of the files of
/// `revision`. Files that cannot be read or lowered are the strategy's to
/// report.
fn dropped_fairness(revision: &Revision, profile: Profile) -> Option<String> {
    if revision.predicates.is_empty() {
        return None;
    }
    let analysis = dive_sema::analyze_file(&revision.module, &search_options(revision)).ok()?;
    let ir = lower(&analysis).ok()?;
    let config = std::fs::read(&revision.config).ok()?;
    let profile = match profile {
        Profile::Tlc => dive_eval::Profile::Tlc,
        Profile::Default => dive_eval::Profile::Dive,
    };
    crate::config::dropped_fairness(&ir, &config, &revision.predicates, profile)
}

/// Where the modules of `revision` are searched for.
fn search_options(revision: &Revision) -> dive_sema::Options {
    dive_sema::Options {
        search: dive_sema::SearchPath {
            library_paths: revision.library_paths.clone(),
            after_standard: revision.module_paths.clone(),
        },
        ..dive_sema::Options::default()
    }
}

/// Runs the binding of an export on a stack that fits the deepest
/// expression the parser accepts (#1748), as `dive check` does: binding
/// walks expressions recursively, and a caller's thread, such as a test's,
/// may have a small stack. A thread that cannot be created leaves the
/// binding on the caller's stack.
fn on_binding_stack<T: Send>(body: impl Fn() -> T + Sync) -> T {
    std::thread::scope(|scope| {
        match std::thread::Builder::new()
            .name("dive-symbolic-export".to_owned())
            .stack_size(dive_eval::RECOMMENDED_STACK)
            .spawn_scoped(scope, &body)
        {
            Ok(thread) => thread
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            Err(_) => body(),
        }
    })
}
