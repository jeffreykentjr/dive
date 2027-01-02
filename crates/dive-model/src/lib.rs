//! `dive-model`: binding a specification to its TLC model configuration.
//!
//! This is a port of TLC's `tlc2.tool.impl.SpecProcessor` (tlaplus
//! `94d0c50`), with the parts of `Spec` and `Tool` that finish setting up a
//! model. [`bind`] takes the lowered specification and the parsed
//! configuration and does what TLC does before it checks the assumptions, in
//! TLC's order:
//!
//! 1. **Literals** (`processConstants`): a numeral too big for `--int=tlc` or
//!    a decimal stops TLC first.
//! 2. **Names** ([`mod@intern`]): the run's name table is filled in TLC's
//!    encounter order, so that strings and model values order and
//!    fingerprint as in TLC.
//! 3. **Constants and overrides** (`processSpec`): every root constant must be
//!    assigned (`C = v`) or substituted (`C <- D`); `Op = v` and `Op <- D`
//!    replace definitions; `[M]` entries replace definitions of module `M`.
//!    Errors carry TLC's codes ([`Ec`]).
//! 4. **Constant definitions** (`processConstantDefns`): every zero-arity
//!    definition TLC's level bound ([`mod@level`]) finds constant is
//!    evaluated at start-up, module by module, and its value is used from
//!    then on. `Print` output appears here, as in TLC.
//! 5. **Roles** (`processConfig`): invariants, the behavior specification
//!    (`INIT`/`NEXT` or `SPECIFICATION`, split into initial predicates, the
//!    next-state relation and temporal formulas), properties (split into
//!    invariants, implied initial predicates, implied actions and temporal
//!    properties), constraints, `VIEW`.
//! 6. **Actions** (`Tool.getActions`): the next-state relation split into
//!    TLC's actions, with their labels, as `dive_eval::next` actions.
//!
//! The result is a [`Model`]: an [`dive_eval::Evaluator`] with everything
//! bound, and every role as a [`Pred`] (an expression and the scope TLC
//! evaluates it in). Features dive does not check yet (liveness, `SYMMETRY`,
//! operators it does not implement) are listed in [`Model::unsupported`];
//! the checker refuses such a model by name. Anything this stage cannot do
//! exactly is an [`ErrorKind::Unsupported`] error.
//!
//! # Java overrides and loaded modules
//!
//! Which Java implementation TLC uses for a standard operator depends on the
//! modules loaded: `Integers`' methods replace `Naturals`' when both are
//! loaded. The IR records the active override of every definition, computed
//! from the loaded modules (`dive_ir::std_op`). TLC's `-dumpTrace json`
//! loads `_JsonTrace`, and with it `Integers`, without extending the root
//! module; `dive_sema::Options::extra_root_extendees` reproduces that for
//! oracle comparison (see [`DUMP_TRACE_JSON_MODULES`]).
//!
//! # Example
//!
//! ```
//! use std::sync::Arc;
//! use dive_model::{bind, BindOptions};
//!
//! let src = "---- MODULE M ----\nEXTENDS Naturals, TLC\nCONSTANT N\nVARIABLE x\n\
//!            Max == Print(N, N * 2)\nInit == x = 0\nNext == x < Max /\\ x' = x + 1\n\
//!            Inv == x <= Max\n====\n";
//! let analysis = dive_sema::analyze_source("M.tla", src, &dive_sema::Options::default());
//! let ir = Arc::new(dive_ir::lower(&analysis).unwrap());
//! let cfg = dive_config::parse("CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\n")
//!     .into_config()
//!     .unwrap();
//! let model = bind(ir, &cfg, &BindOptions::tlc()).unwrap();
//! // `Max` is evaluated once, at start-up, as TLC does.
//! assert_eq!(model.output, [dive_model::Message::Print("3  6".to_owned())]);
//! assert_eq!(model.invariants[0].name, "Inv");
//! assert_eq!(model.actions.len(), 1);
//! assert!(model.actions[0].label().starts_with("<Next line 7, col 9 to line 7, col"));
//! ```
#![forbid(unsafe_code)]

/// The SHA-256 of this crate's covered sources, computed by its build script
/// (ADR 0175). The symbolic implementation identity combines it with the
/// other covered crates' digests, so a stored receipt, seal or obligation
/// cache from a build with other sources authorizes nothing.
pub const SOURCE_DIGEST: &str = env!("DIVE_SOURCE_DIGEST");

mod actions;
mod bind;
mod control;
mod core_bind;
mod defer;
mod error;
pub mod intern;
mod java_time;
pub mod level;
mod model;
mod operator_tables;
mod periodic;
mod randomness;
mod reach;
mod spec;
pub mod symmetry;
mod tables;
mod temporal_parts;
mod tlc_names;
mod walk;

use std::sync::Arc;

use dive_config::ModelConfig;
use dive_ir::Ir;

pub use bind::{BindOptions, HANOI_BITS_CLASS_SHA256, local_java_class_digests};
pub use control::ControlledBindError;
pub use core_bind::{CoreBindFailure, bind_for_core};
pub use error::{BindError, Ec, ErrorKind, Failure, Message};
pub use java_time::reads_java_time;
pub use model::{Init, Model, Named, Pred, Settings, Unsupported, UnsupportedKind, occurrence};
pub use operator_tables::with_operator_tables;
pub use randomness::transformed_randomness;
pub use reach::TLC_CDOT;
pub use symmetry::{SymmetryLiveness, SymmetryLivenessResolution};
pub use temporal_parts::{
    INITIAL_STATE_LIMIT, InitialParts, InitialQueue, InitialTemporalError, InitialTemporalOrder,
    InitialViolation,
};

/// Immutable inputs for reconstructing a model's startup runtime.
///
/// Rebinding creates a fresh interner, evaluator Core, registers and caches;
/// no values or scopes from an already bound model are retained.
#[derive(Clone, Debug)]
pub struct Recipe {
    ir: Arc<Ir>,
    config: ModelConfig,
    options: dive_eval::Options,
    no_deadlock: bool,
    symmetry_liveness: SymmetryLiveness,
    concrete_states: bool,
}

impl Recipe {
    /// Retains the original lowered source, configuration and value semantics.
    #[must_use]
    pub fn new(
        ir: Arc<Ir>,
        config: ModelConfig,
        options: dive_eval::Options,
        no_deadlock: bool,
    ) -> Self {
        Self {
            ir,
            config,
            options,
            no_deadlock,
            symmetry_liveness: SymmetryLiveness::Refuse,
            concrete_states: false,
        }
    }

    /// Declares that the words this recipe replays come from a producer that
    /// never fingerprints, views or canonicalizes states (simulation). Replay
    /// then admits randomness under `VIEW` or `SYMMETRY`, which only matter
    /// for state identity; every other admission check is unchanged.
    ///
    /// ```
    /// # fn example(recipe: dive_model::Recipe) {
    /// let recipe = recipe.with_concrete_states();
    /// # let _ = recipe;
    /// # }
    /// ```
    #[must_use]
    pub const fn with_concrete_states(mut self) -> Self {
        self.concrete_states = true;
        self
    }

    /// Whether the source/config inventory may invoke a native random operator.
    /// This conservative query evaluates nothing and grants no runtime or proof
    /// authority. Fresh finite replay uses it to preserve actual source-bound
    /// action captures without constructing actions for ordinary pure words.
    ///
    /// ```
    /// # fn inspect(recipe: &dive_model::Recipe) {
    /// let _may_draw = recipe.has_randomness();
    /// # }
    /// ```
    #[must_use]
    pub fn has_randomness(&self) -> bool {
        randomness::source_randomness(&self.ir, &self.config)
    }

    /// Retains an explicit independent binding policy for temporal symmetry.
    /// The plain constructor refuses periodic symmetry unless this is selected.
    ///
    /// ```
    /// # fn example(recipe: dive_model::Recipe) {
    /// let recipe = recipe.with_symmetry_liveness(dive_model::SymmetryLiveness::Unreduced);
    /// # let _ = recipe;
    /// # }
    /// ```
    #[must_use]
    pub fn with_symmetry_liveness(mut self, policy: SymmetryLiveness) -> Self {
        self.symmetry_liveness = policy;
        self
    }

    /// Repeats the real binder's complete startup operation with a new runtime.
    /// The host is installed before any constant definition is evaluated.
    /// Checker action construction is omitted; the result carries source
    /// predicates only.
    ///
    /// # Errors
    /// The ordinary binding errors. Randomness combined with VIEW or SYMMETRY
    /// refuses after structural checks and before any startup evaluation, using
    /// the shared [`transformed_randomness`] policy, unless the recipe replays
    /// concrete states ([`Self::with_concrete_states`]).
    pub fn bind(&self, host: Arc<dyn dive_eval::Host>) -> Result<Model, Box<Failure>> {
        bind_replay_in(
            self.ir.clone(),
            &self.config,
            &BindOptions {
                eval: self.options,
                symmetry_liveness: self.symmetry_liveness,
                no_deadlock: self.no_deadlock,
                host: Some(host),
            },
            true,
            None,
            false,
            self.concrete_states,
        )
        .map_err(ControlledBindError::into_uncontrolled)
    }

    /// Repeats startup with a separate typed evaluator control capability.
    ///
    /// Structural preprocessing and evaluator construction remain uninterruptible.
    /// The capability covers evaluator loop checkpoints during constant evaluation
    /// and role binding; it is removed before the fresh model is returned.
    ///
    /// # Errors
    /// Ordinary binding failures, typed interruption, or control registration failure.
    pub fn bind_controlled(
        &self,
        host: Arc<dyn dive_eval::Host>,
        control: Arc<dyn dive_eval::HostControl>,
    ) -> Result<Model, ControlledBindError> {
        bind_replay_in(
            self.ir.clone(),
            &self.config,
            &BindOptions {
                eval: self.options,
                symmetry_liveness: self.symmetry_liveness,
                no_deadlock: self.no_deadlock,
                host: Some(host),
            },
            true,
            Some(control),
            false,
            self.concrete_states,
        )
    }

    /// The bound configuration this recipe replays.
    #[must_use]
    pub const fn config(&self) -> &ModelConfig {
        &self.config
    }

    /// Configuration model values, as text rather than interner atoms.
    #[must_use]
    pub fn model_values(&self) -> &[String] {
        &self.config.model_values
    }

    /// Reconstructs a fresh predicate-only model with fallible error transport.
    /// Intrinsic evaluator resource/internal errors retain their original type
    /// and startup output. No synthetic control or resource policy is installed
    /// when `control` is absent. Such a replay may omit a provably unused
    /// permutation constructor as described in [`bind_for_trace`].
    ///
    /// # Errors
    /// Ordinary binding failures, original evaluator failures/interruption, or
    /// conflicting control ownership. No model exists on failure.
    pub fn bind_fallible(
        &self,
        host: Arc<dyn dive_eval::Host>,
        control: Option<Arc<dyn dive_eval::HostControl>>,
    ) -> Result<Model, ControlledBindError> {
        self.bind_replay(host, control, true)
    }

    /// Reconstructs a fresh runtime including the real ordered Next actions.
    /// This carries no checker state, counters, store or execution evidence.
    ///
    /// ```no_run
    /// # fn reconstruct(recipe: &dive_model::Recipe, host: std::sync::Arc<dyn dive_eval::Host>) {
    /// let fresh = recipe.bind_next_fallible(host, None);
    /// # let _ = fresh;
    /// # }
    /// ```
    ///
    /// # Errors
    /// As [`Self::bind_fallible`], including action construction failures and
    /// the same pre-startup refusal of randomness under VIEW or SYMMETRY.
    pub fn bind_next_fallible(
        &self,
        host: Arc<dyn dive_eval::Host>,
        control: Option<Arc<dyn dive_eval::HostControl>>,
    ) -> Result<Model, ControlledBindError> {
        self.bind_replay(host, control, false)
    }

    /// As [`Self::bind_next_fallible`], leaving to Core the pure constant
    /// definitions its roles use only as values, as
    /// [`bind_deferring_constants`] does. For a runtime whose plan Core
    /// compiles (simulation's preparation); the model's own evaluator
    /// computes those definitions lazily, with the same values.
    ///
    /// ```
    /// # fn prepare(recipe: &dive_model::Recipe, host: std::sync::Arc<dyn dive_eval::Host>) {
    /// let fresh = recipe.bind_next_fallible_for_core(host, None);
    /// # let _ = fresh;
    /// # }
    /// ```
    ///
    /// # Errors
    /// As [`Self::bind_next_fallible`].
    pub fn bind_next_fallible_for_core(
        &self,
        host: Arc<dyn dive_eval::Host>,
        control: Option<Arc<dyn dive_eval::HostControl>>,
    ) -> Result<Model, ControlledBindError> {
        bind_in_deferring(
            self.ir.clone(),
            &self.config,
            &BindOptions {
                eval: self.options,
                symmetry_liveness: self.symmetry_liveness,
                no_deadlock: self.no_deadlock,
                host: Some(host),
            },
            false,
            control,
            true,
            Some(defer::Mode::Core),
            self.concrete_states,
        )
    }

    fn bind_replay(
        &self,
        host: Arc<dyn dive_eval::Host>,
        control: Option<Arc<dyn dive_eval::HostControl>>,
        predicate_only: bool,
    ) -> Result<Model, ControlledBindError> {
        bind_replay_in(
            self.ir.clone(),
            &self.config,
            &BindOptions {
                eval: self.options,
                symmetry_liveness: self.symmetry_liveness,
                no_deadlock: self.no_deadlock,
                host: Some(host),
            },
            predicate_only,
            control,
            true,
            self.concrete_states,
        )
    }
}

/// The modules TLC's `-dumpTrace json <file>` loads in addition to the
/// specification's own (`TLC.java` adds the `_JsonTrace` post-condition, and
/// `ParameterizedSpecObj` makes SANY load `_JsonTrace` as if the root module
/// extended it). Pass it as `dive_sema::Options::extra_root_extendees` to
/// reproduce the conformance harness's TLC runs, which use `-dumpTrace json`:
/// it changes which Java overrides are active (`Integers` replaces
/// `Naturals`' arithmetic) and the encounter order of names. TLC as users
/// run it, and so `--compat=tlc`, does not load them. Oracle reproduction
/// only, until the goldens are regenerated without `-dumpTrace` (issue #35).
pub const DUMP_TRACE_JSON_MODULES: &[&str] = &["_JsonTrace"];

/// Binds `ir` to `cfg` as TLC does (see the crate documentation).
///
/// # Errors
/// TLC's error for the model, with what TLC printed before it; or an
/// unsupported feature or an internal error, which are never verdicts.
pub fn bind(ir: Arc<Ir>, cfg: &ModelConfig, opts: &BindOptions) -> Result<Model, Box<Failure>> {
    bind_in(ir, cfg, opts, false, None, false).map_err(ControlledBindError::into_uncontrolled)
}

/// Binds the model as [`bind`] does, skipping startup evaluation of pure
/// definitions unreachable from configured behavior, assumptions and all
/// other startup evaluations. Used definitions keep their ordinary values.
/// This supports consumers that export configured behavior from bound IR.
/// The exporter has a concrete action expansion limit of 65,536 actions.
///
/// # Examples
/// ```
/// # fn export(ir: std::sync::Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig)
/// # -> Result<(), Box<dive_model::Failure>> {
/// let model = dive_model::bind_reachable(ir, cfg, &dive_model::BindOptions::tlc())?;
/// assert!(model.deferred_constants.is_empty());
/// # Ok(()) }
/// ```
///
/// # Errors
/// As [`bind`].
pub fn bind_reachable(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
) -> Result<Model, Box<Failure>> {
    bind_reachable_controlled(ir, cfg, opts, None).map_err(ControlledBindError::into_uncontrolled)
}

/// [`bind_reachable`] with an optional run control for evaluator work
/// during startup. The same unused definitions are deferred in either case.
///
/// ```
/// # fn example(ir: std::sync::Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig)
/// # -> Result<(), dive_model::ControlledBindError> {
/// let options = dive_model::BindOptions::dive();
/// let model = dive_model::bind_reachable_controlled(ir, cfg, &options, None)?;
/// # let _ = model;
/// # Ok(()) }
/// ```
///
/// # Errors
/// As [`bind_controlled`], including the original interruption token.
pub fn bind_reachable_controlled(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
    control: Option<Arc<dyn dive_eval::HostControl>>,
) -> Result<Model, ControlledBindError> {
    bind_in_deferring(
        ir,
        cfg,
        opts,
        false,
        control,
        false,
        Some(defer::Mode::UnusedOnly),
        false,
    )
}

/// Binds the original predicates for an exporter that never executes
/// concrete actions. Uses [`bind_reachable`]'s startup policy, leaving
/// `init_actions` and `actions` empty even when the source quantifies
/// over many action instances. Inspect `init` and `next` instead.
///
/// ```
/// # fn export(ir: std::sync::Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig)
/// # -> Result<(), Box<dive_model::Failure>> {
/// let m = dive_model::bind_reachable_predicates(ir, cfg, &dive_model::BindOptions::tlc())?;
/// assert!(m.init_actions.is_empty() && m.actions.is_empty());
/// # Ok(()) }
/// ```
///
/// # Errors
/// As [`bind_reachable`], with the predicate-only randomness check of [`Recipe::bind`].
pub fn bind_reachable_predicates(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
) -> Result<Model, Box<Failure>> {
    bind_reachable_predicates_controlled(ir, cfg, opts, None)
        .map_err(ControlledBindError::into_uncontrolled)
}

/// Like [`bind_reachable_predicates`], with cancellation during startup.
///
/// ```
/// # fn export(ir: std::sync::Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig)
/// # -> Result<(), dive_model::ControlledBindError> {
/// let opts = dive_model::BindOptions::tlc();
/// let m = dive_model::bind_reachable_predicates_controlled(ir, cfg, &opts, None)?;
/// assert!(m.actions.is_empty());
/// # Ok(()) }
/// ```
///
/// # Errors
/// Binding errors and interruptions during predicate evaluation.
pub fn bind_reachable_predicates_controlled(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
    control: Option<Arc<dyn dive_eval::HostControl>>,
) -> Result<Model, ControlledBindError> {
    bind_in_deferring(
        ir,
        cfg,
        opts,
        true,
        control,
        false,
        Some(defer::Mode::UnusedOnly),
        false,
    )
}

/// Binds a model for independent trace replay. An unreachable native
/// `Permutations` of a configured, explicit set of untyped model values
/// needs no materialization. Selected roles and other startup operations
/// retain their usual semantics.
///
/// ```
/// # fn load(ir: std::sync::Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig)
/// # -> Result<(), Box<dive_model::Failure>> {
/// let model = dive_model::bind_for_trace(ir, cfg, &dive_model::BindOptions::tlc())?;
/// assert!(model.deferred_constants.is_empty());
/// # Ok(()) }
/// ```
///
/// # Errors
/// As [`bind`].
pub fn bind_for_trace(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
) -> Result<Model, Box<Failure>> {
    bind_for_trace_controlled(ir, cfg, opts, None).map_err(ControlledBindError::into_uncontrolled)
}

/// [`bind_for_trace`] with an optional evaluator control, which stops an
/// evaluation only.
///
/// ```
/// # fn load(ir: std::sync::Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig,
/// #     control: std::sync::Arc<dyn dive_eval::HostControl>) {
/// let bound = dive_model::bind_for_trace_controlled(
///     ir, cfg, &dive_model::BindOptions::tlc(), Some(control));
/// # let _ = bound; }
/// ```
///
/// # Errors
/// As [`bind_controlled`].
pub fn bind_for_trace_controlled(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
    control: Option<Arc<dyn dive_eval::HostControl>>,
) -> Result<Model, ControlledBindError> {
    let mut written = None;
    let mut b = binder(ir, cfg, &mut written, opts, false, control, false, false)?;
    b.stops_evaluation_only = true;
    let result = run(&mut b, false, Some(defer::Mode::UnusedPermutations), false);
    b.finish(result)
}

/// Binds `ir` to `cfg` for Core: as [`bind`], except that the pure
/// constant-level definitions used only as values by the roles the core
/// compiles are not evaluated at start-up. They are listed in
/// [`Model::deferred_constants`], for the core to evaluate when it compiles
/// its plan; the model's own evaluator evaluates them lazily wherever it
/// needs them, with the same values. The root module's pure `ASSUME`s are
/// listed in [`Model::deferred_assumptions`]: the core evaluates them when
/// it compiles its plan, and [`Model::check_assumptions_except`] checks the
/// others. With genuine temporal properties, the definitions those
/// properties, the specification's fairness and the configured properties
/// reach are evaluated at start-up as [`bind`] evaluates them, for the
/// dive-eval evaluator that checks them; the core keeps the others.
///
/// # Errors
/// As [`bind`].
pub fn bind_deferring_constants(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
) -> Result<Model, Box<Failure>> {
    bind_in_deferring(
        ir,
        cfg,
        opts,
        false,
        None,
        false,
        Some(defer::Mode::Core),
        false,
    )
    .map_err(ControlledBindError::into_uncontrolled)
}

/// Binds a fresh model with typed cooperative evaluator control.
///
/// The capability is installed after structural configuration validation and
/// real evaluator construction. It covers existing evaluator loop checkpoints,
/// not every structural, quiet-value or bulk startup operation.
///
/// ```
/// use std::sync::Arc;
/// use dive_eval::{HostControl, Interrupted};
/// #[derive(Debug)]
/// struct Continue;
/// impl HostControl for Continue {
///     fn check(&self) -> Result<(), Interrupted> { Ok(()) }
/// }
/// # fn example(ir: Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig) {
/// let result = dive_model::bind_controlled(ir, cfg,
///     &dive_model::BindOptions::tlc(), Arc::new(Continue));
/// # let _ = result;
/// # }
/// ```
///
/// # Errors
/// Ordinary binding failures, original typed interruption with startup output,
/// an intrinsic resource/internal failure of optional proof planning, or a
/// control registration conflict. The caller classifies run exhaustion.
pub fn bind_controlled(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
    control: Arc<dyn dive_eval::HostControl>,
) -> Result<Model, ControlledBindError> {
    bind_in(ir, cfg, opts, false, Some(control), false)
}

fn bind_in(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
    predicates_only: bool,
    control: Option<Arc<dyn dive_eval::HostControl>>,
    fallible_errors: bool,
) -> Result<Model, ControlledBindError> {
    bind_in_deferring(
        ir,
        cfg,
        opts,
        predicates_only,
        control,
        fallible_errors,
        None,
        false,
    )
}

/// [`bind_in`] for Recipe replay; `concrete` skips the randomness refusal
/// under `VIEW` or `SYMMETRY` ([`Recipe::with_concrete_states`]).
fn bind_replay_in(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
    predicates_only: bool,
    control: Option<Arc<dyn dive_eval::HostControl>>,
    fallible_errors: bool,
    concrete: bool,
) -> Result<Model, ControlledBindError> {
    // A private replay still evaluates every configured role, assumption
    // and observable startup operation. Controlled and concrete simulation
    // replays retain their own startup/evaluator-control lifecycle.
    let defer = if concrete {
        None
    } else if control.is_some() && opts.eval.comparisons == dive_eval::Comparisons::Tla {
        // The replay of a word may need no value of a constant definition
        // that takes long to evaluate. A failed start-up evaluation leaves a
        // definition to its uses in any case, so no error changes its place.
        Some(defer::Mode::FirstUse)
    } else {
        (fallible_errors && control.is_none()).then_some(defer::Mode::UnusedPermutations)
    };
    bind_in_deferring(
        ir,
        cfg,
        opts,
        predicates_only,
        control,
        fallible_errors,
        defer,
        concrete,
    )
}

#[allow(
    clippy::too_many_arguments,
    clippy::fn_params_excessive_bools,
    reason = "existing binder ownership inputs plus the core route's deferral and replay's concrete-state switches"
)]
fn bind_in_deferring(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
    predicates_only: bool,
    control: Option<Arc<dyn dive_eval::HostControl>>,
    fallible_errors: bool,
    defer: Option<defer::Mode>,
    concrete: bool,
) -> Result<Model, ControlledBindError> {
    let mut written = None;
    let mut b = binder(
        ir,
        cfg,
        &mut written,
        opts,
        predicates_only,
        control,
        fallible_errors,
        concrete,
    )?;
    let result = run(
        &mut b,
        predicates_only,
        defer.filter(|mode| !predicates_only || *mode != defer::Mode::Core),
        false,
    );
    b.finish(result)
}

/// The structural checks before any evaluation, and the binder they admit.
/// `written` holds the configuration it reads when that gives an operator
/// its values.
#[allow(
    clippy::too_many_arguments,
    clippy::fn_params_excessive_bools,
    reason = "the switches of bind_in_deferring it applies before binding"
)]
fn binder<'a>(
    ir: Arc<Ir>,
    cfg: &'a ModelConfig,
    written: &'a mut Option<ModelConfig>,
    opts: &'a BindOptions,
    predicates_only: bool,
    control: Option<Arc<dyn dive_eval::HostControl>>,
    fallible_errors: bool,
    concrete: bool,
) -> Result<bind::Binder<'a>, ControlledBindError> {
    dive_eval::validate_ir(&ir).map_err(|error| {
        Box::new(Failure {
            error: BindError::unsupported(error.to_string()),
            output: Vec::new(),
        })
    })?;
    // Fallible binding is Recipe replay, including its ordered-action form.
    // Reconstructing actions does not waive independent replay's pre-startup
    // admission policy, even when a random reference is unused.
    if (predicates_only || fallible_errors)
        && !concrete
        && let Some(feature) = transformed_randomness(&ir, cfg)
    {
        return Err(Box::new(Failure {
            error: BindError::unsupported(feature),
            output: Vec::new(),
        })
        .into());
    }
    let ir = if opts.eval.comparisons == dive_eval::Comparisons::Tlc {
        ir
    } else {
        let ir = ir.with_let_number_sets().map_or(ir, Arc::new);
        ir.with_instance_operators().map_or(ir, Arc::new)
    };
    let walk = {
        let t = tables::Tables::new(ir.clone()).map_err(|error| {
            Box::new(Failure {
                error,
                output: Vec::new(),
            })
        })?;
        walk::process_constants(&t, opts.eval.ctx.int_mode)
    };
    if let Some(error) = walk.error {
        return Err(Box::new(Failure {
            error,
            output: Vec::new(),
        })
        .into());
    }
    let feed = intern::feed(&ir, cfg);
    let names = Arc::new(feed);
    let (ir, cfg) = match with_operator_tables(&ir, cfg) {
        Some((ir, tables)) => (ir, &*written.insert(tables)),
        None => (ir, cfg),
    };
    bind::Binder::new(ir, cfg, opts, names, control, fallible_errors)
        .map_err(|error| error.with_output(Vec::new()))
}

#[allow(clippy::too_many_lines, reason = "ordered binding phases")]
fn run(
    b: &mut bind::Binder<'_>,
    predicates_only: bool,
    defer: Option<defer::Mode>,
    core: bool,
) -> bind::R<Model> {
    b.process_spec()?;
    // SpecProcessor snapshots defns immediately after processSpec, before
    // constant definitions replace their entries with values.
    let periodic_definition = b
        .cfg
        .periodic
        .as_ref()
        .and_then(|n| b.defns.get(&n.text).cloned());
    // Tool.getSymmetryPerms uses the definition table before constant
    // definitions become values (SpecProcessor.snapshot).
    let symmetry_definition = b
        .cfg
        .symmetry
        .as_ref()
        .and_then(|n| b.defns.get(&n.text).cloned());
    b.build_evaluator()?;
    // Evaluator construction completes configuration-arity validation without
    // executing predicates. Refuse unknown classes before constant definitions,
    // ASSUMEs or configured roles can run their unlike TLA fallback.
    if let Some(feature) = b.unsupported.first() {
        return Err(BindError::unsupported(feature.clone()).into());
    }
    // Own this fresh evaluator's capability only through binding. The guard
    // drops before a caller registers search, ASSUME, or validation control.
    let _control = b
        .control
        .as_ref()
        .map(|control| b.ev().host_control(Some(control.clone())))
        .transpose()?;
    // Core reports a refusal that holds at any budget before a stop, so for
    // it only an evaluation is interrupted (`bind_for_core`).
    if !core
        && !b.stops_evaluation_only
        && let Some(control) = &b.control
    {
        control.check().map_err(|interruption| {
            control::StepError::Interrupted(dive_eval::EvalError::interrupted(interruption))
        })?;
    }
    b.defer = defer.and_then(|mode| defer::candidates(b, mode));
    if let Some(tables::Look::Def(definition)) = symmetry_definition {
        b.symmetry_startup = defer::symmetry_startup(b, definition);
    }
    if let Err(error) = b.process_constant_defns() {
        if core && error.is_exception() {
            b.resolve_roles_after_stop();
        }
        return Err(error);
    }
    b.process_config()?;
    if let Some(name) = &b.cfg.periodic {
        // Bound with TLC's errors, then refused: dive does not run the hook.
        periodic::resolve(b, &name.text, periodic_definition.as_ref())?;
        return Err(BindError::unsupported("_PERIODIC").into());
    }
    let view = b.process_view()?;
    let (init_actions, actions) = if predicates_only {
        (Vec::new(), Vec::new())
    } else {
        // An exporter needs the bound roles and original IR. Bound the
        // temporary concrete action list it obtains during model binding.
        let limit = if defer == Some(defer::Mode::UnusedOnly) {
            65_536
        } else {
            usize::MAX
        };
        (b.init_actions()?, b.expand_actions(limit)?)
    };
    b.drain_prints();
    let ir = b.t.ir.clone();
    let assumptions = non_axiom_assumptions(&ir);
    let alias = b
        .process_alias()
        .map(|result| match result {
            Ok(alias) => Ok(Ok(alias)),
            Err(error) => error.ordinary().map(Err),
        })
        .transpose()?;
    let postconditions = match b.process_postconditions() {
        Ok(predicates) => Ok(predicates),
        Err(error) => Err(error.ordinary()?),
    };
    let symmetry_liveness = SymmetryLivenessResolution::new(
        b.opts.symmetry_liveness,
        b.cfg.symmetry.as_ref().map(|name| name.text.clone()),
        !b.implied_temporals.is_empty(),
    );
    let mut model = Model {
        ir: ir.clone(),
        evaluator: b.ev().clone(),
        names: b.names.clone(),
        // Keep startup output with the error owner until optional proof
        // classification succeeds. A late intrinsic failure still needs it.
        output: Vec::new(),
        init: std::mem::take(&mut b.init),
        next: b.next.clone(),
        init_actions,
        actions,
        invariants: std::mem::take(&mut b.invariants),
        configured_invariants: b.configured_invariants,
        implied_inits: std::mem::take(&mut b.implied_inits),
        implied_actions: std::mem::take(&mut b.implied_actions),
        temporals: std::mem::take(&mut b.temporals),
        implied_temporals: std::mem::take(&mut b.implied_temporals),
        implied_temporal_action_names: std::mem::take(&mut b.implied_temporal_action_names),
        configured_properties: std::mem::take(&mut b.configured_properties),
        constraints: std::mem::take(&mut b.constraints),
        action_constraints: std::mem::take(&mut b.action_constraints),
        view,
        alias,
        postconditions,
        symmetry: b.cfg.symmetry.as_ref().map(|n| n.text.clone()),
        symmetry_definition,
        symmetry_liveness,
        symmetry_reduction: None,
        settings: model::Settings {
            check_deadlock: b.cfg.checks_deadlock() && !b.opts.no_deadlock,
        },
        assumptions,
        unsupported: Vec::new(),
        sequential: Vec::new(),
        sequential_names_only: false,
        reads_java_time: reads_java_time(&ir, b.cfg),
        runtime_name_order: false,
        stateful_checking: None,
        deferred_constants: std::mem::take(&mut b.deferred),
        unevaluated_constants: std::collections::BTreeSet::new(),
        oversized_constants: std::mem::take(&mut b.oversized),
        deferred_assumptions: b
            .defer
            .as_ref()
            .map(|d| d.assumptions.clone())
            .unwrap_or_default(),
    };
    // The temporal route's reference evaluation needs the start-up values
    // of what it reaches: the binder evaluates those, as TLC does, and the
    // core keeps the rest.
    for d in b.keep_temporal_startup_values(&model)? {
        model.deferred_constants.remove(&d);
    }
    if let Some(defer) = &b.defer {
        model.unevaluated_constants = defer.skip.difference(&defer.evaluate).copied().collect();
    }
    model.unsupported = reach::unsupported(b, &model);
    let sequential = reach::sequential(b, &model)?;
    model.sequential = sequential.reasons;
    model.sequential_names_only = sequential.names_only;
    model.runtime_name_order = sequential.runtime_names;
    model.stateful_checking = sequential.stateful_checking;
    model.output = std::mem::take(&mut b.output);
    model.seal_startup_names();
    Ok(model)
}

pub(crate) fn non_axiom_assumptions(ir: &Ir) -> Vec<dive_ir::DefId> {
    let root = ir.module(ir.root());
    root.assumptions
        .iter()
        .zip(root.axioms.iter().chain(std::iter::repeat(&false)))
        .filter(|(_, ax)| !**ax)
        .map(|(d, _)| *d)
        .collect()
}
