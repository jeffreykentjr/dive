//! Trace validation: checking a trace against a specification.
//!
//! A [`SpecModel`] is a specification bound to its TLC configuration. It
//! validates traces in dive's format ([`dive_trace::format`]) or TLC's
//! `-dumpTrace json`, with the independent validator of `dive-trace`, which
//! evaluates the next-state relation as a predicate over supplied states and
//! never runs the model checker's search. Source-bound Next endpoints may use
//! the shared evaluator's ordered generator before its first candidate.
//! Register-dependent Init
//! uses an independent ordered single-candidate operation from empty slots.
//!
//! Named invariant evaluation errors use native trace version 2 with
//! `Ending::InvariantError { name, ec }`: `ec` is the underlying cause, while
//! the check report retains TLC's deciding wrapper 2111. Independent replay
//! requires that exact final invariant/cause after earlier checks pass. All
//! existing ending kinds retain native version 1; readers also accept version 3
//! partial candidates and version 4 independently replayed candidate errors.
//! Neither native payload version changes the report schema version.
//!
//! This is also how a Rust project checks its *own implementation's*
//! traces: record each state of a run as a JSON object from variable names
//! to values (in dive's JSON form, [`dive_trace::value_json`]), and validate
//! the sequence as a [`Ending::Behavior`]. The trace must assign every
//! variable in every complete state. A version-3 terminal partial candidate
//! is separate from those rows and requires fresh fallible replay.
//!
//! # Example
//!
//! ```
//! use dive_api::trace::{SpecModel, TraceOptions, TraceDoc, Validation};
//! use serde_json::json;
//!
//! let spec = "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE n\n\
//!             Init == n = 0\nNext == n' = n + 1 \\/ n' = 0\n====\n";
//! let model = SpecModel::from_source("Counter.tla", spec, "INIT Init\nNEXT Next\n", &TraceOptions::default())?;
//!
//! // States observed in the implementation, in order.
//! let observed = vec![json!({"n": 0}), json!({"n": 1}), json!({"n": 2}), json!({"n": 0})];
//! let report = model.validate(&TraceDoc::behavior(observed).unwrap());
//! assert_eq!(report.validation, Validation::Valid);
//!
//! // A bug in the implementation: the counter skipped a value.
//! let report = model.validate(&TraceDoc::behavior(vec![json!({"n": 0}), json!({"n": 2})]).unwrap());
//! let Validation::Invalid(f) = &report.validation else { panic!() };
//! assert_eq!(f.state, 1);
//! # Ok::<(), dive_api::ApiError>(())
//! ```

mod evaluate;
mod repair;
pub use repair::WordRepair;

use std::path::{Path, PathBuf};
use std::sync::Arc;

pub use dive_eval::{RunMode, SimulationConfig};
pub use dive_trace::mutate::{ControlMode, Mutant};
pub use dive_trace::{
    Check, DEADLOCK_UNSUPPORTED, Ending, Failure, Fault, InitialErrorStage, InitialInvariantClass,
    Report, SimulationRun, State, Trace, TraceDoc, Validation, ValidationRunError,
};
use serde_json::{Value, json};

use dive_runtime::budget::EvaluationControl;

use crate::ApiError;

/// What an undecided report adds when the steps alone replay: the trace is a
/// behavior, and only the claimed violation is open.
pub(crate) const STEPS_CONFIRMED: &str = "; the trace itself is confirmed: it starts in an initial \
     state and every step follows Next, but the violation it claims is not confirmed";

/// What an undecided report adds when the steps do not replay either.
pub(crate) const STEPS_OPEN: &str =
    "; neither the steps of the trace nor the violation it claims is confirmed";

/// Version of the JSON document produced by [`report_json`].
pub const TRACE_SCHEMA_VERSION: u32 = crate::REPORT_SCHEMA_VERSION;

/// How the specification is bound.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TraceOptions {
    /// The predicates that stand in for the configuration's (`--init`,
    /// `--next`), as for the check that wrote the trace.
    pub predicates: dive_config::Predicates,
    /// Explicit recorded external assumptions. Source binding replays exact
    /// operation/argument order without operating-system access. Categories
    /// come from this context; absent inputs never grant host access.
    pub inputs: Option<dive_eval::inputs::RecordedInputs>,
    /// `--compat=tlc`: evaluate with every option at its TLC setting (32-bit
    /// integers, TLC's value order and comparisons). Otherwise dive's
    /// default profile.
    pub compat_tlc: bool,
    /// Explicit independent symmetry/liveness binding policy; omitted selects
    /// `Unreduced`, both profiles' default. No trace annotation supplies this policy.
    pub symmetry_liveness: Option<dive_model::SymmetryLiveness>,
    /// TLC's `-deadlock` flag: the model does not check for deadlock.
    pub no_deadlock: bool,
    /// The checking run's `-seed` and `-fp` index, when known (the TLC
    /// goldens use `-seed 0 -fp 0`): `TLCGet("config")` reports them, and
    /// constant definitions draw from the run's start-up stream (TLC's
    /// seeding under `compat_tlc`, dive's replayable seeding otherwise).
    /// Without them,
    /// startup random operations need a producer host to bind. Native finite
    /// validation independently proves finite source-defined choice support,
    /// rebinding every alternative; it does not reproduce the run's RNG draws.
    /// Deferred domains, register-dependent random prefixes, random ENABLED and
    /// temporal/error-endpoint interactions retain named refusal boundaries.
    pub run: Option<(i64, usize)>,
    /// The kind of run `TLCGet("config")` describes with [`Self::run`]:
    /// model checking by default, or the producing simulation's settings.
    pub run_mode: dive_eval::RunMode,
    /// The worker count `TLCGet("config").worker` reports with
    /// [`Self::run`]; `None` reports the logical count, 1.
    pub run_workers: Option<i64>,
    /// The producing run's `JavaTime` (a trace document's `java_time`,
    /// D-054), which `TLC!JavaTime` evaluates to; `None` refuses it by name.
    pub java_time: Option<u32>,
    /// Modules searched before the standard modules.
    pub library_paths: Vec<PathBuf>,
    /// Modules searched after the standard modules (TLC's classpath).
    pub module_paths: Vec<PathBuf>,
}

/// A specification bound to its configuration, with immutable original inputs
/// for private startup reconstruction on every validation.
#[derive(Debug, Clone)]
pub struct SpecModel {
    model: dive_model::Model,
    model_values: Vec<String>,
    session: dive_trace::Session,
    recipe: dive_model::Recipe,
}

/// The run's `JavaTime` a trace document records: the bound model's value
/// when the specification can read `TLC!JavaTime`
/// ([`dive_model::reads_java_time`]), so documents of other specifications
/// are unchanged (D-054).
pub(crate) fn recorded_java_time(model: &dive_model::Model) -> Option<u32> {
    model
        .reads_java_time
        .then(|| model.evaluator.java_time())
        .flatten()
}

/// The host of a binding that has no run stream but a recorded `JavaTime`:
/// it supplies only that value.
#[derive(Debug)]
struct FixedJavaTime(u32);

impl dive_eval::Host for FixedJavaTime {
    fn java_time(&self) -> Option<u32> {
        Some(self.0)
    }
}

pub(crate) fn make_run_config(
    model: &dive_model::Model,
    seed: i64,
    fp_index: usize,
    opts: &TraceOptions,
) -> dive_eval::RunConfig {
    dive_eval::RunConfig {
        deadlock: model.settings.check_deadlock,
        workers: opts.run_workers.unwrap_or(1),
        seed,
        fingerprint: i64::from_ne_bytes(
            dive_value::fp64::POLYS
                .get(fp_index)
                .copied()
                .unwrap_or(0)
                .to_ne_bytes(),
        ),
        install: std::env::current_exe()
            .map(|path| path.display().to_string())
            .unwrap_or_default(),
        mode: opts.run_mode.clone(),
    }
}

/// Why a model was not loaded for a run.
pub(crate) enum LoadError {
    Api(ApiError),
    /// The run's budget stopped the evaluation of its constants.
    Stopped,
}

impl From<ApiError> for LoadError {
    fn from(error: ApiError) -> Self {
        Self::Api(error)
    }
}

impl LoadError {
    /// The error of a load without a control, which nothing stops.
    fn uncontrolled(self) -> ApiError {
        match self {
            Self::Api(error) => error,
            Self::Stopped => ApiError::Rejected {
                message: "internal error: loading was stopped without a budget".into(),
            },
        }
    }
}

impl SpecModel {
    /// Loads the specification rooted at `spec` and binds it to the
    /// configuration file `cfg`.
    ///
    /// # Errors
    /// [`ApiError::Io`] if a file cannot be read, [`ApiError::Rejected`] if
    /// the specification or configuration has errors, and
    /// [`ApiError::Unsupported`] if dive cannot bind it exactly.
    pub fn load(spec: &Path, cfg: &Path, opts: &TraceOptions) -> Result<Self, ApiError> {
        Self::load_filtered(spec, cfg, opts, None, None, None).map_err(LoadError::uncontrolled)
    }

    /// [`SpecModel::load`] with `invariant` as the only invariant, so a
    /// counterexample to it is not rejected for another invariant that fails
    /// earlier. Constraints still apply.
    pub(crate) fn load_only(
        spec: &Path,
        cfg: &Path,
        opts: &TraceOptions,
        invariant: &str,
    ) -> Result<Self, ApiError> {
        Self::load_filtered(spec, cfg, opts, None, Some(invariant), None)
            .map_err(LoadError::uncontrolled)
    }

    /// [`SpecModel::load`] for a run whose budget `control` watches: it stops
    /// what the binder evaluates.
    pub(crate) fn load_hosted(
        spec: &Path,
        cfg: &Path,
        opts: &TraceOptions,
        host: Option<Arc<dyn dive_eval::Host>>,
        control: Arc<EvaluationControl>,
    ) -> Result<Self, LoadError> {
        Self::load_filtered(spec, cfg, opts, host, None, Some(control))
    }

    fn load_filtered(
        spec: &Path,
        cfg: &Path,
        opts: &TraceOptions,
        host: Option<Arc<dyn dive_eval::Host>>,
        only: Option<&str>,
        control: Option<Arc<EvaluationControl>>,
    ) -> Result<Self, LoadError> {
        let sema = sema_options(opts);
        let shown = spec.display().to_string();
        let analysis = dive_sema::analyze_file(spec, &sema).map_err(|error| ApiError::Io {
            path: shown.clone(),
            error,
        })?;
        let text = std::fs::read(cfg).map_err(|error| ApiError::Io {
            path: cfg.display().to_string(),
            error,
        })?;
        let text = crate::config::with_predicates(text, &opts.predicates, cfg_options(opts))?;
        if !opts.predicates.is_empty()
            && analysis.accepted()
            && let Ok(ir) = dive_ir::lower(&analysis)
        {
            let original = std::fs::read(cfg).map_err(|error| ApiError::Io {
                path: cfg.display().to_string(),
                error,
            })?;
            let profile = if opts.compat_tlc {
                dive_eval::Profile::Tlc
            } else {
                dive_eval::Profile::Dive
            };
            if let Some(feature) =
                crate::config::dropped_fairness(&Arc::new(ir), &original, &opts.predicates, profile)
            {
                return Err(ApiError::Unsupported { feature }.into());
            }
        }
        let (_, parsed) = dive_config::parse_bytes_with(&text, cfg_options(opts));
        Self::bind_hosted(&shown, &analysis, parsed, opts, host, only, control)
    }

    /// Binds specification source text (the root module; others come from
    /// the search path) to configuration text.
    ///
    /// # Errors
    /// As [`SpecModel::load`].
    pub fn from_source(
        file: &str,
        source: &str,
        cfg: &str,
        opts: &TraceOptions,
    ) -> Result<Self, ApiError> {
        let analysis = dive_sema::analyze_source(file, source, &sema_options(opts));
        Self::bind(
            file,
            &analysis,
            dive_config::parse_with(cfg, cfg_options(opts)),
            opts,
        )
    }

    pub(crate) fn bind(
        file: &str,
        analysis: &dive_sema::Analysis,
        cfg: dive_config::ConfigParse,
        opts: &TraceOptions,
    ) -> Result<Self, ApiError> {
        Self::bind_hosted(file, analysis, cfg, opts, None, None, None)
            .map_err(LoadError::uncontrolled)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one ordered startup transaction retains source, host, replay cursor and config ownership"
    )]
    fn bind_hosted(
        file: &str,
        analysis: &dive_sema::Analysis,
        cfg: dive_config::ConfigParse,
        opts: &TraceOptions,
        owned_host: Option<Arc<dyn dive_eval::Host>>,
        only: Option<&str>,
        control: Option<Arc<EvaluationControl>>,
    ) -> Result<Self, LoadError> {
        if owned_host.is_some() && opts.inputs.is_some() {
            return Err(ApiError::Unsupported {
                feature: "owned simulation external input replay is not implemented".into(),
            }
            .into());
        }
        if !analysis.accepted() {
            return Err(ApiError::Rejected {
                message: format!("{file} has errors; `dive analyze` lists them"),
            }
            .into());
        }
        let Some(mut cfg) = cfg.into_config() else {
            return Err(ApiError::Rejected {
                message: "the configuration has errors; `dive parse --config` lists them"
                    .to_owned(),
            }
            .into());
        };
        if let Some(only) = only {
            cfg.invariants.retain(|name| name.text == only);
        }
        let ir = dive_ir::lower(analysis).map_err(|e| ApiError::Unsupported {
            feature: e.to_string(),
        })?;
        let ir = Arc::new(ir);
        dive_eval::validate_ir(&ir).map_err(|error| ApiError::Unsupported {
            feature: error.to_string(),
        })?;
        // A simulation (the only owner of a host here) never fingerprints,
        // views or canonicalizes states, so randomness under VIEW or SYMMETRY
        // needs nothing extra there (ADR 0162); other loads keep the refusal.
        let concrete = owned_host.is_some();
        if !concrete && let Some(feature) = dive_model::transformed_randomness(&ir, &cfg) {
            return Err(ApiError::Unsupported {
                feature: feature.to_owned(),
            }
            .into());
        }
        let mode = if opts.compat_tlc {
            dive_stdlib::random::RandomMode::Tlc
        } else {
            dive_stdlib::random::RandomMode::Dive
        };
        let streams = match opts.run {
            Some((seed, fp_index)) => {
                if fp_index >= dive_value::fp64::POLYS.len() {
                    return Err(ApiError::Rejected {
                        message: format!(
                            "fingerprint polynomial index {fp_index} is out of range (0..{})",
                            dive_value::fp64::POLYS.len()
                        ),
                    }
                    .into());
                }
                Some(dive_stdlib::random::Streams::new(seed, mode))
            }
            None => None,
        };
        let replay = opts
            .inputs
            .as_ref()
            .map(|inputs| dive_eval::inputs::InputReplay::new(inputs.clone()).map(Arc::new))
            .transpose()
            .map_err(|error| ApiError::Unsupported {
                feature: error.message,
            })?;
        let host = streams.map(|s| {
            let host = dive_stdlib::host::RunHost::new(s, None).with_java_time(opts.java_time);
            Arc::new(if let Some(replay) = &replay {
                host.with_inputs(replay.clone())
            } else {
                host
            })
        });
        let mut bind_opts = dive_model::BindOptions {
            no_deadlock: opts.no_deadlock,
            host: owned_host
                .or_else(|| host.clone().map(|h| -> Arc<dyn dive_eval::Host> { h }))
                .or_else(|| {
                    replay
                        .clone()
                        .map(|replay| -> Arc<dyn dive_eval::Host> { replay })
                })
                .or_else(|| {
                    opts.java_time
                        .map(|time| -> Arc<dyn dive_eval::Host> { Arc::new(FixedJavaTime(time)) })
                }),
            ..if opts.compat_tlc {
                dive_model::BindOptions::tlc()
            } else {
                dive_model::BindOptions::dive()
            }
        };
        if let Some(inputs) = &opts.inputs {
            bind_opts.eval.host_access = inputs.grants;
        }
        // Both profiles check symmetry with liveness unreduced unless asked
        // otherwise (D-005), as `dive check` does.
        bind_opts.symmetry_liveness = opts
            .symmetry_liveness
            .unwrap_or(dive_model::SymmetryLiveness::Unreduced);
        let model_values = cfg.model_values.clone();
        let recipe =
            dive_model::Recipe::new(ir.clone(), cfg.clone(), bind_opts.eval, opts.no_deadlock)
                .with_symmetry_liveness(bind_opts.symmetry_liveness);
        let recipe = if concrete {
            recipe.with_concrete_states()
        } else {
            recipe
        };
        let compat_tlc = opts.compat_tlc;
        let bound = on_big_stack(move || {
            let control = control.map(|control| control as Arc<dyn dive_eval::HostControl>);
            match control {
                // Simulation runs on Core, which evaluates the pure constant
                // definitions its roles use only as values when it compiles
                // its plan, as `dive check` binds in the default profile
                // (issue #1142). This model's own evaluator computes them
                // lazily, with the same values, where it needs them.
                Some(control) if concrete => {
                    dive_model::bind_for_core(ir, &cfg, &bind_opts, !compat_tlc, control)
                        .map_err(|failure| failure.error)
                }
                control => dive_model::bind_for_trace_controlled(ir, &cfg, &bind_opts, control),
            }
        })?;
        if let Some(replay) = &replay {
            replay
                .finish_binding()
                .map_err(|error| ApiError::Unsupported {
                    feature: error.message,
                })?;
        }
        let mut run_config = None;
        if let (Ok(model), Some((seed, fp_index))) = (&bound, opts.run) {
            model.evaluator.intern_checker_names();
            let config = make_run_config(model, seed, fp_index, opts);
            model.evaluator.intern_run_config(&config);
            if let Some(host) = &host {
                host.set_config(Some(config.clone()));
            }
            run_config = Some(config);
        }
        match bound {
            Ok(model) => Ok(Self {
                model,
                model_values,
                recipe: recipe.clone(),
                session: {
                    let session = dive_trace::Session::new(
                        recipe.clone(),
                        run_config.or_else(|| {
                            host.as_ref()
                                .and_then(|host| dive_eval::Host::config(&**host))
                        }),
                    )
                    .with_java_time(opts.java_time);
                    if let Some(inputs) = &opts.inputs {
                        session.with_inputs(inputs.clone())
                    } else {
                        session
                    }
                },
            }),
            Err(dive_model::ControlledBindError::Interrupted { .. }) => Err(LoadError::Stopped),
            Err(dive_model::ControlledBindError::Binding(f)) => Err(match &f.error.kind {
                dive_model::ErrorKind::Unsupported { feature } => ApiError::Unsupported {
                    feature: feature.clone(),
                },
                _ => ApiError::Rejected {
                    message: f.error.to_string(),
                },
            }
            .into()),
            Err(error) => Err(ApiError::Rejected {
                message: error.to_string(),
            }
            .into()),
        }
    }

    /// The bound model.
    #[must_use]
    pub fn model(&self) -> &dive_model::Model {
        &self.model
    }

    /// The bound configuration.
    pub(crate) const fn config(&self) -> &dive_config::ModelConfig {
        self.recipe.config()
    }

    /// Private feasibility runtime: fixed inputs, fresh names/caches and no ASSUMEs.
    pub(crate) fn preparation_model(
        &self,
        seed: i64,
        mode: dive_stdlib::random::RandomMode,
        control: Arc<dyn dive_eval::HostControl>,
    ) -> Result<dive_model::Model, String> {
        let host = Arc::new(
            dive_stdlib::host::RunHost::new(dive_stdlib::random::Streams::new(seed, mode), None)
                .with_java_time(self.model.evaluator.java_time()),
        );
        // Core compiles its plan from this model, so in the default profile
        // it evaluates the pure constant definitions its roles use only as
        // values, as `dive check` does (issue #1142).
        let model = on_big_stack(|| {
            if mode == dive_stdlib::random::RandomMode::Dive {
                self.recipe
                    .bind_next_fallible_for_core(host.clone(), Some(control))
            } else {
                self.recipe.bind_next_fallible(host.clone(), Some(control))
            }
        })
        .map_err(|error| error.to_string())?
        .map_err(|error| error.to_string())?;
        if let Some(config) = self.model.evaluator.host().and_then(|host| host.config()) {
            model.evaluator.intern_checker_names();
            model.evaluator.intern_run_config(&config);
            host.set_config(Some(config));
        }
        Ok(model)
    }

    /// The configuration's model value names.
    #[must_use]
    pub fn model_values(&self) -> &[String] {
        &self.model_values
    }

    /// Validates a trace document (either format). A TLC document needs its
    /// ending set ([`TraceDoc::with_ending`]).
    #[must_use]
    pub fn validate(&self, doc: &TraceDoc) -> Report {
        self.read(doc).0
    }

    /// Replays a finite mode's native word on a fresh source-bound runtime
    /// under the caller's existing run control.
    pub(crate) fn validate_mode(
        &self,
        doc: &TraceDoc,
        control: Arc<dyn dive_eval::HostControl>,
    ) -> Result<Report, ValidationRunError> {
        on_big_stack(|| {
            self.session
                .read_controlled(doc, control)
                .map(|(report, _)| report)
        })
        .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// [`Self::validate_mode`] of a finite word whose states `states`
    /// produces one at a time (`dive_trace::stream`).
    pub(crate) fn validate_source(
        &self,
        header: &TraceDoc,
        states: &dyn dive_trace::stream::StateSource,
        control: Arc<dyn dive_eval::HostControl>,
    ) -> Result<Report, ValidationRunError> {
        on_big_stack(|| self.session.read_controlled_source(header, states, control))
            .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Validates a simulation word whose states `states` produces one at a
    /// time (`dive_trace::stream`), so the word is never held as JSON. A
    /// behavior is checked as a finite sample, a simulation deadlock or
    /// terminal word as a state with no successor inside the model's
    /// constraints, and a violation by the ordinary finite check.
    pub(crate) fn validate_sample_source(
        &self,
        header: &TraceDoc,
        states: &dyn dive_trace::stream::StateSource,
        control: Arc<dyn dive_eval::HostControl>,
    ) -> Result<Report, ValidationRunError> {
        on_big_stack(|| {
            self.session
                .read_sampled_source(header, states, Some(control))
        })
        .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Validates a simulated word whose ending claims an evaluation error in
    /// its last state.
    pub(crate) fn validate_error_claim(
        &self,
        doc: &TraceDoc,
        control: Arc<dyn dive_eval::HostControl>,
    ) -> Result<Report, ValidationRunError> {
        on_big_stack(|| self.session.read_safety(doc, control))
            .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Validates the prefix of a simulation that an evaluation error ended on
    /// the step out of its last state, and that the step has such an error.
    pub(crate) fn validate_sample_error_source(
        &self,
        header: &TraceDoc,
        states: &dyn dive_trace::stream::StateSource,
        control: Arc<dyn dive_eval::HostControl>,
    ) -> Result<Report, ValidationRunError> {
        on_big_stack(|| {
            self.session
                .read_sampled_error_source(header, states, Some(control))
        })
        .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Independently checks every finite sampled row, including configured
    /// constraints, invariants and implied finite properties, on fresh source.
    /// Unlike ordinary behavior validity, this operation rejects a prefix that
    /// passed a deciding safety violation. It proves no exhaustive result.
    /// A `deadlock` ending is checked as a simulation deadlock: no successor
    /// of the last state satisfies every constraint. A `terminal` ending is
    /// checked the same way, with deadlock checking off.
    ///
    /// ```no_run
    /// # fn sample(source: &dive_api::trace::SpecModel,
    /// # word: &dive_api::trace::TraceDoc)
    /// # -> Result<(), dive_api::trace::ValidationRunError> {
    /// let report = source.try_validate_sample(word)?;
    /// # let _ = report; Ok(()) }
    /// ```
    ///
    /// # Errors
    /// Typed interruption, resource exhaustion or isolated validation failure.
    pub fn try_validate_sample(&self, doc: &TraceDoc) -> Result<Report, ValidationRunError> {
        on_big_stack(|| {
            if matches!(doc.ending, Some(Ending::Deadlock | Ending::Terminal)) {
                self.session.read_sampled_deadlock(doc, None)
            } else {
                self.session.read_sampled(doc, None)
            }
            .map(|(report, _)| report)
        })
        .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Validates a trace document and also returns the trace as read (see
    /// [`dive_trace::validate_doc`]).
    #[must_use]
    pub fn read(&self, doc: &TraceDoc) -> (Report, Option<Trace>) {
        on_big_stack(|| {
            let (report, plain) = self.session.read(doc);
            let trace = plain.and_then(|doc| Trace::decode(&self.model, &doc).ok());
            (report, trace)
        })
        .unwrap_or_else(|e| (thread_failed(&e, doc.states.len()), None))
    }

    /// Validates with resource/execution exceptions outside the report.
    /// Endpoint documents require this fallible entrypoint; no resource failure
    /// is relabeled as a completed unsupported validation result.
    ///
    /// ```no_run
    /// # fn check(model: &dive_api::trace::SpecModel, doc: &dive_api::trace::TraceDoc)
    /// # -> Result<(), dive_api::trace::ValidationRunError> {
    /// let report = model.try_validate(doc)?;
    /// # let _ = report; Ok(()) }
    /// ```
    ///
    /// # Errors
    /// Resource exhaustion, typed interruption, control conflict or isolated
    /// thread failure; in each case there is no completed validation report.
    pub fn try_validate(&self, doc: &TraceDoc) -> Result<Report, ValidationRunError> {
        self.try_read(doc).map(|(report, _)| report)
    }

    /// Reads through fresh private source reconstruction with fallible transport.
    /// Other document forms retain their existing reading semantics.
    ///
    /// # Errors
    /// As [`Self::try_validate`].
    pub fn try_read(&self, doc: &TraceDoc) -> Result<(Report, Option<Trace>), ValidationRunError> {
        if !matches!(
            doc.ending,
            Some(
                Ending::TemporalStateError { .. }
                    | Ending::TableauSuccessorError { .. }
                    | Ending::InitialTemporalError { .. }
                    | Ending::TemporalSourceError { .. }
                    | Ending::NextStateError { .. }
                    | Ending::EvaluationError { .. }
                    | Ending::ViewSourceError { .. }
                    | Ending::CandidateStateError { .. }
                    | Ending::PartialNext { .. }
                    | Ending::PartialInit { .. }
            )
        ) {
            return Ok(self.read(doc));
        }
        on_big_stack(|| {
            let (report, plain) = self.session.try_read(doc)?;
            let trace = plain.and_then(|doc| Trace::decode(&self.model, &doc).ok());
            Ok((report, trace))
        })
        .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Validates a named invariant-error word and separately reconstructs its
    /// actual first-Init diagnostic classification on a fresh private runtime.
    /// A valid word alone does not grant a deciding-wrapper certificate.
    ///
    /// ```no_run
    /// # fn check(model: &dive_api::trace::SpecModel, doc: &dive_api::trace::TraceDoc)
    /// # -> Result<(), dive_api::trace::ValidationRunError> {
    /// let (word, class) = model.initial_invariant_class(doc, None)?;
    /// if let Some(class) = class {
    ///     assert_eq!(class.deciding_code(), 2147);
    /// }
    /// # let _ = word; Ok(()) }
    /// ```
    ///
    /// # Errors
    /// Resource exhaustion, actual host interruption, control conflict or
    /// isolated thread failure; no completed class proof is returned then.
    pub fn initial_invariant_class(
        &self,
        doc: &TraceDoc,
        control: Option<Arc<dyn dive_eval::HostControl>>,
    ) -> Result<(Report, Option<dive_trace::InitialInvariantClass>), ValidationRunError> {
        on_big_stack(|| self.session.initial_invariant_class(doc, control))
            .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Validates a named successor invariant error and separately executes its
    /// bounded Init/source admission and diagnostic lifecycle on a fresh runtime.
    /// Ordinary word validity alone grants no diagnostic identity.
    ///
    /// # Errors
    /// Actual interruption, resource/internal failure, control or thread failure.
    pub fn invariant_error_class(
        &self,
        doc: &TraceDoc,
        control: Option<Arc<dyn dive_eval::HostControl>>,
    ) -> Result<(Report, Option<dive_trace::InvariantErrorClass>), ValidationRunError> {
        on_big_stack(|| self.session.invariant_error_class(doc, control))
            .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Independently reconstructs the actual first initial error stage on a
    /// fresh source-bound runtime. Header fields do not select this route.
    /// An invariant-receiver stage still needs its auxiliary word and separate
    /// [`Self::initial_invariant_class`] proof before a wrapper is established.
    ///
    /// # Errors
    /// Actual interruption, resource, binding, control or isolated-thread failure.
    pub fn initial_error_stage(
        &self,
        control: Option<Arc<dyn dive_eval::HostControl>>,
    ) -> Result<(Report, Option<dive_trace::InitialErrorStage>), ValidationRunError> {
        on_big_stack(|| self.session.initial_error_stage(control))
            .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?
    }

    /// Validates a trace already read against this model.
    #[must_use]
    pub fn validate_trace(&self, trace: &Trace) -> Report {
        on_big_stack(|| {
            // Preserve the typed-input ownership guard before transport by text.
            for state in &trace.states {
                for value in state.iter().flatten() {
                    if let Err(error) = value.validate_names(&self.model.names) {
                        return thread_failed(
                            &ApiError::Unsupported {
                                feature: error.to_string(),
                            },
                            trace.states.len(),
                        );
                    }
                }
            }
            match trace.to_doc(&self.model) {
                Ok(doc) => self.session.read(&doc).0,
                Err(message) => thread_failed(&ApiError::Rejected { message }, trace.states.len()),
            }
        })
        .unwrap_or_else(|e| thread_failed(&e, trace.states.len()))
    }

    /// The by-construction invalid mutants of a valid shortest trace
    /// ([`dive_trace::mutate`]): negative controls, without random redraws.
    #[must_use]
    pub fn mutants(&self, trace: &Trace) -> Vec<Mutant> {
        self.mutants_with_mode(trace, ControlMode::ShortestBfs)
    }

    /// The invalid-by-construction mutants supported by the known valid
    /// counterexample's explicit producer contract. This does not infer
    /// shortestness or explore alternative paths.
    #[must_use]
    pub fn mutants_with_mode(&self, trace: &Trace, mode: ControlMode) -> Vec<Mutant> {
        on_big_stack(|| dive_trace::mutate::mutants_with_mode(&self.model, trace, mode))
            .unwrap_or_default()
    }

    /// `state` as TLC prints it in a counterexample: `x = v`, or one
    /// `/\ x = v` line for each of several variables in TLC's order.
    ///
    /// ```no_run
    /// # fn show(model: &dive_api::trace::SpecModel, trace: &dive_api::trace::Trace) {
    /// for state in &trace.states {
    ///     println!("{}", model.state_text(state));
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn state_text(&self, state: &State) -> String {
        crate::core_ending::state_text(&self.model, state)
    }

    /// The trace in dive's format.
    ///
    /// # Errors
    /// If a value has no JSON form.
    pub fn to_doc(&self, trace: &Trace) -> Result<TraceDoc, ApiError> {
        trace
            .to_doc(&self.model)
            .map_err(|message| ApiError::Rejected { message })
    }
}

/// How the checked run's profile reads the cfg file.
fn cfg_options(opts: &TraceOptions) -> dive_config::Options {
    if opts.compat_tlc {
        dive_config::Options::tlc()
    } else {
        dive_config::Options::dive()
    }
}

fn sema_options(opts: &TraceOptions) -> dive_sema::Options {
    dive_sema::Options {
        search: dive_sema::SearchPath {
            library_paths: opts.library_paths.clone(),
            after_standard: opts.module_paths.clone(),
        },
        ..dive_sema::Options::default()
    }
}

fn thread_failed(e: &ApiError, length: usize) -> Report {
    broken(format!("internal error: {e}"), length)
}

/// The report of a replay that met `text`, a bug in dive itself.
fn broken(text: String, length: usize) -> Report {
    Report {
        validation: Validation::Unsupported(text.clone()),
        notes: Vec::new(),
        length,
        fault: Some(dive_trace::Fault::Bug(text)),
    }
}

/// Runs `f` on a thread with the evaluator's recommended stack.
pub(crate) fn finite_witness(
    model: &SpecModel,
    states: &[dive_eval::next::StateVals],
    kind: &str,
    (name, occurrence): (Option<&str>, Option<usize>),
    budget: &dive_runtime::budget::Budget,
    control: std::sync::Arc<dyn dive_eval::HostControl>,
) -> Result<(TraceDoc, crate::trace::Report), String> {
    let mut objects = Vec::new();
    for state in states {
        if budget.poll() != Ok(None) {
            return Err("run budget exhausted during finite witness serialization".to_owned());
        }
        let mut object = serde_json::Map::new();
        for (var, value) in model.model().ir.vars().iter().zip(state.iter()) {
            let value = value
                .as_ref()
                .ok_or_else(|| "incomplete finite witness state".to_owned())?;
            object.insert(
                model.model().ir.decl(*var).name.clone(),
                dive_trace::value_json::to_json(value, model.model().evaluator.options().ctx)?,
            );
        }
        objects.push(Value::Object(object));
    }
    let ending = match kind {
        "invariant" => Ending::Invariant(name.unwrap_or_default().to_owned()),
        "property" => Ending::Property(name.unwrap_or_default().to_owned()),
        _ => Ending::Deadlock,
    };
    let document = TraceDoc::behavior(objects)?
        .with_ending(ending)
        .with_occurrence(occurrence)
        .with_java_time(recorded_java_time(model.model()));
    let validation = match model.validate_mode(&document, control) {
        Ok(report) => report,
        Err(error) if error.is_fault() => broken(error.to_string(), states.len()),
        Err(error) => return Err(error.to_string()),
    };
    #[cfg(test)]
    let validation = finite_witness_tests::REPLAY.take().unwrap_or(validation);
    Ok((document, validation))
}

pub(crate) fn on_big_stack<T: Send>(f: impl FnOnce() -> T + Send) -> Result<T, ApiError> {
    std::thread::scope(|s| {
        dive_core::spawn_worker(s, f)
            .ok()
            .and_then(|h| h.join().ok())
    })
    .ok_or_else(|| ApiError::Unsupported {
        feature: "internal error: the evaluation thread could not run or panicked".to_owned(),
    })
}

/// The JSON report of a validation, as `dive validate-trace --output json`
/// prints it.
#[must_use]
pub fn report_json(report: &Report) -> Value {
    let mut j = json!({
        "schema_version": TRACE_SCHEMA_VERSION,
        "command": "validate-trace",
        "result": report.validation.kind(),
        "length": report.length,
        "notes": report.notes,
    });
    match &report.validation {
        Validation::Invalid(f) => {
            j["failure"] = json!({"state": f.state, "check": f.check.name(), "detail": f.detail});
        }
        Validation::Unsupported(u) => j["unsupported"] = Value::from(u.as_str()),
        // Valid: the result kind says everything.
        _ => {}
    }
    j
}

/// The report in a human-readable form.
#[must_use]
pub fn render_report(report: &Report) -> String {
    use std::fmt::Write as _;
    let mut s = match &report.validation {
        Validation::Valid => format!("valid: the {}-state trace validates\n", report.length),
        Validation::Invalid(f) => format!(
            "invalid: state {} of {} (numbered from 1, as TLC prints traces), check `{}`: {}\n",
            f.state + 1,
            report.length,
            f.check.name(),
            f.detail
        ),
        Validation::Unsupported(u) => format!("unsupported: {u}\n"),
        other => format!("{}\n", other.kind()),
    };
    for n in &report.notes {
        let _ = writeln!(s, "note: {n}");
    }
    s
}

/// The result of running the validator's controls on one counterexample
/// known to be valid (TLC's, or dive's): the positive control, and every
/// by-construction mutant.
#[derive(Debug, Clone)]
pub struct Controls {
    /// The original trace's report.
    pub positive: Report,
    /// The trace as read, written in dive's format and validated again: it
    /// must agree with the positive control.
    pub dive_format: Option<Validation>,
    /// Each mutant's name and verdict. Every one must be invalid.
    pub mutants: Vec<(String, Validation)>,
}

impl Controls {
    /// Whether the positive control validated: `valid`, or, for a deadlock,
    /// every check but the unverifiable claim.
    #[must_use]
    pub fn positive_ok(&self) -> bool {
        match &self.positive.validation {
            Validation::Valid => true,
            Validation::Unsupported(u) => u == dive_trace::DEADLOCK_UNSUPPORTED,
            _ => false,
        }
    }

    /// Every failed control, described.
    #[must_use]
    pub fn failures(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.positive_ok() {
            out.push(format!(
                "positive control: {}",
                render_report(&self.positive).trim_end()
            ));
        }
        if let Some(v) = &self.dive_format
            && *v != self.positive.validation
        {
            out.push(format!(
                "the trace in dive's format gives {}, not {}",
                v.kind(),
                self.positive.validation.kind()
            ));
        }
        if self.mutants.is_empty() {
            out.push("no negative controls generated".to_owned());
        }
        for (name, v) in &self.mutants {
            if !matches!(v, Validation::Invalid(_)) {
                out.push(format!("mutant {name} is not rejected: {}", v.kind()));
            }
        }
        out
    }
}

impl SpecModel {
    /// Runs the controls on a known valid shortest BFS counterexample.
    ///
    /// Compatibility wrapper for [`Self::controls_with_mode`] with
    /// [`ControlMode::ShortestBfs`]. Other producers must select their mode
    /// explicitly.
    #[must_use]
    pub fn controls(&self, doc: &TraceDoc) -> Controls {
        self.controls_with_mode(doc, ControlMode::ShortestBfs)
    }

    /// Runs positive, document round-trip and negative controls using the
    /// known valid counterexample's explicit producer contract. Every
    /// generated mutant must be invalid both directly and through dive's
    /// format; an empty negative suite receives no coverage credit.
    ///
    /// ```
    /// use dive_api::trace::{ControlMode, Ending, SpecModel, TraceDoc, TraceOptions};
    /// use serde_json::json;
    ///
    /// let model = SpecModel::from_source("Loop.tla",
    ///     "---- MODULE Loop ----\nVARIABLE x\nInit == x=0\nNext == x'=0 \\/ x'=1\nInv == x=0\n====\n",
    ///     "INIT Init\nNEXT Next\nINVARIANT Inv\n", &TraceOptions::default())?;
    /// let doc = TraceDoc::behavior(vec![json!({"x":0}), json!({"x":0}), json!({"x":1})])?
    ///     .with_ending(Ending::Invariant("Inv".to_owned()));
    /// let controls = model.controls_with_mode(&doc, ControlMode::Counterexample);
    /// assert!(controls.failures().is_empty());
    /// let (_, trace) = model.read(&doc);
    /// let mutants = model.mutants_with_mode(&trace.ok_or("trace missing")?, ControlMode::Counterexample);
    /// assert_eq!(mutants.len(), 3);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[must_use]
    pub fn controls_with_mode(&self, doc: &TraceDoc, mode: ControlMode) -> Controls {
        let (positive, trace) = self.read(doc);
        let mut mutants = Vec::new();
        let mut dive_format = None;
        if let Some(trace) = trace.filter(|_| {
            matches!(
                positive.validation,
                Validation::Valid | Validation::Unsupported(_)
            )
        }) {
            dive_format = Some(match self.to_doc(&trace) {
                Ok(d) => self.validate(&d).validation,
                Err(e) => Validation::Unsupported(e.to_string()),
            });
            for m in self.mutants_with_mode(&trace, mode) {
                let direct = self.validate_trace(&m.trace).validation;
                let via_format = match self.to_doc(&m.trace) {
                    Ok(d) => self.validate(&d).validation,
                    Err(e) => Validation::Unsupported(e.to_string()),
                };
                let v = if matches!(direct, Validation::Invalid(_)) {
                    via_format
                } else {
                    direct
                };
                mutants.push((m.name, v));
            }
        }
        Controls {
            positive,
            dive_format,
            mutants,
        }
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "test fixtures")]
mod finite_witness_tests {
    use super::{Report, Validation, broken};
    use std::cell::RefCell;

    thread_local! {
        /// What the next replay of a finite witness on this thread returns.
        pub(super) static REPLAY: RefCell<Option<Report>> = const { RefCell::new(None) };
    }

    /// `--path-bound` and `--dfid` end in 4 when the replay of their witness
    /// meets a bug in dive, and refuse one that it cannot decide (#2566).
    #[test]
    fn a_bug_in_the_replay_of_a_finite_witness_is_an_internal_error() {
        let directory =
            std::env::temp_dir().join(format!("dive-witness-replay-{}", std::process::id()));
        std::fs::create_dir_all(&directory).expect("directory");
        let file = directory.join("M.tla");
        let source = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2\n====\n";
        std::fs::write(&file, source).expect("module");
        std::fs::write(
            file.with_extension("cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .expect("configuration");
        let bounded = || {
            let request = crate::bounded::Request {
                file: file.clone(),
                path_bound: 3,
                ..crate::bounded::Request::default()
            };
            let report = crate::bounded::check_file(&request).expect("report");
            (report.exit_status(), report.to_json().clone())
        };
        let dfid = || {
            let request = crate::dfid::DfidRequest {
                file: file.clone(),
                max_level: 5,
                seed: Some(0),
                ..crate::dfid::DfidRequest::default()
            };
            let report = crate::dfid::dfid_file(&request).expect("report");
            (report.exit_status(), report.to_json())
        };
        let text = "a slot";
        let undecided = Report {
            validation: Validation::Unsupported(text.to_owned()),
            notes: Vec::new(),
            length: 3,
            fault: None,
        };
        let rejected = Report {
            validation: Validation::Invalid(super::Failure {
                state: 1,
                check: super::Check::Next,
                detail: text.to_owned(),
            }),
            ..undecided.clone()
        };
        for (replay, exit, result) in [
            (None, 10, None),
            (Some(rejected), 4, Some("internal-error")),
            (Some(broken(text.to_owned(), 3)), 4, Some("internal-error")),
            (Some(undecided), 3, Some("unsupported")),
        ] {
            for (name, run) in [
                ("bounded", &bounded as &dyn Fn() -> (u8, serde_json::Value)),
                ("dfid", &dfid),
            ] {
                REPLAY.set(replay.clone());
                let (code, document) = run();
                assert!(REPLAY.take().is_none(), "{name}: not replayed");
                assert_eq!(code, exit, "{name}: {document}");
                if let Some(result) = result {
                    assert_eq!(document["result"], result, "{name}: {document}");
                    let message = document["message"].as_str().expect("message");
                    assert!(
                        message.contains(text) || message.contains("rejected the"),
                        "{name}: {message}"
                    );
                }
            }
        }
        let _ = std::fs::remove_dir_all(&directory);
    }
}
