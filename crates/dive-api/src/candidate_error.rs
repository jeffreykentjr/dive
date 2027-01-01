//! Candidate classification requires actual controlled diagnostic-word replay.

use std::sync::Arc;

use dive_eval::HostControl;
use dive_runtime::budget::{EvaluationControl, Phase as BudgetPhase};
use dive_runtime::{CheckOptions, CheckResult, Verdict};
use dive_trace::{CandidateStateEndpoint, Session, TraceDoc, Validation, ValidationRunError};

use super::{CheckReport, Phase};

pub(super) fn certify(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) {
    let Some(endpoint) = report.candidate_error_endpoint.as_ref() else {
        return;
    };
    let Phase::Checked(result) = &report.phase else {
        return;
    };
    let validation = verify(result, endpoint, ir, config, options);
    if let Err(verdict) = validation {
        report.candidate_error_endpoint = None;
        if place_confirmed(report, ir, config, options, &verdict) {
            return;
        }
        let Phase::Checked(result) = &mut report.phase else {
            return;
        };
        if let Verdict::EvaluationError { site, cause, .. } = &result.verdict {
            result.notes.push(format!(
                "Evaluation error ({}) in the {} check, whose replay did not confirm it: {}",
                cause.ec().name(),
                site.name(),
                cause.message()
            ));
        }
        result.verdict = verdict;
        result.counterexample = None;
        result.tlc_prints_stats = false;
    } else {
        report.replay = Some(super::replay::Replay::Valid);
    }
}

pub(super) fn certify_view(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) {
    let Some(endpoint) = report.view_error_endpoint.as_ref() else {
        return;
    };
    let Phase::Checked(result) = &report.phase else {
        return;
    };
    let verification =
        (|| {
            let control = EvaluationControl::new(&options.budget, BudgetPhase::Validation)
                .map_err(|error| Verdict::InternalError {
                    message: error.to_string(),
                })?;
            checkpoint(&control)?;
            let path = result
                .counterexample
                .as_ref()
                .ok_or_else(|| unsupported("VIEW source word absent"))?;
            let wire = super::trace_doc(
                result,
                &path.states,
                options.eval.ctx,
                super::Endpoints {
                    view: Some(endpoint),
                    ..Default::default()
                },
            )
            .map_err(unsupported)?;
            verify_document(&wire, ir, config, options, &control)
        })();
    if let Err(verdict) = verification {
        report.view_error_endpoint = None;
        if place_confirmed(report, ir, config, options, &verdict) {
            return;
        }
        let Phase::Checked(result) = &mut report.phase else {
            return;
        };
        result.notes.push(format!(
            "Evaluation error in the VIEW, whose replay did not confirm it: {}",
            result.verdict
        ));
        result.verdict = verdict;
        result.counterexample = None;
        result.tlc_prints_stats = false;
    } else {
        report.replay = Some(super::replay::Replay::Valid);
    }
}

/// Whether the validator decides, without the order of the search, an error
/// whose ordered replay ended in `refusal`. TLC's class for it stays unproved
/// (D-061), so `--compat=tlc` keeps the refusal.
fn place_confirmed(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    refusal: &Verdict,
) -> bool {
    if report.profile == dive_eval::Profile::Tlc
        || !matches!(refusal, Verdict::Unsupported { .. })
        || !super::replay::confirm_place(report, ir, config, options)
    {
        return false;
    }
    if let Phase::Checked(result) = &mut report.phase
        && let Verdict::EvaluationError { verified, .. } = &mut result.verdict
    {
        *verified = false;
    }
    true
}

/// The most states of a word whose class is worth proving: the ordered replay
/// keeps at most 64 states and the word's last one.
const CLASS_STATES: usize = 65;

/// Certify a successor invariant error's named word, and its deciding class
/// where that is cheap.
///
/// The claim is that every step of the word is valid and the invariant raises
/// the reported error in its last state. Ordinary independent validation, as
/// `dive validate-trace` runs it, decides that for a state space of any size.
/// A word it rejects is an internal error.
///
/// Which class TLC prints also depends on the order of its search. A verified
/// class stays verified only if fresh ordered diagnostic replay reproduces it.
/// That replay is bounded, and it does not model every TLC diagnostic wrapper
/// (a tuple error it classifies as 2103 is TLC's 2147), so it never promotes
/// an unverified class, and what it cannot prove says nothing about the word
/// (D-061).
///
/// When validation cannot check the word, an error whose class the search
/// itself could not verify is published without it, and any other is refused.
pub(super) fn certify_invariant(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) {
    let Phase::Checked(result) = &report.phase else {
        return;
    };
    let Verdict::EvaluationError {
        site: dive_runtime::ErrorSite::Invariant,
        reported: 2111,
        code,
        verified,
        ..
    } = &result.verdict
    else {
        return;
    };
    let (deciding, verified) = (*code, *verified);
    let verification =
        (|| {
            let control = EvaluationControl::new(&options.budget, BudgetPhase::Validation)
                .map_err(|error| Verdict::InternalError {
                    message: error.to_string(),
                })?;
            checkpoint(&control)?;
            let path = result
                .counterexample
                .as_ref()
                .ok_or_else(|| unsupported("named invariant word absent"))?;
            let wire = super::trace_doc(
                result,
                &path.states,
                options.eval.ctx,
                super::Endpoints::default(),
            )
            .map_err(unsupported)?;
            let document = TraceDoc::from_json(&wire).map_err(unsupported)?;
            let recipe = dive_model::Recipe::new(
                ir.clone(),
                config.clone(),
                options.eval,
                options.no_deadlock,
            )
            .with_symmetry_liveness(options.symmetry_liveness);
            if verified
                && document.states.len() <= CLASS_STATES
                && class_proved(&document, recipe.clone(), options, deciding, &control)?
            {
                return Ok(Word::Classified);
            }
            match validate_document(&document, recipe, options, &control)? {
                Checked::Read(Validation::Valid) => Ok(Word::Valid),
                Checked::Read(Validation::Unsupported(reason)) if !verified => {
                    Ok(Word::Withheld(reason))
                }
                Checked::Broken(why) => Ok(Word::Broken(why)),
                Checked::Read(open) => Err(unsupported(format!(
                    "independent validation cannot read the invariant error word: {open}"
                ))),
            }
        })();
    let Phase::Checked(result) = &mut report.phase else {
        return;
    };
    let valid = matches!(verification, Ok(Word::Valid | Word::Classified));
    publish(result, verification);
    if valid {
        report.replay = Some(super::replay::Replay::Valid);
    }
}

/// Whether ordered diagnostic replay proves that TLC reports the invariant
/// error of `document` with the class `deciding`.
fn class_proved(
    document: &TraceDoc,
    recipe: dive_model::Recipe,
    options: &CheckOptions,
    deciding: u32,
    control: &Arc<EvaluationControl>,
) -> Result<bool, Verdict> {
    let replayed = std::thread::scope(|scope| {
        dive_core::spawn_worker(scope, || {
            Session::new(recipe, Some(run_config(options)))
                .with_java_time(options.java_time)
                .invariant_error_class(document, Some(control.clone()))
        })
        .map_err(|error| Verdict::InternalError {
            message: error.to_string(),
        })?
        .join()
        .map_err(|_| Verdict::InternalError {
            message: "invariant diagnostic validation thread panicked".into(),
        })
    })?;
    checkpoint(control)?;
    match replayed {
        Ok((report, class)) => Ok(report.validation.is_valid()
            && class.is_some_and(|class| {
                class.reported_code() == 2111 && class.deciding_code() == deciding
            })),
        Err(error) => Err(failed(control, error)),
    }
}

/// Apply what independent validation established to the published result.
fn publish(result: &mut CheckResult, verification: Result<Word, Verdict>) {
    match verification {
        Ok(Word::Classified) => {}
        Ok(Word::Valid) => {
            if let Verdict::EvaluationError { verified, .. } = &mut result.verdict {
                *verified = false;
            }
        }
        Ok(Word::Withheld(reason)) => {
            result.notes.push(format!(
                "Counterexample withheld: independent validation cannot check it: {reason}"
            ));
            result.counterexample = None;
        }
        // The word is kept for the bug report.
        Ok(Word::Broken(bug)) => {
            result.verdict = Verdict::InternalError {
                message: format!(
                    "the search reported an evaluation error, but independent validation of its counterexample failed: {bug}"
                ),
            };
            result.tlc_prints_stats = false;
        }
        Err(verdict) => {
            result.notes.push(format!(
                "Evaluation error in the invariant, whose replay did not confirm it: {}",
                result.verdict
            ));
            result.verdict = verdict;
            result.counterexample = None;
            result.tlc_prints_stats = false;
        }
    }
}

/// What independent validation established about an invariant error word.
enum Word {
    /// The word validates, and TLC's class for its error is proved.
    Classified,
    /// The word validates.
    Valid,
    /// The validator cannot check the word, so it is not published.
    Withheld(String),
    /// [`broken`].
    Broken(String),
}

/// What the ordinary validator made of a word.
enum Checked {
    Read(Validation),
    /// [`broken`].
    Broken(String),
}

/// Why the replay of a word shows a bug in dive: the validator or the
/// evaluator reports one in itself, or the replay contradicts the search.
fn broken(report: &dive_trace::Report) -> Option<String> {
    match report.bug() {
        Some(bug) => Some(bug.to_owned()),
        None => report.contradicts().then(|| report.validation.to_string()),
    }
}

/// Ordinary independent validation of `document`, as `dive validate-trace`
/// runs it, under `control`.
fn validate_document(
    document: &TraceDoc,
    recipe: dive_model::Recipe,
    options: &CheckOptions,
    control: &Arc<EvaluationControl>,
) -> Result<Checked, Verdict> {
    checkpoint(control)?;
    let validation = std::thread::scope(|scope| {
        dive_core::spawn_worker(scope, || {
            Session::new(recipe, Some(run_config(options))).read_safety(document, control.clone())
        })
        .map_err(|error| Verdict::InternalError {
            message: format!("could not start invariant word validation: {error}"),
        })?
        .join()
        .map_err(|_| Verdict::InternalError {
            message: "invariant word validation thread panicked".into(),
        })
    })?;
    match validation {
        Ok(report) => {
            checkpoint(control)?;
            Ok(match broken(&report) {
                Some(why) => Checked::Broken(why),
                None => Checked::Read(report.validation),
            })
        }
        Err(error) => Err(failed(control, error)),
    }
}

fn unsupported(detail: impl std::fmt::Display) -> Verdict {
    Verdict::Unsupported {
        feature: format!("candidate primary/diagnostic lifecycle is unproved: {detail}"),
    }
}

fn checkpoint(control: &EvaluationControl) -> Result<(), Verdict> {
    control.check().map_err(|interrupted| {
        control
            .verdict(&dive_eval::EvalError::interrupted(interrupted))
            .unwrap_or_else(|| Verdict::InternalError {
                message: "candidate validation interruption lacks this run's exhausted budget"
                    .into(),
            })
    })
}

/// Confirms a temporal property's error on an initial state (#1716) on a
/// freshly bound model, through dive-trace's own reading of the properties,
/// or refuses it by name.
pub(super) fn certify_initial_temporal(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) {
    let Phase::Checked(result) = &report.phase else {
        return;
    };
    let Verdict::EvaluationError {
        site: dive_runtime::ErrorSite::InitialTemporal,
        cause,
        ..
    } = &result.verdict
    else {
        return;
    };
    let refuse = |detail: String| Verdict::Unsupported {
        feature: format!(
            "a temporal property's error on an initial state that independent validation does not confirm: {detail}"
        ),
    };
    let verification = (|| {
        let control =
            EvaluationControl::new(&options.budget, BudgetPhase::Validation).map_err(|error| {
                Verdict::InternalError {
                    message: error.to_string(),
                }
            })?;
        checkpoint(&control)?;
        let Some([state]) = result
            .diagnostic_witness
            .as_ref()
            .map(dive_runtime::DiagnosticWitness::states)
        else {
            return Err(refuse("the initial state is missing".into()));
        };
        let endpoint = dive_trace::TemporalStateEndpoint::from_initial_error(ir, cause)
            .ok_or_else(|| {
                refuse(format!(
                    "{} has no source dive-trace replays",
                    cause.ec().name()
                ))
            })?;
        let mut values = serde_json::Map::new();
        for (name, value) in result.var_names.iter().zip(&state.values) {
            let value = dive_trace::value_json::to_json(value, options.eval.ctx).map_err(refuse)?;
            values.insert(name.clone(), value);
        }
        let document = TraceDoc {
            variables: result.var_names.clone(),
            states: vec![values],
            labels: vec![None],
            ending: Some(dive_trace::Ending::InitialTemporalError {
                ec: cause.ec().name().to_owned(),
                endpoint,
            }),
            length: Some(1),
            source: dive_trace::Source::Dive,
            properties: Vec::new(),
            occurrence: None,
            concrete_closure: false,
            shift: None,
            trace_number: None,
            view_closure: false,
            unevaluated: Vec::new(),
            simulation: false,
            witnesses: Vec::new(),
            draws: Vec::new(),
            startup_draws: Vec::new(),
            ending_draws: Vec::new(),
            run: None,
            // Validation below runs with this run's `JavaTime`.
            java_time: None,
        };
        let wire = document.to_json();
        verify_document(&wire, ir, config, options, &control).map_err(|verdict| match verdict {
            Verdict::Unsupported { feature } => refuse(feature),
            other => other,
        })?;
        Ok(wire)
    })();
    let Phase::Checked(result) = &mut report.phase else {
        return;
    };
    match verification {
        Ok(wire) => report.initial_temporal_witness = Some(wire),
        Err(verdict) => {
            if let Verdict::EvaluationError { cause, .. } = &result.verdict {
                result.notes.push(format!(
                    "Evaluation error in a temporal property on an initial state: {}",
                    cause.message()
                ));
            }
            result.verdict = verdict;
            result.diagnostic_witness = None;
            result.counterexample = None;
            result.tlc_prints_stats = false;
        }
    }
}

fn verify(
    result: &CheckResult,
    endpoint: &CandidateStateEndpoint,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) -> Result<(), Verdict> {
    let control =
        EvaluationControl::new(&options.budget, BudgetPhase::Validation).map_err(|error| {
            Verdict::InternalError {
                message: error.to_string(),
            }
        })?;
    checkpoint(&control)?;
    let path = result
        .counterexample
        .as_ref()
        .ok_or_else(|| unsupported("the actual candidate word is absent"))?;
    let wire = super::trace_doc(
        result,
        &path.states,
        options.eval.ctx,
        super::Endpoints {
            candidate: Some(endpoint),
            ..Default::default()
        },
    )
    .map_err(unsupported)?;
    verify_document(&wire, ir, config, options, &control)
}

fn verify_document(
    wire: &serde_json::Value,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    control: &Arc<EvaluationControl>,
) -> Result<(), Verdict> {
    let document = TraceDoc::from_json(wire).map_err(unsupported)?;
    let recipe = dive_model::Recipe::new(
        ir.clone(),
        config.clone(),
        options.eval,
        options.no_deadlock,
    )
    .with_symmetry_liveness(options.symmetry_liveness);
    checkpoint(control)?;
    let validation = std::thread::scope(|scope| {
        dive_core::spawn_worker(scope, || {
            Session::new(recipe, Some(run_config(options)))
                .with_java_time(options.java_time)
                .read_controlled(&document, control.clone())
        })
        .map_err(|error| Verdict::InternalError {
            message: format!("could not start candidate validation: {error}"),
        })?
        .join()
        .map_err(|_| Verdict::InternalError {
            message: "candidate validation thread panicked".into(),
        })
    })?;
    match validation {
        Ok((report, _)) if report.validation == Validation::Valid => checkpoint(control),
        Ok((report, _)) => Err(match broken(&report) {
            Some(why) => Verdict::InternalError {
                message: format!(
                    "the search reported an evaluation error, but independent validation of its trace failed: {why}"
                ),
            },
            None => unsupported(report.validation.to_string()),
        }),
        Err(error) => Err(failed(control, error)),
    }
}

pub(super) fn run_config(options: &CheckOptions) -> dive_eval::RunConfig {
    dive_eval::RunConfig {
        deadlock: !options.no_deadlock,
        workers: if options.profile == dive_eval::Profile::Tlc {
            i64::try_from(options.workers).unwrap_or(i64::MAX)
        } else {
            1
        },
        seed: options.seed,
        fingerprint: i64::from_ne_bytes(
            dive_value::fp64::POLYS
                .get(options.fp_index)
                .copied()
                .unwrap_or(0)
                .to_ne_bytes(),
        ),
        install: std::env::current_exe()
            .map(|path| path.display().to_string())
            .unwrap_or_default(),
        mode: dive_eval::RunMode::Check,
    }
}

fn failed(control: &EvaluationControl, error: ValidationRunError) -> Verdict {
    match error {
        ValidationRunError::Interrupted { error, .. } => match control.verdict(&error) {
            Some(verdict) => verdict,
            None => Verdict::InternalError {
                message:
                    "candidate replay returned an interruption without this run's exhausted budget"
                        .into(),
            },
        },
        ValidationRunError::ResourceLimit { error, .. } => Verdict::ResourceLimit {
            message: error.to_string(),
        },
        error => Verdict::InternalError {
            message: format!("candidate diagnostic replay did not complete: {error}"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(
        clippy::expect_used,
        reason = "actual owned validation interruption controls"
    )]
    fn validation_stops_require_the_actual_expired_owner_and_keep_their_phase() {
        let watchdog = dive_runtime::budget::Budget::new(Some(std::time::Duration::ZERO), None)
            .start()
            .expect("watchdog starts")
            .expect("armed budget");
        let owner =
            EvaluationControl::new(watchdog.budget(), BudgetPhase::Validation).expect("owner");
        assert!(
            matches!(checkpoint(&owner), Err(Verdict::Stopped(ref stopped)) if stopped.phase == BudgetPhase::Validation)
        );
        let error = dive_eval::EvalError::interrupted(owner.check().expect_err("expired"));
        let progress = dive_trace::ValidationProgress {
            checks_passed: 0,
            state: None,
            check: None,
        };
        let own = ValidationRunError::Interrupted {
            error: error.clone(),
            progress: progress.clone(),
        };
        assert!(
            matches!(failed(&owner, own.clone()), Verdict::Stopped(ref stopped) if stopped.phase == BudgetPhase::Validation)
        );
        let foreign = EvaluationControl::new(
            &dive_runtime::budget::Budget::unlimited(),
            BudgetPhase::Validation,
        )
        .expect("other owner");
        assert!(matches!(
            failed(&foreign, own),
            Verdict::InternalError { .. }
        ));
        let resource = ValidationRunError::ResourceLimit {
            error: dive_eval::EvalError::resource_limit("actual allocation refusal"),
            progress,
        };
        assert!(matches!(
            failed(&owner, resource),
            Verdict::ResourceLimit { .. }
        ));
    }

    /// Core's report on a module, with the inputs of its replay.
    #[allow(clippy::expect_used, reason = "test fixtures")]
    fn searched(
        name: &str,
        body: &str,
        cfg: &str,
        compat_tlc: bool,
    ) -> (CheckReport, Arc<dive_ir::Ir>, dive_config::ModelConfig) {
        use crate::check::{CheckRequest, FileMode, InitialStates, check_file_in};
        let source =
            format!("---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\n{body}\n====\n");
        let directory = std::env::temp_dir().join(format!(
            "dive-error-replay-{}-{name}-{compat_tlc}",
            std::process::id()
        ));
        std::fs::create_dir_all(&directory).expect("directory");
        let file = directory.join("M.tla");
        std::fs::write(&file, &source).expect("module");
        std::fs::write(file.with_extension("cfg"), cfg).expect("configuration");
        let request = CheckRequest {
            file,
            compat_tlc,
            seed: Some(0),
            workers: Some(1),
            ..CheckRequest::default()
        };
        let report = check_file_in(&request, None, FileMode::Ordinary, None, InitialStates::All)
            .expect("report");
        let _ = std::fs::remove_dir_all(&directory);
        let analysis = dive_sema::analyze_source("M.tla", &source, &dive_sema::Options::default());
        let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
        let config = dive_config::parse(cfg).into_config().expect("config");
        (report, ir, config)
    }

    /// A bug that the replay of an evaluation error's trace meets is an
    /// internal error that keeps the trace. A replay that decides or cannot
    /// decide the trace is not (#2566).
    #[test]
    #[allow(clippy::expect_used, reason = "test fixtures")]
    fn a_bug_in_the_replay_of_an_evaluation_error_is_an_internal_error() {
        for (name, wrong) in [("head", "Head(<<>>) = 1"), ("sum", "\"a\" + 1 = 2")] {
            for compat_tlc in [false, true] {
                let (mut report, ir, config) = searched(
                    name,
                    &format!(
                        "VARIABLE x\nInit == x = 0\nNext == x' = x + 1 /\\ 424242 > 0\nInv == x < 2 \\/ {wrong}"
                    ),
                    "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                    compat_tlc,
                );
                let context = format!("{wrong} {compat_tlc}");
                assert_eq!(report.verdict(), "evaluation-error", "{context}");
                let options = report.opts.clone();
                certify_invariant(&mut report, &ir, &config, &options);
                assert_eq!(report.verdict(), "evaluation-error", "{context}");
                let planted = crate::core_temporal::resource_tests::with_bug(&ir);
                certify_invariant(&mut report, &planted, &config, &options);
                let json = report.to_json();
                if compat_tlc {
                    assert_eq!(report.exit_code(), 4, "{context}: {json}");
                    assert_eq!(json["verdict"], "internal-error", "{context}: {json}");
                    assert_eq!(json["counterexample"]["length"], 3, "{context}: {json}");
                    let message = json["message"].as_str().expect("message");
                    assert!(message.contains("@ outside EXCEPT"), "{context}: {message}");
                } else {
                    // The default profile refuses that expression by name.
                    assert_ne!(json["verdict"], "internal-error", "{context}: {json}");
                }
            }
        }
    }

    /// A replay that rejects the trace of an evaluation error contradicts the
    /// search, which is an internal error (#2566).
    #[test]
    #[allow(clippy::expect_used, reason = "test fixtures")]
    fn an_evaluation_error_whose_trace_replay_rejects_is_an_internal_error() {
        for (name, wrong) in [
            ("head-next", "Head(<<>>) = 1"),
            ("sum-next", "\"a\" + 1 = 2"),
        ] {
            for compat_tlc in [false, true] {
                let model = |step: u8, inv: &str| {
                    searched(
                        name,
                        &format!(
                            "VARIABLE x\nInit == x = 0\nNext == x' = x + {step}\nInv == x < 2 \\/ {inv}"
                        ),
                        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                        compat_tlc,
                    )
                };
                let context = format!("{wrong} {compat_tlc}");
                // The replay reads another step, or an invariant with a value.
                let (_, faster, _) = model(2, wrong);
                let (_, defined, _) = model(1, "x = 2");
                for ir in [faster, defined] {
                    let (mut report, _, config) = model(1, wrong);
                    let options = report.opts.clone();
                    certify_invariant(&mut report, &ir, &config, &options);
                    let json = report.to_json();
                    assert_eq!(report.exit_code(), 4, "{context}: {json}");
                    assert_eq!(json["verdict"], "internal-error", "{context}: {json}");
                    assert_eq!(json["counterexample"]["length"], 3, "{context}: {json}");
                }
            }
        }
    }

    /// The certifiers of an `ACTION_CONSTRAINT`, a `VIEW` and a function that
    /// `Next` reads each report a bug that their replay meets (#2566).
    #[test]
    #[allow(clippy::expect_used, reason = "test fixtures")]
    fn a_bug_in_the_replay_of_a_certified_error_is_an_internal_error() {
        type Certify =
            fn(&mut CheckReport, &Arc<dive_ir::Ir>, &dive_config::ModelConfig, &CheckOptions);
        let receiver: Certify = |report, ir, config, options| {
            let Phase::Checked(result) = &mut report.phase else {
                return;
            };
            // The certifier reads only an error it has not verified yet.
            if let Verdict::EvaluationError { verified, .. } = &mut result.verdict {
                *verified = false;
            }
            super::super::certify_next_receiver(ir, config, options, result);
        };
        let counter = "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == 424242 > 0 /\\ x < 3 /\\ x' = x + 1 /\\ y' = y";
        let cases: [(&str, String, &str, Certify); 3] = [
            (
                "constraint",
                format!("{counter}\nCon == x # 2 \\/ 1 \\div (x - 2) = 0"),
                "ACTION_CONSTRAINT Con",
                certify,
            ),
            (
                "view",
                format!(
                    "{counter}\nView == IF x # 2 \\/ (CHOOSE i \\in {{1, 2}} : i > 5) = 1 THEN <<x, y>> ELSE <<y, x>>"
                ),
                "VIEW View",
                certify_view,
            ),
            (
                "receiver",
                "VARIABLES x, y\nInit == x = {} /\\ y = 0\nNext == 424242 > 0 /\\ [i \\in 1..2 |-> 1 \\div 0] \\notin x /\\ x' = x /\\ y' = y"
                    .to_owned(),
                "",
                receiver,
            ),
        ];
        for (name, body, cfg, certify) in cases {
            let cfg = format!("INIT Init\nNEXT Next\n{cfg}\nCHECK_DEADLOCK FALSE\n");
            let (mut report, ir, config) = searched(name, &body, &cfg, true);
            let options = report.opts.clone();
            assert_eq!(report.to_json()["tlc"]["verified"], true, "{name}");
            certify(&mut report, &ir, &config, &options);
            let json = report.to_json();
            assert_eq!(json["verdict"], "evaluation-error", "{name}: {json}");
            assert_eq!(json["tlc"]["verified"], true, "{name}: {json}");
            let planted = crate::core_temporal::resource_tests::with_bug(&ir);
            certify(&mut report, &planted, &config, &options);
            let json = report.to_json();
            assert_eq!(report.exit_code(), 4, "{name}: {json}");
            assert_eq!(json["verdict"], "internal-error", "{name}: {json}");
            let message = json["message"].as_str().expect("message");
            assert!(message.contains("@ outside EXCEPT"), "{name}: {message}");
        }
    }
}
