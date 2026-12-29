//! Run an explicitly requested finite safety strategy in process.

mod auto;
mod options;

use std::path::PathBuf;
use std::process::ExitCode;

use dive_api::ExitConvention;
use dive_api::symbolic::{self, CheckRequest, Flags, Outcome, Row, Strategy, StrategyKind};

pub(super) fn requested(args: &[String]) -> bool {
    args.iter()
        .any(|a| a == "--strategy" || a.starts_with("--strategy="))
}

/// Parse an integer option using the symbolic usage rules.
fn int(option: &str, value: &str) -> Result<i64, String> {
    symbolic::parse_int(option, value).map_err(|error| error.message().to_owned())
}

/// The arguments of `dive check --strategy ...` as the rule table reads
/// them, checked against the table, the request they make and the exit-code
/// convention (`--exit-codes`, TLC's by default, as for Core).
#[allow(
    clippy::too_many_lines,
    reason = "the common options and the strategy they make"
)]
fn parse(args: &[String]) -> Result<(CheckRequest, ExitConvention, bool), String> {
    let mut human = None;
    let mut flags = Flags::default();
    let mut convention = ExitConvention::Tlc;
    let mut module = None;
    let mut config = None;
    let mut strategy = None;
    let mut families = options::Families::default();
    let mut compat = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let (key, inline) = arg
            .split_once('=')
            .map_or((arg.as_str(), None), |(k, v)| (k, Some(v)));
        let mut argument = options::Argument {
            key,
            inline,
            rest: &mut args,
        };
        if families.take(&mut argument, &mut flags)? {
            continue;
        }
        match key {
            "--strategy" => {
                if strategy.replace(argument.value()?).is_some() {
                    return Err("--strategy given twice".to_owned());
                }
            }
            "--config" => {
                if config.replace(PathBuf::from(argument.value()?)).is_some() {
                    return Err("--config given twice".to_owned());
                }
            }
            "--max-orbits" => flags.max_orbits = Some(int(key, argument.value()?)?),
            "--workers" => {
                let workers = int(key, argument.value()?)?;
                if !(1..=8).contains(&workers) {
                    return Err(format!(
                        "argument --workers: invalid choice: {workers} (choose from 1, 2, 3, 4, 5, 6, 7, 8)"
                    ));
                }
                flags.workers = Some(workers);
            }
            "--output" => {
                human = Some(match argument.value()? {
                    "json" => false,
                    "human" => true,
                    _ => return Err("--output expects json or human".to_owned()),
                });
            }
            "--compat" => compat = Some(argument.value()?.to_owned()),
            "--exit-codes" => {
                convention = match argument.value()? {
                    "native" => ExitConvention::Native,
                    "tlc" => ExitConvention::Tlc,
                    _ => return Err("--exit-codes expects `native` or `tlc`".to_owned()),
                };
            }
            _ if !arg.starts_with('-') && module.is_none() => module = Some(PathBuf::from(arg)),
            _ => return Err(format!("unsupported symbolic argument: {arg}")),
        }
    }
    flags.strategy = match strategy {
        Some("auto") => StrategyKind::Auto,
        Some("symbolic") => StrategyKind::Symbolic,
        Some("occupancy") => StrategyKind::Occupancy,
        Some("compiled") => StrategyKind::Compiled,
        Some("symbolic-path") => StrategyKind::SymbolicPath,
        Some("smt") => StrategyKind::Smt,
        Some("finite-induction") => StrategyKind::FiniteInduction,
        _ => {
            return Err(
                "--strategy expects auto, symbolic, occupancy, compiled, finite-induction, symbolic-path or smt"
                    .to_owned(),
            );
        }
    };
    // `auto` reports as `dive check` does. A named strategy prints JSON rows.
    let human = human.unwrap_or(flags.strategy == StrategyKind::Auto);
    let module = module.ok_or_else(|| "missing TLA+ module".to_owned())?;
    let config = config.unwrap_or_else(|| module.with_extension("cfg"));
    // Symbolic workers tune BDD images. Packed searches use a separate worker count.
    let image_threads = if flags.strategy == StrategyKind::Symbolic {
        flags
            .workers
            .take()
            .and_then(|workers| usize::try_from(workers).ok())
            .unwrap_or(1)
    } else {
        1
    };
    symbolic::usage(&flags).map_err(|error| error.message().to_owned())?;

    let workers = flags
        .workers
        .and_then(|workers| u8::try_from(workers).ok())
        .unwrap_or(1);
    let strategy = match flags.strategy {
        StrategyKind::Auto => Strategy::auto(workers),
        StrategyKind::Occupancy => Strategy::occupancy(
            flags
                .max_orbits
                .and_then(|orbits| u64::try_from(orbits).ok()),
        ),
        StrategyKind::Compiled => Strategy::compiled(workers),
        StrategyKind::FiniteInduction => Strategy::FiniteInduction,
        StrategyKind::SymbolicPath => Strategy::symbolic_path(
            flags
                .path_bounds
                .iter()
                .map(|bound| u32::try_from(*bound))
                .collect::<Result<_, _>>()
                .map_err(|_| "--path-bound exceeds the largest path bound".to_owned())?,
            flags
                .k_induction
                .map(u32::try_from)
                .transpose()
                .map_err(|_| "--k-induction exceeds the largest induction length".to_owned())?,
            families.path.receipt(),
        ),
        StrategyKind::Smt => Strategy::smt(
            flags
                .path_bounds
                .first()
                .map(|bound| u32::try_from(*bound))
                .transpose()
                .map_err(|_| "--path-bound exceeds the largest path bound".to_owned())?,
            families.path.solver.take(),
        ),
        _ => Strategy::Symbolic,
    };
    let mut request = CheckRequest::new(module, config, strategy);
    let environment =
        std::env::var_os("DIVE_COMPAT").map(|value| value.to_string_lossy().into_owned());
    request.compat_tlc = compat_tlc(compat.as_deref(), environment.as_deref())?;
    families.apply(&flags, &mut request);
    request.budget.image_threads = image_threads;
    Ok((request, convention, human))
}

/// Core's report of the first revision whose module SANY rejects, as
/// `dive check` prints it, exit 150 by default. The strategies refuse
/// such a module without its diagnostics. `auto` reaches Core on its own.
/// `None` when every module is accepted or cannot be read, which the
/// strategy reports.
fn rejected(
    request: &CheckRequest,
    convention: ExitConvention,
    human: bool,
    out: &mut impl std::io::Write,
    err: &mut impl std::io::Write,
) -> Option<ExitCode> {
    let revision = request.revisions.iter().find(|revision| {
        let search = dive_api::AnalyzeOptions {
            library_paths: revision.library_paths.clone(),
            after_standard: revision.module_paths.clone(),
        };
        dive_api::analyze_file(&revision.module, &search).is_ok_and(|report| !report.accepted())
    })?;
    Some(core_report(request, revision, convention, human, out, err))
}

/// `dive check` of `revision`, in the request's profile, as text if `human`
/// and as JSON otherwise.
fn core_report(
    request: &CheckRequest,
    revision: &symbolic::Revision,
    convention: ExitConvention,
    human: bool,
    out: &mut impl std::io::Write,
    err: &mut impl std::io::Write,
) -> ExitCode {
    let mut core = vec![
        revision.module.to_string_lossy().into_owned(),
        "--config".to_owned(),
        revision.config.to_string_lossy().into_owned(),
        "--exit-codes".to_owned(),
        convention.as_str().to_owned(),
    ];
    if !human {
        core.extend(["--output".to_owned(), "json".to_owned()]);
    }
    for (flag, name) in [
        ("--init", &revision.predicates.init),
        ("--next", &revision.predicates.next),
    ] {
        if let Some(name) = name {
            core.extend([flag.to_owned(), name.clone()]);
        }
    }
    for (flag, directories) in [
        ("--library-path", &revision.library_paths),
        ("--module-path", &revision.module_paths),
    ] {
        for directory in directories {
            core.extend([flag.to_owned(), directory.to_string_lossy().into_owned()]);
        }
    }
    core.push(format!(
        "--compat={}",
        if request.compat_tlc { "tlc" } else { "dive" }
    ));
    super::check_command(&core, out, err)
}

/// Whether the request runs in the TLC profile, from `--compat` (`flag`)
/// or `DIVE_COMPAT` (`environment`) by [`dive_api::compat_tlc`], for every
/// strategy. Finite induction refuses the TLC profile when it runs.
fn compat_tlc(flag: Option<&str>, environment: Option<&str>) -> Result<bool, String> {
    dive_api::compat_tlc(flag, environment).map_err(|unknown| unknown.to_string())
}

/// Print one complete JSON line.
fn print(out: &mut impl std::io::Write, row: &Row) {
    let line = row
        .dumps()
        .or_else(|error| {
            Row::terminal(&error)
                .insert("format", symbolic::TERMINAL_REPORT)
                .dumps()
        })
        .unwrap_or_else(|_| {
            format!(
                r#"{{"verdict": "error", "format": "{}"}}"#,
                symbolic::TERMINAL_REPORT
            )
        });
    let _ = writeln!(out, "{line}");
    let _ = out.flush();
}

pub(super) fn run(
    args: &[String],
    out: &mut impl std::io::Write,
    err: &mut impl std::io::Write,
) -> ExitCode {
    let started = std::time::Instant::now();
    // Core has no `--const-init`: a family is always a finite request.
    let core = auto::without_auto(args).filter(|_| {
        !args
            .iter()
            .any(|a| a == "--const-init" || a.starts_with("--const-init="))
    });
    if let Some(reason) = core.as_deref().and_then(auto::refusal) {
        return super::simulation_usage_error(err, &reason);
    }
    let core = core.map(|core| auto::for_core(&core));
    if let Some(core) = &core
        && !auto::finite_request(core)
    {
        return auto::ordinary(core, out, err);
    }
    let (request, convention, human) = match parse(args) {
        Ok(parsed) => parsed,
        Err(reason) => return super::simulation_usage_error(err, &reason),
    };
    if let Err(reason) = super::engine_from_env() {
        return super::simulation_usage_error(err, &reason);
    }
    if core.is_none()
        && let Some(status) = rejected(&request, convention, human, out, err)
    {
        return status;
    }
    let mut request = request;
    request.budget.cancel = Some(super::signals::flag());
    // Binding at start-up spends the memory budget too.
    request.budget.memory_base = symbolic::memory_base();
    // The time limit counts from the start of the invocation.
    let limit = request.budget.time_limit;
    let remaining = || limit.map(|limit| limit.saturating_sub(started.elapsed()));
    let mut warnings = Vec::new();
    // A family's constants are bound only once its members are known.
    let started_up = if request.const_init.is_none() {
        request.revisions.clone()
    } else {
        Vec::new()
    };
    for (index, revision) in started_up.iter().enumerate() {
        request.budget.time_limit = remaining();
        match request.startup(revision) {
            symbolic::Startup::Warnings(found) => warnings.extend(found),
            // `auto` reaches Core on its own. A later `--recheck` revision
            // is reached only after the ones before it are reported.
            symbolic::Startup::CoreReports if core.is_none() && index == 0 => {
                return core_report(&request, revision, convention, human, out, err);
            }
            symbolic::Startup::CoreReports => {}
        }
    }
    request.budget.time_limit = remaining();
    // One table for every strategy: the exit code is Core's for the same
    // outcome (ADR 0173).
    let mut exit = symbolic::ExitStatus::default();
    let checked = symbolic::check_with_progress(
        &request,
        &mut |row| {
            exit.observe(row);
            // A family's members report their start-up warnings in its row.
            if let Some(symbolic::Json::Array(found)) = row.get("warnings") {
                let found = found.iter().filter_map(symbolic::Json::as_str);
                warnings.extend(found.map(str::to_owned));
            }
            if human {
                let _ = write!(out, "{}", symbolic::render_human(row));
                let _ = out.flush();
            } else {
                print(out, row);
            }
        },
        &mut |line| {
            let _ = writeln!(err, "{line}");
        },
    );
    match checked {
        Err(error) => super::simulation_usage_error(err, error.message()),
        Ok(Outcome::Done(status)) => {
            // An `auto` run that goes on to Core prints what `dive check` does.
            for warning in &warnings {
                let _ = writeln!(err, "Warning: {warning}");
            }
            ExitCode::from(exit.code(status, convention))
        }
        Ok(Outcome::UseCore { reason, .. }) => match &core {
            Some(core) => {
                // Core gets what is left of the invocation's time limit.
                let core = auto::with_time_limit(core, remaining());
                auto::use_core(&core, &reason, out, err)
            }
            None => super::simulation_usage_error(err, "auto selected Core without a Core request"),
        },
        Ok(_) => ExitCode::from(dive_api::exit::UNSUPPORTED),
    }
}

#[cfg(test)]
mod tests {
    use super::compat_tlc;

    #[test]
    fn the_strategies_take_the_shared_profile_rule() {
        for (flag, environment, tlc) in [
            (None, None, false),
            (None, Some(""), false),
            (None, Some("tlc"), true),
            (None, Some("dive"), false),
            (Some("tlc"), None, true),
            (Some("dive"), None, false),
            (Some("dive"), Some("tlc"), false),
            (Some("tlc"), Some("TLC"), true),
        ] {
            assert_eq!(
                compat_tlc(flag, environment),
                Ok(tlc),
                "{flag:?} {environment:?}"
            );
        }
        for (flag, environment) in [
            (None, Some("TLC")),
            (None, Some("foo")),
            (Some("none"), None),
        ] {
            assert!(compat_tlc(flag, environment).is_err());
        }
    }
}
