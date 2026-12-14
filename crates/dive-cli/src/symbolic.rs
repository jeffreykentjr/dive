//! Run an explicitly requested finite safety strategy in process.

mod auto;

use std::path::PathBuf;
use std::process::ExitCode;

use dive_api::{BudgetSetting, ExitConvention};
use dive_api::symbolic::{
    self, CheckRequest, Flags, Mode, Outcome, PathReceipt, Revision, Row, Strategy, StrategyKind,
};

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
    reason = "one option table for the symbolic request"
)]
fn parse(args: &[String]) -> Result<(CheckRequest, ExitConvention), String> {
    let mut flags = Flags::default();
    let mut convention = ExitConvention::Tlc;
    let mut module = None;
    let mut config = None;
    let mut strategy = None;
    let mut type_invariant = None;
    let mut write_predicate = None;
    let mut verify_predicate = None;
    let mut trace = None;
    let mut write_receipt = None;
    let mut verify_receipt = None;
    let mut recheck = Vec::new();
    let mut time_limit = None;
    let mut max_memory = None;
    let mut compat = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let (key, inline) = arg
            .split_once('=')
            .map_or((arg.as_str(), None), |(k, v)| (k, Some(v)));
        let mut value = || {
            inline
                .or_else(|| args.next().map(String::as_str))
                .ok_or_else(|| format!("{key} needs a value"))
        };
        match key {
            "--strategy" => {
                if strategy.replace(value()?).is_some() {
                    return Err("--strategy given twice".to_owned());
                }
            }
            "--config" => {
                if config.replace(PathBuf::from(value()?)).is_some() {
                    return Err("--config given twice".to_owned());
                }
            }
            "--property-proof" => flags.property_proof = Some(value()?.to_owned()),
            "--type-invariant" => {
                let name = value()?;
                flags.type_invariant = !name.is_empty();
                type_invariant = Some(name.to_owned());
            }
            "--write-predicate" => {
                write_predicate = Some(PathBuf::from(value()?));
                flags.write_predicate = true;
            }
            "--verify-predicate" => {
                verify_predicate = Some(PathBuf::from(value()?));
                flags.verify_predicate = true;
            }
            "--trace" => {
                trace = Some(PathBuf::from(value()?));
                flags.trace = true;
            }
            "--max-orbits" => flags.max_orbits = Some(int(key, value()?)?),
            "--workers" => {
                let workers = int(key, value()?)?;
                if !(1..=8).contains(&workers) {
                    return Err(format!(
                        "argument --workers: invalid choice: {workers} (choose from 1, 2, 3, 4, 5, 6, 7, 8)"
                    ));
                }
                flags.workers = Some(workers);
            }
            "--path-bound" => flags.path_bounds.push(int(key, value()?)?),
            "--k-induction" => flags.k_induction = Some(int(key, value()?)?),
            "--write-path-receipt" => {
                write_receipt = Some(PathBuf::from(value()?));
                flags.write_path_receipt = true;
            }
            "--verify-path-receipt" => {
                verify_receipt = Some(PathBuf::from(value()?));
                flags.verify_path_receipt = true;
            }
            "--recheck" if inline.is_none() => {
                let revision = value()?;
                let config = args
                    .next()
                    .ok_or_else(|| "--recheck needs MODULE CONFIG".to_owned())?;
                recheck.push(Revision::new(revision, config));
                flags.recheck = true;
            }
            "--prove-inductive" if inline.is_none() => flags.prove_inductive = true,
            "--refine-domains" if inline.is_none() => flags.refine_domains = true,
            "--output" if value()? == "json" => {}
            "--compat" => compat = Some(value()?.to_owned()),
            "--exit-codes" => {
                convention = match value()? {
                    "native" => ExitConvention::Native,
                    "tlc" => ExitConvention::Tlc,
                    _ => return Err("--exit-codes expects `native` or `tlc`".to_owned()),
                };
            }
            "--time-limit" => match super::time_limit(value()?) {
                Some(BudgetSetting::Explicit(time)) => time_limit = Some(time),
                Some(BudgetSetting::Unlimited) => time_limit = None,
                _ => return Err("expected a positive duration or none".to_owned()),
            },
            "--max-memory" => match super::max_memory(value()?) {
                Some(BudgetSetting::Explicit(bytes)) if bytes >= 1 << 20 => {
                    max_memory = Some(bytes >> 20 << 20);
                }
                // An explicit `none` keeps auto from taking its default.
                Some(BudgetSetting::Unlimited) => max_memory = Some(u64::MAX),
                _ => {
                    return Err("symbolic memory budget must be at least 1 MiB, or none".to_owned());
                }
            },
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
        Some("finite-induction") => StrategyKind::FiniteInduction,
        _ => {
            return Err(
                "--strategy expects auto, symbolic, occupancy, compiled, finite-induction or symbolic-path"
                    .to_owned(),
            );
        }
    };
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
            PathReceipt::new(write_receipt, verify_receipt),
        ),
        _ => Strategy::Symbolic,
    };
    let mut request = CheckRequest::new(module, config, strategy);
    request.revisions.extend(recheck);
    request.mode = match flags.property_proof {
        Some(property) => Mode::PropertyProof { property },
        None if flags.prove_inductive => Mode::ProveInductive,
        None => Mode::Search,
    };
    let environment =
        std::env::var_os("DIVE_COMPAT").map(|value| value.to_string_lossy().into_owned());
    request.compat_tlc = compat_tlc(compat.as_deref(), environment.as_deref())?;
    request.type_invariant = type_invariant;
    request.refine_domains = flags.refine_domains;
    request.write_predicate = write_predicate;
    request.verify_predicate = verify_predicate;
    request.trace = trace;
    request.budget.time_limit = time_limit;
    request.budget.max_memory = max_memory;
    request.budget.image_threads = image_threads;
    Ok((request, convention))
}

/// Core's report of the first revision whose module SANY rejects, as
/// `dive check` prints it: the diagnostics, exit 150. The strategies refuse
/// such a module without its diagnostics. `auto` reaches Core on its own.
/// `None` when every module is accepted or cannot be read, which the
/// strategy reports.
fn rejected(
    request: &CheckRequest,
    args: &[String],
    out: &mut impl std::io::Write,
    err: &mut impl std::io::Write,
) -> Option<ExitCode> {
    let revision = request.revisions.iter().find(|revision| {
        dive_api::analyze_file(&revision.module, &dive_api::AnalyzeOptions::default())
            .is_ok_and(|report| !report.accepted())
    })?;
    let mut core = vec![
        revision.module.to_string_lossy().into_owned(),
        "--config".to_owned(),
        revision.config.to_string_lossy().into_owned(),
    ];
    if auto::json_output(args) {
        core.extend(["--output".to_owned(), "json".to_owned()]);
    }
    core.push(format!(
        "--compat={}",
        if request.compat_tlc { "tlc" } else { "dive" }
    ));
    Some(super::check_command(&core, out, err))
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
        .or_else(|error| Row::terminal(&error).dumps())
        .unwrap_or_else(|_| r#"{"verdict": "error"}"#.to_owned());
    let _ = writeln!(out, "{line}");
    let _ = out.flush();
}

pub(super) fn run(
    args: &[String],
    out: &mut impl std::io::Write,
    err: &mut impl std::io::Write,
) -> ExitCode {
    let started = std::time::Instant::now();
    let core = auto::without_auto(args);
    if let Some(reason) = core.as_deref().and_then(auto::refusal) {
        return super::simulation_usage_error(err, &reason);
    }
    let core = core.map(|core| auto::for_core(&core));
    if let Some(core) = &core
        && !auto::finite_request(core)
    {
        return auto::ordinary(core, out, err);
    }
    let (request, convention) = match parse(args) {
        Ok(parsed) => parsed,
        Err(reason) => return super::simulation_usage_error(err, &reason),
    };
    if let Err(reason) = super::engine_from_env() {
        return super::simulation_usage_error(err, &reason);
    }
    if core.is_none()
        && let Some(status) = rejected(&request, args, out, err)
    {
        return status;
    }
    let mut request = request;
    request.budget.cancel = Some(super::signals::flag());
    // One table for every strategy: the exit code is Core's for the same
    // outcome (ADR 0173).
    let mut exit = symbolic::ExitStatus::default();
    let checked = symbolic::check(&request, &mut |row| {
        exit.observe(row);
        print(out, row);
    });
    match checked {
        Err(error) => super::simulation_usage_error(err, error.message()),
        Ok(Outcome::Done(status)) => ExitCode::from(exit.code(status, convention)),
        Ok(Outcome::UseCore { reason, .. }) => match (&core, request.revisions.first()) {
            (Some(core), Some(revision)) => {
                // Core gets what is left of the invocation's time limit.
                let remaining = request
                    .budget
                    .time_limit
                    .map(|limit| limit.saturating_sub(started.elapsed()));
                let core = auto::with_time_limit(core, remaining);
                auto::use_core(&core, revision, &reason, out, err)
            }
            _ => super::simulation_usage_error(err, "auto selected Core without a Core request"),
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
