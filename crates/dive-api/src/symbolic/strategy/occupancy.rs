//! Exact search on population vectors: `--strategy occupancy`.
//!
//! Exports the module, admits it as an anonymous status table, and either
//! searches its population vectors or proves safety on its supports alone.
//! A counterexample is replayed in the request's profile before it is reported;
//! a candidate the validator rejects is an error, not a refusal. Every row
//! the strategy makes carries the `dive-occupancy-report-v1` envelope, its
//! refusals included; a deadline or an interrupt ends the check with the
//! bare stop row, as the Python supervisor prints it.
//!
//! Ported from `scripts/symbolic/occupancy.py` (`run`, `check_model`,
//! `main`).

use std::fs::File;
use std::io::{self, Read as _};
use std::path::Path;
use std::time::Instant;

use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::occupancy::{predicate, search, source};
use dive_symbolic::{
    Error, InputFormat, Json, Mode, Row, Status, StopReason, SymbolicInput, formats, pyjson,
};

use super::super::budget::{self, Output};
use super::super::request::{CheckRequest, Outcome, Replay, Revision, Strategy};
use super::super::{Applies, ExportError, core_search, files, finite, read_and_bind, validate};
use super::symbolic::{os_error, python_path};

/// The prefix of an exporter refusal, as `occupancy.py` labels its
/// exporter.
const EXPORTER: &str = "bound exporter: ";

/// Refusal: an output path is a module the specification reads.
pub(in crate::symbolic) const ALIASED: &str = "output path aliases a source module";

/// Error: the validator rejected the counterexample candidate.
pub(in crate::symbolic) const UNVALIDATED: &str = "independent concrete trace validation failed";

/// Stop: the counterexample is larger than the trace file limit.
pub(in crate::symbolic) const WITNESS_TOO_LARGE: &str = "concrete witness exceeds 16 MiB";

/// The prefix of the failed obligation of a support file that cannot be
/// read.
const INVALID: &str = "invalid support predicate: ";

/// The failed obligation of a support path that is not a regular file.
const NOT_REGULAR: &str = "support predicate must be a regular file";

/// The layout invariant when the request names none, as `check.py`
/// defaults it.
const TYPE_INVARIANT: &str = "TypeInvariant";

/// The population vectors a search reaches when the request sets no
/// bound.
const MAX_ORBITS: u64 = 1_000_000;

/// The largest counterexample, in characters of its JSON text.
const WITNESS_BYTES: usize = 16 << 20;

/// Runs the strategy, delivering its row.
pub(in crate::symbolic) fn run(request: &CheckRequest, out: Output<'_>) -> Result<Outcome, Error> {
    let started = Instant::now();
    let watch = budget::limits(&request.budget)?;
    let result = on_engine_stack(|| check(request, &watch)).and_then(|result| result);
    // The supervisor's stop wins over whatever the worker was doing.
    if let Err(stop) = watch.limits().check() {
        return Err(watch.reason(stop));
    }
    let (mut row, status) = match result {
        Ok(done) => done,
        Err(error) => {
            let error = watch.reason(error);
            (Row::terminal(&error), error.status())
        }
    };
    let revision = first(request)?;
    row.insert("format", formats::OCCUPANCY_REPORT)
        .insert("module", python_path(&revision.module))
        .insert("config", python_path(&revision.config))
        .seconds(started.elapsed().as_secs_f64());
    Ok(out.answer(row, status))
}

/// The checked revision.
fn first(request: &CheckRequest) -> Result<&Revision, Error> {
    request
        .revisions
        .first()
        .ok_or_else(|| Error::Bug("a check without a revision".to_owned()))
}

/// `occupancy.py`'s `run` and `check_model`: the result row and its
/// status, without the envelope.
fn check(request: &CheckRequest, watch: &budget::Watch) -> Result<(Row, Status), Error> {
    let revision = first(request)?;
    let mut input = read_and_bind(
        revision,
        InputFormat::Safety,
        request.profile(),
        Applies {
            occupancy: true,
            ..Applies::default()
        },
        request.budget.cancel.as_ref(),
    )
    .map(|bound| bound.input)
    .map_err(|error: ExportError| Error::refusal(format!("{EXPORTER}{}", error.message())))?;
    separate_from_sources(request, &input)?;
    // The population engine reads no `ASSUME`; Core decides them first.
    if !input.assumptions.is_empty() {
        let failed =
            finite::failed_assumption(revision, request.profile(), request.budget.cancel.as_ref())
                .map_err(|error| Error::refusal(format!("{EXPORTER}{}", error.message())))?;
        if let Some(reason) = failed {
            let mut row = Row::new();
            core_search::mark(&mut row);
            row.insert("verdict", "assumption-failure")
                .insert("reason", reason);
            return Ok((row, Status::Violation));
        }
        input.assumptions.clear();
    }
    let model = admit(request, &input)?;
    watch.limits().check()?;
    if request.mode == Mode::ProveInductive || request.verify_predicate.is_some() {
        return prove(request, &model);
    }
    search_bound(request, revision, &model, watch)
}

/// The population model of the named table type, of `TypeInvariant`, or
/// else of the first configured invariant, in configuration order, that
/// admits one; with none, the refusal for `TypeInvariant`.
fn admit(request: &CheckRequest, input: &SymbolicInput) -> Result<source::Source, Error> {
    let configured = |name: &str| {
        input
            .invariants
            .iter()
            .any(|invariant| invariant.name == name)
    };
    let named = request
        .type_invariant
        .as_deref()
        .or_else(|| configured(TYPE_INVARIANT).then_some(TYPE_INVARIANT));
    if let Some(name) = named {
        return source::admit(input, name);
    }
    for invariant in &input.invariants {
        match source::admit(input, &invariant.name) {
            Ok(model) => return Ok(model),
            Err(error) if error.is_unsupported() => {}
            // Python's choice passes over a candidate that raises
            // `RecursionError`; a named table type still stops.
            Err(Error::Stopped(StopReason::Budget(reason))) if reason == source::NESTING_LIMIT => {}
            Err(error) => return Err(error),
        }
    }
    source::admit(input, TYPE_INVARIANT)
}

/// Searches an already admitted population model, including witness replay.
pub(super) fn search_bound(
    request: &CheckRequest,
    revision: &Revision,
    model: &source::Source,
    watch: &budget::Watch,
) -> Result<(Row, Status), Error> {
    let max_orbits = match request.strategy {
        Strategy::Occupancy {
            max_orbits: Some(bound),
        } => bound,
        _ => MAX_ORBITS,
    };
    let (mut row, trace) = search::search(model, max_orbits, watch.limits())?;
    let Some(trace) = trace else {
        if let Some(path) = &request.write_predicate {
            // The support closure over-approximates the reached supports,
            // so it is written only when it is an inductive certificate.
            let masks = predicate::closure(model)?;
            if let Some(failed) = predicate::verify(model, &masks)? {
                row.insert("predicate_not_written", failed);
            } else {
                let bytes = predicate::store(model, &masks)?;
                files::write_atomic(path, &bytes)
                    .map_err(|error| Error::Bug(os_error(&error, path)))?;
                row.insert("predicate_format", formats::OCCUPANCY_SUPPORT);
            }
        }
        return Ok((row, Status::Success));
    };
    let mut trace = trace.to_json();
    let raw = pyjson::dumps(&trace)?;
    if raw.len() > WITNESS_BYTES {
        return Err(Error::Stopped(StopReason::Budget(
            WITNESS_TOO_LARGE.to_owned(),
        )));
    }
    validate::generated(revision, &mut trace, Replay::of(request.profile()))
        .map_err(|rejected| rejected.error(|_| UNVALIDATED.to_owned()))?;
    let raw = pyjson::dumps(&trace)?;
    if raw.len() > WITNESS_BYTES {
        return Err(Error::Stopped(StopReason::Budget(
            WITNESS_TOO_LARGE.to_owned(),
        )));
    }
    match &request.trace {
        Some(path) => {
            let mut text = raw;
            text.push('\n');
            files::write_atomic(path, text.as_bytes())
                .map_err(|error| Error::Bug(os_error(&error, path)))?;
            row.insert("trace_file", python_path(path));
        }
        None => {
            row.insert("trace", trace);
        }
    }
    row.insert("trace_validated", true);
    Ok((row, Status::Violation))
}

/// The proof row of `--prove-inductive` or `--verify-predicate`: the
/// support closure, or the masks of the support file, checked for
/// induction.
fn prove(request: &CheckRequest, model: &source::Source) -> Result<(Row, Status), Error> {
    let failed = match &request.verify_predicate {
        Some(path) => match read_support(path)? {
            Some(bytes) => match predicate::load(model, &bytes) {
                Ok(masks) => predicate::verify(model, &masks)?,
                Err(Error::Refusal(reason)) => Some(format!("{INVALID}{reason}")),
                Err(other) => return Err(other),
            },
            None => Some(format!("{INVALID}{NOT_REGULAR}")),
        },
        None => predicate::verify(model, &predicate::closure(model)?)?,
    };
    let status = if failed.is_some() {
        Status::Unsupported
    } else {
        Status::Success
    };
    let mut row = Row::new();
    row.insert(
        "proof",
        if failed.is_some() {
            "inconclusive"
        } else {
            "inductive-safety"
        },
    )
    .insert("failed_obligation", failed.map_or(Json::Null, Json::from))
    .insert("predicate_format", formats::OCCUPANCY_SUPPORT)
    .insert(
        "invariants",
        Json::Array(
            model
                .invariants()
                .iter()
                .map(|name| Json::from(name.as_str()))
                .collect(),
        ),
    );
    Ok((row, status))
}

/// The first bytes of the support file at `path`, one more than its limit
/// at most; `None` when `path` is not a regular file, as `Path.is_file`
/// answers.
///
/// # Errors
///
/// An error naming the path for a file that cannot be examined or read,
/// as `OSError` words it.
fn read_support(path: &Path) -> Result<Option<Vec<u8>>, Error> {
    let failed = |error: &io::Error| Error::Bug(os_error(error, path));
    match std::fs::metadata(path) {
        Ok(meta) if meta.is_file() => {}
        Ok(_) => return Ok(None),
        Err(error) if ignored(&error) => return Ok(None),
        Err(error) => return Err(failed(&error)),
    }
    let cap = u64::try_from(predicate::MAX_BYTES)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|file| file.take(cap).read_to_end(&mut bytes))
        .map_err(|error| failed(&error))?;
    Ok(Some(bytes))
}

/// Whether `Path.is_file` answers `False` for `error` instead of raising:
/// a missing file, a name under a non-directory, a symbolic link loop or a
/// bad descriptor.
fn ignored(error: &io::Error) -> bool {
    if error.kind() == io::ErrorKind::NotFound {
        return true;
    }
    #[cfg(unix)]
    {
        use rustix::io::Errno;
        let code = error.raw_os_error();
        [Errno::NOENT, Errno::NOTDIR, Errno::LOOP, Errno::BADF]
            .iter()
            .any(|errno| code == Some(errno.raw_os_error()))
    }
    #[cfg(not(unix))]
    {
        false
    }
}

/// `occupancy.py`'s rule that the trace and the predicate output are none
/// of the files the specification was read from.
fn separate_from_sources(
    request: &CheckRequest,
    input: &dive_symbolic::SymbolicInput,
) -> Result<(), Error> {
    let outputs: Vec<&Path> = [request.trace.as_deref(), request.write_predicate.as_deref()]
        .into_iter()
        .flatten()
        .collect();
    if outputs.is_empty() {
        return Ok(());
    }
    let unresolved = |error: io::Error| Error::Bug(error.to_string());
    let sources = input
        .ir
        .files()
        .iter()
        .map(|file| files::resolve(Path::new(&file.display)))
        .collect::<io::Result<Vec<_>>>()
        .map_err(unresolved)?;
    for output in outputs {
        if sources.contains(&files::resolve(output).map_err(unresolved)?) {
            return Err(Error::refusal(ALIASED));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use dive_symbolic::Error;
    use dive_symbolic::input::InputFormat;

    use super::super::super::export_file;
    use super::super::super::request::{CheckRequest, Strategy};
    use super::admit;

    /// A candidate table type whose document does not fit its program is a
    /// bug, not a candidate to pass over.
    #[test]
    fn a_malformed_candidate_is_reported() -> Result<(), String> {
        let folder =
            std::env::temp_dir().join(format!("dive-occupancy-admit-{}", std::process::id()));
        std::fs::create_dir_all(&folder).map_err(|error| error.to_string())?;
        let module = folder.join("Machines.tla");
        let config = folder.join("Machines.cfg");
        let written = std::fs::write(
            &module,
            "---- MODULE Machines ----\nCONSTANT Ids\nVARIABLE mode\nTable == mode \\in [Ids -> {\"off\",\"on\"}]\nInit == mode = [i \\in Ids |-> \"off\"]\nNext == \\E i \\in Ids : mode' = [mode EXCEPT ![i] = \"on\"]\n====\n",
        )
        .and_then(|()| {
            std::fs::write(
                &config,
                "CONSTANT Ids = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Table\nCHECK_DEADLOCK FALSE\n",
            )
        });
        let request = CheckRequest::new(module.clone(), config.clone(), Strategy::occupancy(None));
        let exported = written.map_err(|error| error.to_string()).and_then(|()| {
            export_file(&module, &config, InputFormat::Safety, request.profile())
                .map_err(|error| error.message().to_owned())
        });
        let _ = std::fs::remove_dir_all(&folder);
        let mut input = exported?;
        assert!(
            admit(&request, &input).is_ok(),
            "the well-formed candidate is admitted"
        );
        input.constants.clear();
        match admit(&request, &input) {
            Err(Error::Bug(reason)) => assert!(reason.contains("constant"), "{reason}"),
            Err(other) => return Err(format!("expected the bug, got {other:?}")),
            Ok(_) => return Err("expected the bug, got an admitted model".to_owned()),
        }
        Ok(())
    }
}
