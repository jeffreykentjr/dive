//! Prints the probe stream of the Rust engine for one request.
//!
//! ```text
//! probe [--image-threads N] [--initial-predicate-above N] [--dump-seq N --dump-dir DIR] REQUEST.json
//! ```
//!
//! A development tool for the differential ladder; it is not shipped. The
//! request and the stream are those of
//! `scripts/symbolic/differential/README.md`, and
//! `scripts/symbolic/differential/compare.py run --mode port` runs this
//! program beside the Python probe. It is the driver `probe.py` is for the
//! Python engine: it reads each revision's document, runs the engine with a
//! [`Stream`] as its probe and reports what the engine returned. A part of
//! the engine that is not ported ends the stream with `unported` at the
//! stage in progress, then `end`. With `--dump-seq N --dump-dir DIR` every
//! diagram of event `N` is also written to `DIR` as a node list, `0.json`,
//! `1.json` and so on in the order the event names them. `--image-threads N`
//! (1 to 8, default 1) runs each forward image on up to `N` threads, and
//! `--initial-predicate-above N` builds a product `Init` of more than `N`
//! states as a predicate (`Limits::initial_predicate_above`); the stream
//! must change with neither.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use dive_symbolic::bdd::Manager;
use dive_symbolic::probe::Stream;
use dive_symbolic::report::Row;
use dive_symbolic::{
    Flow, Json, Limits, Mode, Options, Session, Status, SymbolicInput, formats, named, path,
};
use serde_json::Value;

/// The request's JSON as the engine's JSON, for the `options` of `input`.
fn json(value: &Value) -> Result<Json, String> {
    Ok(match value {
        Value::Null => Json::Null,
        Value::Bool(flag) => Json::Bool(*flag),
        Value::Number(number) => {
            Json::Int(number.to_string().parse().map_err(|_| {
                format!("the request holds a number that is not an integer: {number}")
            })?)
        }
        Value::String(text) => Json::from(text.as_str()),
        Value::Array(items) => Json::Array(items.iter().map(json).collect::<Result<_, _>>()?),
        Value::Object(members) => {
            let mut pairs = Vec::with_capacity(members.len());
            for (key, member) in members {
                pairs.push((key.clone(), json(member)?));
            }
            Json::object(pairs)
        }
    })
}

fn text<'a>(value: &'a Value, key: &str) -> Result<&'a str, String> {
    value
        .get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("the request has no string `{key}`"))
}

fn flag(options: &Value, key: &str) -> bool {
    options.get(key).and_then(Value::as_bool).unwrap_or(false)
}

fn name(options: &Value, key: &str) -> Option<String> {
    options.get(key).and_then(Value::as_str).map(str::to_owned)
}

/// One revision of the request, with its document read.
struct Revision {
    module: String,
    config: String,
    bytes: Vec<u8>,
}

impl Revision {
    fn input(&self) -> Result<SymbolicInput, String> {
        serde_json::from_slice(&self.bytes)
            .map_err(|error| format!("{}: not a symbolic input document: {error}", self.module))
    }
}

fn revisions(request: &Value, folder: &Path) -> Result<Vec<Revision>, String> {
    let listed = request
        .get("revisions")
        .and_then(Value::as_array)
        .filter(|listed| !listed.is_empty())
        .ok_or("the request has no revisions")?;
    listed
        .iter()
        .map(|revision| {
            let document = folder.join(text(revision, "document")?);
            let bytes = std::fs::read(&document)
                .map_err(|error| format!("{}: {error}", document.display()))?;
            Ok(Revision {
                module: text(revision, "module")?.to_owned(),
                config: text(revision, "config")?.to_owned(),
                bytes,
            })
        })
        .collect()
}

/// The reachability driver and the property proof: one session over the
/// revisions, as `engine.py`'s `main` runs them.
fn session<W: Write>(
    stream: &mut Stream<W>,
    revisions: &[Revision],
    options: &Value,
    shown: &Json,
    image_threads: usize,
    limits: &Limits,
) -> Result<u8, String> {
    let property = name(options, "property");
    let mut settings = Options::default();
    let format = if let Some(property) = property {
        settings.mode = Mode::PropertyProof { property };
        formats::PROPERTY_PROOF
    } else {
        if flag(options, "prove_inductive") {
            settings.mode = Mode::ProveInductive;
        }
        formats::REPORT
    };
    settings.type_invariant = name(options, "type_invariant");
    settings.refine_domains = flag(options, "refine_domains");
    settings.order_by_path = flag(options, "order_by_path");
    settings.single_partition = flag(options, "single_partition");
    settings.retain = revisions.len() > 1;
    settings.keep_refined_layers = revisions.len() > 1;
    settings.image_threads = image_threads;

    let mut session = Session::new(limits.clone());
    for (index, revision) in revisions.iter().enumerate() {
        stream.revision(index, &revision.bytes, shown);
        let input = revision.input()?;
        match session.step(&input, &settings, stream) {
            Ok(mut step) => {
                let trace = step.finding.as_ref().map(|finding| &finding.trace);
                if let Some(trace) = trace {
                    step.row.validated(None, trace.to_json());
                }
                step.row
                    .envelope(format, &revision.module, &revision.config);
                stream.row(&step.row, trace);
                if let Flow::Stop(status) = step.flow {
                    return Ok(status.exit_code());
                }
            }
            Err(error) => {
                stream.failure(&error);
                return Ok(error.status().exit_code());
            }
        }
    }
    Ok(session.finish().exit_code())
}

fn bounds(options: &Value) -> Result<Vec<u32>, String> {
    options
        .get("path_bound")
        .and_then(Value::as_array)
        .ok_or("a path request needs the option `path_bound`")?
        .iter()
        .map(|bound| {
            bound
                .as_u64()
                .and_then(|bound| u32::try_from(bound).ok())
                .ok_or_else(|| format!("not a path bound: {bound}"))
        })
        .collect()
}

/// The symbolic path check of the first revision, as `bounded_path.check`.
fn path<W: Write>(
    stream: &mut Stream<W>,
    revision: &Revision,
    options: &Value,
    shown: &Json,
    limits: &Limits,
) -> Result<u8, String> {
    stream.revision(0, &revision.bytes, shown);
    let input = revision.input()?;
    let bounds = bounds(options)?;
    let k_induction = options
        .get("k_induction")
        .and_then(Value::as_u64)
        .and_then(|length| u32::try_from(length).ok());
    let type_invariant = name(options, "type_invariant");
    let query = path::Query {
        type_invariant: path::layout_invariant(&input, type_invariant.as_deref()),
        bounds: &bounds,
        k_induction,
    };
    let solved = Manager::new(limits)
        .and_then(|mut manager| path::solve(&mut manager, &input, &query, limits, stream));
    Ok(match solved {
        Ok((mut row, trace)) => {
            if let Some(trace) = &trace {
                row.validated(None, trace.to_json());
            }
            stream.row(&row, trace.as_ref());
            if trace.is_some() {
                Status::Violation.exit_code()
            } else {
                Status::Success.exit_code()
            }
        }
        Err(error) => {
            stream.failure(&error);
            error.status().exit_code()
        }
    })
}

/// The named-induction check of the first revision, as
/// `check_named_induction.verify`.
fn induction<W: Write>(
    stream: &mut Stream<W>,
    revision: &Revision,
    options: &Value,
    shown: &Json,
    limits: &Limits,
) -> Result<u8, String> {
    stream.revision(0, &revision.bytes, shown);
    let input = revision.input()?;
    let question = named::Question {
        layout: text(options, "layout")?,
        candidate: text(options, "candidate")?,
        property: text(options, "property")?,
    };
    let verified = Manager::new(limits)
        .and_then(|mut manager| named::verify(&mut manager, &input, &question, limits, stream));
    Ok(match verified {
        Ok(certificate) => {
            let mut row = Row::new();
            row.insert("result", "proved");
            for (key, value) in certificate.iter() {
                row.insert(key, value.clone());
            }
            stream.row(&row, None);
            Status::Success.exit_code()
        }
        Err(error) => {
            // A candidate that is not inductive is inconclusive, not unsupported.
            stream.refuse("inconclusive", &error);
            Status::Unsupported.exit_code()
        }
    })
}

fn run(arguments: &[String]) -> Result<(), String> {
    let mut request = None;
    let mut dump_seq = None;
    let mut dump_dir = None;
    let mut image_threads = 1;
    let mut limits = Limits::default();
    let mut arguments = arguments.iter();
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "--dump-seq" => {
                let seq = arguments.next().and_then(|seq| seq.parse::<u64>().ok());
                dump_seq = Some(seq.ok_or("--dump-seq takes an event number")?);
            }
            "--image-threads" => {
                let count = arguments
                    .next()
                    .and_then(|count| count.parse::<usize>().ok());
                image_threads = count
                    .filter(|count| (1..=8).contains(count))
                    .ok_or("--image-threads takes a count from 1 to 8")?;
            }
            "--initial-predicate-above" => {
                let states = arguments
                    .next()
                    .and_then(|states| states.parse::<usize>().ok())
                    .ok_or("--initial-predicate-above takes a state count")?;
                limits = limits.with_initial_predicate_above(states);
            }
            "--dump-dir" => {
                let folder = arguments.next().ok_or("--dump-dir takes a directory")?;
                dump_dir = Some(PathBuf::from(folder));
            }
            option if option.starts_with('-') => return Err(format!("unknown option {option}")),
            path => request = Some(PathBuf::from(path)),
        }
    }
    let request = request.ok_or(
        "usage: probe [--image-threads N] [--initial-predicate-above N] \
         [--dump-seq N --dump-dir DIR] REQUEST.json",
    )?;
    let folder = request.parent().unwrap_or_else(|| Path::new("."));
    let raw = std::fs::read(&request).map_err(|error| format!("{}: {error}", request.display()))?;
    let request: Value = serde_json::from_slice(&raw)
        .map_err(|error| format!("the request is not JSON: {error}"))?;
    let empty = Value::Object(serde_json::Map::new());
    let options = request.get("options").unwrap_or(&empty);
    let shown = json(options)?;
    let revisions = revisions(&request, folder)?;
    let first = revisions.first().ok_or("the request has no revisions")?;
    let entry = text(&request, "entry")?;
    // The reachability driver binds the source model first whatever the
    // entry ends in.
    let kind = text(&request, "kind")?;
    let first_kind = match kind {
        "source" | "permuted" | "whole" => "source",
        "property" => "property",
        "path" => "path",
        "induction" => "induction",
        other => return Err(format!("unknown kind {other}")),
    };
    let dump = match (dump_seq, dump_dir) {
        (Some(seq), Some(folder)) => Some((seq, folder)),
        (None, None) => None,
        _ => return Err("--dump-seq and --dump-dir go together".to_owned()),
    };
    let mut stream = Stream::new(std::io::stdout().lock(), entry, first_kind);
    if let Some((seq, _)) = &dump {
        stream.dump_at(*seq);
    }
    let exit = match kind {
        "path" => path(&mut stream, first, options, &shown, &limits)?,
        "induction" => induction(&mut stream, first, options, &shown, &limits)?,
        _ => session(
            &mut stream,
            &revisions,
            options,
            &shown,
            image_threads,
            &limits,
        )?,
    };
    if let Some((_, folder)) = &dump {
        let failed = |error: std::io::Error| format!("{}: {error}", folder.display());
        std::fs::create_dir_all(folder).map_err(failed)?;
        for (number, diagram) in stream.dumped().iter().enumerate() {
            let text = dive_symbolic::pyjson::dumps(diagram).map_err(|error| error.to_string())?;
            std::fs::write(folder.join(format!("{number}.json")), text + "\n").map_err(failed)?;
        }
    }
    stream.end(exit).map(|_| ())
}

fn main() -> ExitCode {
    // A path that is not Unicode is a usage error, not a panic.
    let arguments: Result<Vec<String>, _> = std::env::args_os()
        .skip(1)
        .map(std::ffi::OsString::into_string)
        .collect();
    let ran = arguments
        .map_err(|argument| format!("argument {} is not Unicode", argument.display()))
        .and_then(|arguments| {
            dive_symbolic::limits::on_engine_stack(|| run(&arguments))
                .map_err(|error| error.to_string())?
        });
    match ran {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("probe: {error}");
            ExitCode::from(2)
        }
    }
}
