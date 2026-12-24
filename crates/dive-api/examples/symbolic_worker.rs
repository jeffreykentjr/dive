//! The symbolic checker with `scripts/symbolic/check.py`'s command line, over
//! the Rust engine.
//!
//! ```text
//! symbolic_worker MODULE CONFIG [--type-invariant NAME] [--exporter PATH] [--dive PATH]
//!     [--order-by-path] [--single-partition] [--refine-domains] [--prove-inductive]
//!     [--write-predicate PATH] [--verify-predicate PATH]
//!     [--property-proof NAME | --occupancy | --compiled | --finite-induction
//!      | --symbolic-path | --auto-core-args JSON]
//!     [--path-bound N]... [--k-induction N] [--write-path-receipt PATH]
//!     [--verify-path-receipt PATH] [--workers N] [--max-orbits N] [--trace PATH]
//!     [--recheck MODULE CONFIG]... [--time-limit SECONDS] [--max-memory MIB]
//! ```
//!
//! It prints the same JSON rows and exits with the same status as
//! `check.py`, so the Python tests that spawn the checker can run it
//! instead (`--checker`, `DIVE_SYMBOLIC_CHECKER`), and
//! `scripts/symbolic/run-differential.sh` uses
//! `target/release/examples/symbolic_worker` as the Rust checker. It is a test
//! seam, not shipped: `dive check --strategy ...` runs the same engine in
//! process.
//!
//! The engine exports each revision itself, so `--exporter` is accepted and
//! not used. `--dive` names the `dive` that runs `auto`'s Core fallback.
//! A command line `check.py` refuses is refused with its message and exit
//! status 2.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, ExitCode, Stdio};
use std::time::Duration;

use dive_api::symbolic::{
    self, CheckRequest, Flags, Json, Mode, Outcome, PathReceipt, Profile, Replay, Revision, Row,
    Strategy, StrategyKind,
};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let status = run(&args, &mut std::io::stdout(), &mut std::io::stderr());
    ExitCode::from(status)
}

/// The members of `check.py`'s mutually exclusive strategy group.
const EXCLUSIVE: [&str; 6] = [
    "--property-proof",
    "--occupancy",
    "--compiled",
    "--finite-induction",
    "--symbolic-path",
    "--auto-core-args",
];

/// A parsed command line.
#[derive(Debug, Default)]
pub struct Parsed {
    /// The options as the rule table reads them.
    pub flags: Flags,
    module: Option<PathBuf>,
    config: Option<PathBuf>,
    type_invariant: Option<String>,
    dive: Option<PathBuf>,
    auto_core_args: Option<Vec<String>>,
    write_predicate: Option<PathBuf>,
    verify_predicate: Option<PathBuf>,
    write_path_receipt: Option<PathBuf>,
    verify_path_receipt: Option<PathBuf>,
    trace: Option<PathBuf>,
    recheck: Vec<(PathBuf, PathBuf)>,
    time_limit: Option<f64>,
    max_memory: Option<u64>,
}

/// The largest `--max-memory`: `sys.maxsize >> 20`.
const MAX_MIB: u64 = (u64::MAX >> 1) >> 20;

/// Whether argparse reads `word` as a negative number, a value, rather than
/// an option: `^-\d+$|^-\d*\.\d+$`.
fn negative_number(word: &str) -> bool {
    let Some(number) = word.strip_prefix('-') else {
        return false;
    };
    let digits = |text: &str| text.bytes().all(|byte| byte.is_ascii_digit());
    match number.split_once('.') {
        None => !number.is_empty() && digits(number),
        Some((whole, part)) => digits(whole) && !part.is_empty() && digits(part),
    }
}

/// `int(value)` as argparse calls it for an option of type `int`.
fn int(option: &str, value: &str) -> Result<i64, String> {
    symbolic::parse_int(option, value).map_err(|error| error.message().to_owned())
}

/// Parses `args` as `check.py`'s argument parser does, before its rules.
///
/// # Errors
///
/// argparse's message for the first argument it rejects.
#[allow(
    clippy::too_many_lines,
    reason = "one option table, option for option with check.py's parser"
)]
pub fn parse(args: &[String]) -> Result<Parsed, String> {
    let mut parsed = Parsed::default();
    let mut positional = Vec::new();
    let mut unrecognized = Vec::new();
    let mut group: Option<&'static str> = None;
    let mut words = args.iter();
    while let Some(word) = words.next() {
        if word == "--" {
            positional.extend(words.by_ref().cloned());
            break;
        }
        if !word.starts_with('-') || word == "-" || negative_number(word) {
            positional.push(word.clone());
            continue;
        }
        let (option, inline) = match word.split_once('=') {
            Some((option, value)) if option.starts_with("--") => (option, Some(value.to_owned())),
            _ => (word.as_str(), None),
        };
        let mut value = || -> Result<String, String> {
            if let Some(value) = &inline {
                return Ok(value.clone());
            }
            match words.clone().next() {
                Some(next) if !next.starts_with('-') || negative_number(next) => {
                    words.next();
                    Ok(next.clone())
                }
                _ => Err(format!("argument {option}: expected one argument")),
            }
        };
        if let Some(member) = EXCLUSIVE.iter().find(|member| **member == option) {
            match group {
                Some(earlier) if earlier != *member => {
                    return Err(format!(
                        "argument {member}: not allowed with argument {earlier}"
                    ));
                }
                _ => group = Some(member),
            }
        }
        let switch = |set: &mut bool| {
            if let Some(value) = &inline {
                return Err(format!(
                    "argument {option}: ignored explicit argument '{value}'"
                ));
            }
            *set = true;
            Ok(())
        };
        let flags = &mut parsed.flags;
        match option {
            "--type-invariant" => {
                let name = value()?;
                flags.type_invariant = !name.is_empty();
                parsed.type_invariant = Some(name);
            }
            "--exporter" => {
                value()?;
            }
            "--dive" => parsed.dive = Some(PathBuf::from(value()?)),
            "--order-by-path" => switch(&mut flags.order_by_path)?,
            "--single-partition" => switch(&mut flags.single_partition)?,
            "--refine-domains" => switch(&mut flags.refine_domains)?,
            "--prove-inductive" => switch(&mut flags.prove_inductive)?,
            "--write-predicate" => {
                parsed.write_predicate = Some(PathBuf::from(value()?));
                flags.write_predicate = true;
            }
            "--verify-predicate" => {
                parsed.verify_predicate = Some(PathBuf::from(value()?));
                flags.verify_predicate = true;
            }
            "--property-proof" => flags.property_proof = Some(value()?),
            "--occupancy" => {
                switch(&mut true)?;
                flags.strategy = StrategyKind::Occupancy;
            }
            "--compiled" => {
                switch(&mut true)?;
                flags.strategy = StrategyKind::Compiled;
            }
            "--finite-induction" => {
                switch(&mut true)?;
                flags.strategy = StrategyKind::FiniteInduction;
            }
            "--symbolic-path" => {
                switch(&mut true)?;
                flags.strategy = StrategyKind::SymbolicPath;
            }
            "--auto-core-args" => {
                let text = value()?;
                let core = serde_json::from_str::<Vec<String>>(&text).map_err(|_| {
                    format!("argument --auto-core-args: invalid loads value: '{text}'")
                })?;
                parsed.auto_core_args = Some(core);
                flags.strategy = StrategyKind::Auto;
            }
            "--path-bound" => flags.path_bounds.push(int(option, &value()?)?),
            "--k-induction" => flags.k_induction = Some(int(option, &value()?)?),
            "--write-path-receipt" => {
                parsed.write_path_receipt = Some(PathBuf::from(value()?));
                flags.write_path_receipt = true;
            }
            "--verify-path-receipt" => {
                parsed.verify_path_receipt = Some(PathBuf::from(value()?));
                flags.verify_path_receipt = true;
            }
            "--workers" => {
                let workers = int(option, &value()?)?;
                if !(1..=8).contains(&workers) {
                    return Err(format!(
                        "argument --workers: invalid choice: {workers} (choose from 1, 2, 3, 4, 5, 6, 7, 8)"
                    ));
                }
                flags.workers = Some(workers);
            }
            "--max-orbits" => flags.max_orbits = Some(int(option, &value()?)?),
            "--trace" => {
                parsed.trace = Some(PathBuf::from(value()?));
                flags.trace = true;
            }
            "--recheck" => {
                let mut next = words.clone();
                let operand = |word: Option<&String>| {
                    word.filter(|word| !word.starts_with('-') || negative_number(word))
                        .map(PathBuf::from)
                };
                let (Some(module), Some(config), None) =
                    (operand(next.next()), operand(next.next()), &inline)
                else {
                    return Err("argument --recheck: expected 2 arguments".to_owned());
                };
                words.nth(1);
                parsed.recheck.push((module, config));
                flags.recheck = true;
            }
            "--time-limit" => {
                let text = value()?;
                let seconds = text.trim().parse::<f64>().map_err(|_| {
                    format!("argument --time-limit: invalid positive_seconds value: '{text}'")
                })?;
                if !seconds.is_finite() || seconds <= 0.0 {
                    return Err(
                        "argument --time-limit: expected positive finite seconds".to_owned()
                    );
                }
                parsed.time_limit = Some(seconds);
            }
            "--max-memory" => {
                let text = value()?;
                let mib = match symbolic::parse_int("--max-memory", &text) {
                    Ok(mib) => mib,
                    // Past 64 bits is past `sys.maxsize >> 20` too.
                    Err(_) if symbolic::int_like(&text) => i64::MAX,
                    Err(_) => {
                        return Err(format!(
                            "argument --max-memory: invalid positive_mib value: '{text}'"
                        ));
                    }
                };
                match u64::try_from(mib) {
                    Ok(mib @ 1..=MAX_MIB) => {
                        parsed.max_memory = Some(mib);
                    }
                    _ => {
                        return Err(
                            "argument --max-memory: expected a positive number of MiB".to_owned()
                        );
                    }
                }
            }
            _ => unrecognized.push(word.clone()),
        }
    }
    let mut positional = positional.into_iter();
    parsed.module = positional.next().map(PathBuf::from);
    parsed.config = positional.next().map(PathBuf::from);
    match (&parsed.module, &parsed.config) {
        (None, _) => {
            return Err("the following arguments are required: module, config".to_owned());
        }
        (Some(_), None) => return Err("the following arguments are required: config".to_owned()),
        _ => {}
    }
    unrecognized.extend(positional);
    if !unrecognized.is_empty() {
        return Err(format!(
            "unrecognized arguments: {}",
            unrecognized.join(" ")
        ));
    }
    Ok(parsed)
}

/// The request a command line that passed the rules asks for.
///
/// # Errors
///
/// A number the typed request cannot hold.
pub fn request(parsed: &Parsed) -> Result<CheckRequest, String> {
    let flags = &parsed.flags;
    let workers = u8::try_from(flags.workers.unwrap_or(1)).unwrap_or(1);
    let strategy = match flags.strategy {
        StrategyKind::Occupancy => Strategy::occupancy(
            flags
                .max_orbits
                .map(|orbits| u64::try_from(orbits).unwrap_or(0)),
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
            PathReceipt::new(
                parsed.write_path_receipt.clone(),
                parsed.verify_path_receipt.clone(),
            ),
        ),
        StrategyKind::Auto => Strategy::auto(workers),
        _ => Strategy::Symbolic,
    };
    let (Some(module), Some(config)) = (&parsed.module, &parsed.config) else {
        return Err("the following arguments are required: module, config".to_owned());
    };
    let mut request = CheckRequest::new(module.clone(), config.clone(), strategy);
    request.revisions.extend(
        parsed
            .recheck
            .iter()
            .map(|(module, config)| Revision::new(module, config)),
    );
    request.mode = match &flags.property_proof {
        Some(property) => Mode::PropertyProof {
            property: property.clone(),
        },
        None if flags.prove_inductive => Mode::ProveInductive,
        None => Mode::Search,
    };
    // The profile comes from `DIVE_COMPAT`, by the rule `dive check` uses.
    request.compat_tlc =
        dive_api::compat_tlc_from_env(None).map_err(|unknown| unknown.to_string())?;
    request.type_invariant.clone_from(&parsed.type_invariant);
    request.refine_domains = flags.refine_domains;
    request.write_predicate.clone_from(&parsed.write_predicate);
    request
        .verify_predicate
        .clone_from(&parsed.verify_predicate);
    request.trace.clone_from(&parsed.trace);
    // Python waits that long; past what a `Duration` holds there is no limit.
    request.budget.time_limit = parsed
        .time_limit
        .and_then(|seconds| Duration::try_from_secs_f64(seconds).ok());
    // check.py gives auto half of physical memory only when neither its own
    // options nor Core's name a memory budget.
    let core_memory = parsed
        .auto_core_args
        .iter()
        .flatten()
        .any(|arg| arg == "--max-memory" || arg.starts_with("--max-memory="));
    request.budget.max_memory = match parsed.max_memory {
        Some(mib) => Some(mib << 20),
        None if core_memory => Some(u64::MAX),
        None => None,
    };
    // Differential runs exercise the same oracle argv at more than one
    // image width without passing an unknown argument to Python.
    request.budget.image_threads = std::env::var("DIVE_TEST_IMAGE_THREADS")
        .ok()
        .and_then(|text| text.parse().ok())
        .filter(|count| (1..=8).contains(count))
        .unwrap_or(1);
    request.ablation.order_by_path = flags.order_by_path;
    request.ablation.single_partition = flags.single_partition;
    Ok(request)
}

/// Prints `row` as one line, as Python's `json.dumps` writes it.
fn print(out: &mut dyn Write, row: &Row) {
    let line = row
        .dumps()
        .or_else(|error| Row::terminal(&error).dumps())
        .unwrap_or_else(|error| format!("{{\"verdict\": \"error\", \"reason\": \"{error}\"}}"));
    let _ = writeln!(out, "{line}");
    let _ = out.flush();
}

/// Runs the checker on `args`, printing rows to `out` and refusals to
/// `err`, and returns the exit status.
pub fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    let refuse = |err: &mut dyn Write, message: &str| {
        let _ = writeln!(err, "symbolic_worker: error: {message}");
        2
    };
    let parsed = match parse(args) {
        Ok(parsed) => parsed,
        Err(message) => return refuse(err, &message),
    };
    if let Err(error) = symbolic::usage(&parsed.flags) {
        return refuse(err, error.message());
    }
    let request = match request(&parsed) {
        Ok(request) => request,
        Err(message) => return refuse(err, &message),
    };
    let mut inconclusive = false;
    let outcome = symbolic::check(&request, &mut |row| {
        inconclusive |= row.get("verdict").and_then(Json::as_str) == Some("induction-inconclusive");
        print(out, row);
    });
    match outcome {
        Err(error) => refuse(err, error.message()),
        // `check.py` exits 0 for an induction step that does not close;
        // the library calls it unsupported, as `dive check` does.
        Ok(Outcome::Done(_)) if inconclusive => 0,
        Ok(Outcome::Done(status)) => status.exit_code(),
        Ok(Outcome::UseCore { reason, .. }) => core(&parsed, &request, &reason, out, err),
        Ok(_) => 3,
    }
}

/// `auto.py`'s `check_core`: runs `dive check` on the user's Core arguments
/// and stamps an independently replayed counterexample.
fn core(
    parsed: &Parsed,
    request: &CheckRequest,
    reason: &str,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    let _ = writeln!(err, "dive: auto selected Core ({reason})");
    let _ = err.flush();
    let dive = parsed
        .dive
        .clone()
        .unwrap_or_else(|| PathBuf::from("target/release/dive"));
    let ended = |row: &Row, status: u8, out: &mut dyn Write| {
        print(out, row);
        status
    };
    let fail = |verdict: &str, reason: String, status: u8, out: &mut dyn Write| {
        let mut row = Row::new();
        row.insert("verdict", verdict).insert("reason", reason);
        ended(&row, status, out)
    };
    let child = Command::new(&dive)
        .arg("check")
        .args(parsed.auto_core_args.iter().flatten())
        .stdout(Stdio::piped())
        .output();
    let child = match child {
        Ok(child) => child,
        Err(error) => {
            return fail("error", format!("FileNotFoundError: {error}"), 3, out);
        }
    };
    let Some(code) = child.status.code() else {
        #[cfg(unix)]
        let signal = std::os::unix::process::ExitStatusExt::signal(&child.status).unwrap_or(0);
        #[cfg(not(unix))]
        let signal = 0;
        return fail(
            "stopped",
            format!("Core terminated by signal {signal}"),
            4,
            out,
        );
    };
    let stdout = String::from_utf8_lossy(&child.stdout);
    if !stdout.is_empty() {
        let Ok(mut row) = serde_json::from_str::<serde_json::Value>(&stdout) else {
            return fail(
                "error",
                "JSONDecodeError: Core printed a report that is not JSON".to_owned(),
                3,
                out,
            );
        };
        let mut row = json(&row.take());
        if let Some(trace) = row.get("counterexample").and_then(|c| c.get("trace")) {
            let seed = row
                .get("options")
                .and_then(|options| options.get("seed"))
                .and_then(Json::as_int)
                .map(ToString::to_string)
                .and_then(|seed| seed.parse::<i64>().ok())
                .unwrap_or(0);
            let Some(revision) = request.revisions.first() else {
                return fail("error", "missing TLA+ module".to_owned(), 3, out);
            };
            let profile = row
                .get("options")
                .and_then(|options| options.get("profile"))
                .and_then(Json::as_str);
            let profile = if profile == Some("tlc") {
                Profile::Tlc
            } else {
                Profile::Default
            };
            // auto.py replays with `--fp 0`.
            let replay = Replay::seeded(profile, u64::from_ne_bytes(seed.to_ne_bytes()), 0);
            if symbolic::validate_trace(revision, trace, replay).is_err() {
                let tail: String = {
                    let skip = stdout.chars().count().saturating_sub(500);
                    stdout.chars().skip(skip).collect()
                };
                return fail(
                    "error",
                    format!("RuntimeError: independent Core trace validation failed: {tail}"),
                    3,
                    out,
                );
            }
            if let Json::Object(fields) = &mut row
                && let Some(Json::Object(counterexample)) =
                    fields.get_mut(&"counterexample".to_owned())
            {
                counterexample.insert("validation".to_owned(), Json::from("valid"));
            }
        }
        let line = dive_symbolic::pyjson::dumps(&row).unwrap_or_default();
        let _ = writeln!(out, "{line}");
    }
    u8::try_from(code).unwrap_or(3)
}

/// `value` as the engine's JSON, keeping `serde_json`'s member order.
fn json(value: &serde_json::Value) -> Json {
    match value {
        serde_json::Value::Null => Json::Null,
        serde_json::Value::Bool(flag) => Json::Bool(*flag),
        serde_json::Value::Number(number) => number
            .as_i64()
            .map(Json::from)
            .or_else(|| number.as_u64().map(Json::from))
            .unwrap_or_else(|| Json::Float(number.as_f64().unwrap_or(f64::NAN))),
        serde_json::Value::String(text) => Json::Str(text.clone()),
        serde_json::Value::Array(items) => Json::Array(items.iter().map(json).collect()),
        serde_json::Value::Object(members) => Json::object(
            members
                .iter()
                .map(|(key, value)| (key.clone(), json(value))),
        ),
    }
}
