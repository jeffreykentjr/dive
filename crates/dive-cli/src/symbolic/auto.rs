//! `--strategy auto`: which requests may try a finite representation, and
//! the fallback to Core.

use std::process::ExitCode;
use std::time::Duration;

use dive_api::symbolic::{Profile, Replay, Revision, Row};

// Only a single explicit selector may be removed. Leave duplicates for the
// regular strategy parser to reject, even when the first selector is auto.
pub(super) fn without_auto(args: &[String]) -> Option<Vec<String>> {
    let mut selectors = args
        .iter()
        .enumerate()
        .filter(|(_, arg)| arg.as_str() == "--strategy" || arg.starts_with("--strategy="));
    let (start, flag) = selectors.next()?;
    if selectors.next().is_some() {
        return None;
    }
    let count = match flag.as_str() {
        "--strategy=auto" => 1,
        "--strategy" if args.get(start + 1).is_some_and(|s| s == "auto") => 2,
        _ => return None,
    };
    let mut ordinary = args.to_vec();
    ordinary.drain(start..start + count);
    Some(ordinary)
}

// Core owns every other option, including non-JSON reporting, compatibility,
// limits on state counts and changes to the model's search path.
pub(super) fn finite_request(args: &[String]) -> bool {
    if std::env::vars_os().any(|(key, _)| {
        matches!(
            key.to_str(),
            Some("DIVE_CORE_OPT" | "DIVE_CHAOS" | "DIVE_NATIVE_ATOM_AUDIT")
        )
    }) {
        return false;
    }
    let mut compat = None;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        if !arg.starts_with('-') {
            continue;
        }
        let (key, inline) = arg
            .split_once('=')
            .map_or((arg.as_str(), None), |(k, v)| (k, Some(v)));
        let value = inline.or_else(|| it.next().map(String::as_str));
        match (key, value) {
            ("--config" | "--init" | "--next" | "--time-limit" | "--max-memory", Some(_))
            | ("--output", Some("json"))
            | ("--exit-codes", Some("native" | "tlc")) => {}
            ("--compat", Some(v)) => compat = Some(v),
            ("--workers", Some(v)) if v.parse::<u8>().is_ok_and(|w| (1..=8).contains(&w)) => {}
            _ => return false,
        }
    }
    // Only the default profile has finite strategies; Core runs the TLC one
    // and reports an unknown name.
    let environment = std::env::var_os("DIVE_COMPAT").map(|v| v.to_string_lossy().into_owned());
    matches!(
        dive_api::compat_tlc(compat, environment.as_deref()),
        Ok(false)
    )
}

/// The options only the finite strategies read. `auto` takes
/// `--type-invariant` and leaves it out of a Core fallback; it refuses the
/// others by name, since Core cannot read them.
pub(super) const FINITE_ONLY: [&str; 16] = [
    "--type-invariant",
    "--property-proof",
    "--write-predicate",
    "--verify-predicate",
    "--trace",
    "--run-dir",
    "--max-orbits",
    "--path-bound",
    "--transition-filter",
    "--invariant-filter",
    "--k-induction",
    "--write-path-receipt",
    "--verify-path-receipt",
    "--recheck",
    "--prove-inductive",
    "--refine-domains",
];

/// `args` without `--type-invariant NAME`, which only selects the finite
/// layout: Core checks every configured invariant without it.
pub(super) fn for_core(args: &[String]) -> Vec<String> {
    let mut core = Vec::with_capacity(args.len());
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        if arg == "--type-invariant" {
            it.next();
        } else if !arg.starts_with("--type-invariant=") {
            core.push(arg.clone());
        }
    }
    core
}

/// Why auto refuses `args`: the first option only another finite strategy
/// reads, which Core cannot take either.
pub(super) fn refusal(args: &[String]) -> Option<String> {
    let option = args.iter().find_map(|arg| {
        let key = arg.split_once('=').map_or(arg.as_str(), |(key, _)| key);
        FINITE_ONLY
            .iter()
            .find(|option| **option == key && **option != "--type-invariant")
    })?;
    Some(format!(
        "--strategy auto does not take {option}: auto checks one configuration \
         exhaustively, and Core does not read it; choose the strategy that does"
    ))
}

pub(super) fn ordinary(
    args: &[String],
    out: &mut impl std::io::Write,
    err: &mut impl std::io::Write,
) -> ExitCode {
    let _ = writeln!(err, "dive: auto selected Core");
    super::super::check_command(args, out, err)
}

/// `args` with every `--time-limit` set to `remaining`, the part of the
/// invocation's limit the finite attempt left, in whole milliseconds and at
/// least one, so that the Core fallback stays within the user's bound. A
/// spent limit stops Core at once. `None` leaves `args` as they are.
pub(super) fn with_time_limit(args: &[String], remaining: Option<Duration>) -> Vec<String> {
    let Some(remaining) = remaining else {
        return args.to_vec();
    };
    let millis = u64::try_from(remaining.as_millis())
        .unwrap_or(u64::MAX)
        .max(1);
    let value = format!("{millis}ms");
    let mut limited = Vec::with_capacity(args.len());
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        if arg == "--time-limit" {
            limited.push(arg.clone());
            if it.next().is_some() {
                limited.push(value.clone());
            }
        } else if arg.starts_with("--time-limit=") {
            limited.push(format!("--time-limit={value}"));
        } else {
            limited.push(arg.clone());
        }
    }
    limited
}

/// Whether `args` ask Core for a JSON report.
pub(super) fn json_output(args: &[String]) -> bool {
    let mut json = false;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.split_once('=') {
            Some(("--output", value)) => json = value == "json",
            _ if arg == "--output" => json = it.next().is_some_and(|value| value == "json"),
            _ => {}
        }
    }
    json
}

/// The counterexample endings `dive-trace` validates in full, whose Core
/// traces auto replays: a false invariant or action property, a deadlock, a
/// lasso or stuttering liveness word, and a bad prefix.
const REPLAYED: [&str; 6] = [
    "invariant",
    "property",
    "deadlock",
    "lasso",
    "stuttering",
    "bad-prefix",
];

/// The Core check of `args`, the user's arguments without the selector,
/// after the engine found no finite representation of `revision`: the same
/// store and output format the user asked for (#1412). A JSON report's
/// counterexample is replayed independently with Core's seed and stamped
/// `counterexample.validation` when `dive-trace` validates its ending in
/// full ([`REPLAYED`]). Any other report, such as an evaluation error, an
/// assertion or an incomplete state, is Core's report unchanged, as plain
/// `dive check --output json` prints it.
pub(super) fn use_core(
    args: &[String],
    revision: &Revision,
    reason: &str,
    out: &mut impl std::io::Write,
    err: &mut impl std::io::Write,
) -> ExitCode {
    let _ = writeln!(err, "dive: auto selected Core ({reason})");
    if !json_output(args) {
        return super::super::check_command(args, out, err);
    }
    let mut printed = Vec::new();
    let status = super::super::check_command(args, &mut printed, err);
    let Ok(mut report) = serde_json::from_slice::<serde_json::Value>(&printed) else {
        let _ = out.write_all(&printed);
        return status;
    };
    let seed = report["options"]["seed"]
        .as_i64()
        .map(|seed| u64::from_ne_bytes(seed.to_ne_bytes()));
    let profile = if report["options"]["profile"] == "tlc" {
        Profile::Tlc
    } else {
        Profile::Default
    };
    let counterexample = &mut report["counterexample"];
    // Core has already refuted an `invalid` one and exits 4 with its trace.
    if let Some(trace) = counterexample
        .get("trace")
        .filter(|_| counterexample["validation"] != "invalid")
        .filter(|trace| REPLAYED.contains(&trace["ending"]["kind"].as_str().unwrap_or_default()))
    {
        let trace = dive_api::symbolic::Json::from(trace);
        let replayed = dive_api::symbolic::validate_trace(
            revision,
            &trace,
            Replay::seeded(profile, seed.unwrap_or(0), 0),
        );
        if let Err(reason) = replayed {
            let mut row = Row::new();
            row.insert("verdict", "error").insert(
                "reason",
                format!("RuntimeError: independent Core trace validation failed: {reason}"),
            );
            super::print(out, &row);
            return ExitCode::from(dive_api::exit::INTERNAL);
        }
        counterexample["validation"] = serde_json::Value::from("valid");
        // Core may have left the counterexample undecided, and said why.
        let undecided = counterexample
            .as_object_mut()
            .and_then(|fields| fields.remove("validation_reason"));
        if let (Some(reason), Some(notes)) = (
            undecided.as_ref().and_then(serde_json::Value::as_str),
            report["notes"].as_array_mut(),
        ) {
            notes.retain(|note| note.as_str().is_none_or(|note| !note.ends_with(reason)));
        }
    }
    let _ = writeln!(out, "{report}");
    status
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::with_time_limit;

    fn args(text: &str) -> Vec<String> {
        text.split(' ').map(str::to_owned).collect()
    }

    #[test]
    fn the_core_fallback_gets_the_remaining_time() {
        let remaining = Some(Duration::from_micros(2_500_900));
        assert_eq!(
            with_time_limit(&args("M.tla --time-limit 10s --output json"), remaining),
            args("M.tla --time-limit 2500ms --output json")
        );
        assert_eq!(
            with_time_limit(&args("M.tla --time-limit=1m"), remaining),
            args("M.tla --time-limit=2500ms")
        );
        assert_eq!(
            with_time_limit(&args("M.tla --time-limit 5"), Some(Duration::ZERO)),
            args("M.tla --time-limit 1ms")
        );
        let unlimited = args("M.tla --output json");
        assert_eq!(with_time_limit(&unlimited, None), unlimited);
    }
}
