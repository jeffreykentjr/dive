//! Check a bound whole-values model, optionally restricted to one initial cell.
//!
//! `whole_cells [--trace] [NAME=VALUE ...] < bound.json`
//!
//! The document is the safety export from `symbolic_input`. The optional values
//! use the trace's JSON notation. `--trace` includes a counterexample candidate;
//! callers independently replay it before publishing.
use std::collections::BTreeSet;
use std::io::{self, Write};
use std::process::ExitCode;

use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::session::DEFAULT_TYPE_INVARIANT;
use dive_symbolic::whole::value::WValue;
use dive_symbolic::{Error, Json, Limits, SymbolicInput, pyjson, whole};
use serde_json::Value;

fn fixed_value(text: &str) -> Result<WValue, Error> {
    if let Ok(number) = text.parse() {
        return Ok(WValue::Int(number));
    }
    let value = serde_json::from_str(text)
        .map_err(|error| Error::refusal(format!("invalid fixed value: {error}")))?;
    whole_value(value)
}

fn whole_value(value: Value) -> Result<WValue, Error> {
    let invalid = || Error::refusal("fixed values use an integer, string, set or record");
    match value {
        Value::Number(number) => number
            .to_string()
            .parse()
            .map(WValue::Int)
            .map_err(|_| invalid()),
        Value::String(value) => Ok(WValue::from(value.as_str())),
        Value::Object(mut members) if members.len() == 1 => {
            if let Some(Value::Array(values)) = members.remove("set") {
                return values
                    .into_iter()
                    .map(whole_value)
                    .collect::<Result<Vec<_>, _>>()
                    .map(WValue::set);
            }
            if let Some(Value::Object(fields)) = members.remove("record") {
                return fields
                    .into_iter()
                    .map(|(name, value)| Ok((name.into(), whole_value(value)?)))
                    .collect::<Result<Vec<_>, _>>()
                    .map(WValue::record);
            }
            Err(invalid())
        }
        _ => Err(invalid()),
    }
}

fn check(input: &SymbolicInput, args: &[String]) -> Result<Json, Error> {
    let layout = input
        .ir
        .root_def(DEFAULT_TYPE_INVARIANT)
        .ok_or_else(|| Error::refusal("expected a TypeInvariant layout"))?;
    let limits = Limits::default();
    let mut model = whole::bind(input, input.ir.def(layout).body, &limits)?;
    let mut fixed = Vec::new();
    let mut names = BTreeSet::new();
    let mut trace = false;
    for arg in args {
        if arg == "--trace" {
            trace = true;
            continue;
        }
        let (name, value) = arg
            .split_once('=')
            .ok_or_else(|| Error::refusal("expected --trace or NAME=VALUE"))?;
        let index = model
            .state()
            .names()
            .iter()
            .position(|candidate| candidate == name)
            .ok_or_else(|| Error::refusal(format!("unknown fixed variable {name}")))?;
        if !names.insert(index) {
            return Err(Error::refusal(format!("duplicate fixed variable {name}")));
        }
        fixed.push((index, fixed_value(value)?));
    }
    let (result, _) = whole::search::check_values(&mut model, &fixed, trace, false)?;
    Ok(result.to_json())
}

fn run() -> Result<(), Error> {
    let args = std::env::args_os()
        .skip(1)
        .map(|arg| {
            arg.into_string()
                .map_err(|_| Error::refusal("expected UTF-8 cell arguments"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let input: SymbolicInput = serde_json::from_reader(io::stdin().lock())
        .map_err(|error| Error::refusal(format!("invalid bound safety document: {error}")))?;
    let row = on_engine_stack(|| check(&input, &args))??;
    let text = pyjson::dumps(&row)?;
    writeln!(io::stdout().lock(), "{text}").map_err(|error| Error::Bug(error.to_string()))
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(error.status().exit_code())
        }
    }
}
