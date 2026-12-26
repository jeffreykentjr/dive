//! One-step assertion checks.

use std::io::Write;
use std::path::Path;
use std::process::ExitCode;

use dive_api::symbolic::{self, ExportError, Profile};
use dive_api::trace::Ending;
use serde_json::json;

use crate::{EXIT_REJECTED, EXIT_UNSUPPORTED, EXIT_USAGE};

struct Request<'a> {
    file: &'a str,
    before: &'a str,
    action: &'a str,
    assertion: &'a str,
    profile: Profile,
    config: Option<&'a str>,
    trace: Option<&'a str>,
    json: bool,
}

fn parse(args: &[String]) -> Result<Request<'_>, String> {
    let mut positional = Vec::new();
    let mut args = args.iter().map(String::as_str);
    let mut config = None;
    let mut trace = None;
    let mut profile = None;
    let mut json = false;
    while let Some(arg) = args.next() {
        match arg {
            "--config" | "--trace" => {
                let value = args.next().ok_or_else(|| format!("{arg} needs a file"))?;
                let slot = if arg == "--trace" {
                    &mut trace
                } else {
                    &mut config
                };
                if slot.replace(value).is_some() {
                    return Err(format!("{arg} given twice"));
                }
            }
            "--compat=tlc" => profile = Some(Profile::Tlc),
            "--compat=dive" => profile = Some(Profile::Default),
            "--output" => {
                json = match args.next() {
                    Some("json") => true,
                    Some("human") => false,
                    _ => return Err("--output expects human or json".to_owned()),
                }
            }
            s if s.starts_with('-') => return Err(format!("unknown option {s} for dive test")),
            s => positional.push(s),
        }
    }
    let [file, before, action, assertion] = positional.as_slice() else {
        return Err("expected dive test FILE.tla BEFORE ACTION ASSERTION".to_owned());
    };
    Ok(Request {
        file,
        before,
        action,
        assertion,
        profile: profile.map_or_else(symbolic::environment_profile, Ok)?,
        config,
        trace,
        json,
    })
}

pub(super) fn command(args: &[String], out: &mut impl Write, err: &mut impl Write) -> ExitCode {
    let request = match parse(args) {
        Ok(r) => r,
        Err(reason) => {
            let _ = writeln!(err, "error: {reason}");
            return ExitCode::from(EXIT_USAGE);
        }
    };
    let constants = match request.config.map(std::fs::read_to_string).transpose() {
        Ok(s) => s.unwrap_or_default(),
        Err(error) => {
            let _ = writeln!(err, "error reading test configuration: {error}");
            return ExitCode::from(EXIT_USAGE);
        }
    };
    let result = symbolic::test_action(
        Path::new(request.file),
        &constants,
        request.before,
        request.action,
        request.assertion,
        request.profile,
    );
    let mut report = json!({
        "schema_version": dive_api::REPORT_SCHEMA_VERSION,
        "command": "test", "before": request.before, "action": request.action,
        "assertion": request.assertion,
    });
    let (verdict, code) = match result {
        Ok(None) => ("success", 0),
        Ok(Some(doc)) => {
            let blocked = matches!(doc.ending, Some(Ending::Deadlock));
            let trace = doc.to_json();
            if let Some(file) = request.trace
                && let Err(error) = save(file, &trace)
            {
                let _ = writeln!(err, "error writing {file}: {error}");
                return ExitCode::from(EXIT_USAGE);
            }
            report["trace_validated"] = json!(true);
            report["counterexample"] = json!({"trace":trace});
            if blocked {
                ("deadlock", 11)
            } else {
                ("assertion-violation", 12)
            }
        }
        Err(error) => {
            report["reason"] = json!(error.to_string());
            match error {
                ExportError::Unsupported { .. } => ("unsupported", EXIT_UNSUPPORTED),
                ExportError::Limit { .. } => ("stopped", 5),
                ExportError::Internal { .. } => ("error", 4),
                _ => ("rejected", EXIT_REJECTED),
            }
        }
    };
    report["verdict"] = json!(verdict);
    if request.json {
        let _ = writeln!(out, "{report}");
    } else {
        let _ = writeln!(
            out,
            "{} -> {} -> {}: {verdict}",
            request.before, request.action, request.assertion
        );
        if let Some(reason) = report["reason"].as_str() {
            let _ = writeln!(out, "{reason}");
        }
        if let Some(witness) = report.get("counterexample") {
            let _ = writeln!(out, "{}", witness["trace"]);
        }
    }
    ExitCode::from(code)
}

fn save(path: &str, trace: &serde_json::Value) -> std::io::Result<()> {
    let mut file = std::fs::File::create_new(path)?;
    writeln!(file, "{trace}")
}
