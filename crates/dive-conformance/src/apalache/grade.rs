//! Runs `dive` on a golden's question and grades the two answers.
//!
//! Only `agree` is agreement. A question Apalache cannot answer, dive cannot
//! be asked, or whose difference Apalache does not define is reported under
//! its own grade and never counts.

use super::{Golden, Kind, Query, Verdict, Workspace, corpus_root, oracle, workspace};
use crate::cache::Cache;
use crate::config::Config;
use crate::error::{Error, Result};
use crate::util::TempDir;
use serde::Serialize;
use serde_json::Value;
use std::io::Write as _;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

/// How dive's answer compares.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Grade {
    /// Same verdict; for a violation, same length and a violated property.
    Agree,
    /// A different answer.
    Disagree,
    /// Apalache does not decide this difference (deadlock, partial operator).
    Masked,
    /// Apalache refuses the question.
    OracleRefused,
    /// dive has no command for the question yet.
    NoDiveCommand,
    /// dive refused.
    DiveUnsupported,
    /// dive stopped at a resource limit.
    DiveInconclusive,
}

/// What dive said.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Observed {
    /// The report's `verdict`.
    pub verdict: String,
    /// The violated property.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub property: Option<String>,
    /// Transitions in the counterexample.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub length: Option<u32>,
    /// The report's `reason`, or the first line of stderr without a report.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

/// Grades a bounded golden against dive's report.
#[must_use]
pub fn grade(golden: &Golden, seen: &Observed) -> Grade {
    if golden.verdict == Verdict::Refused {
        return Grade::OracleRefused;
    }
    let Some(answer) = golden.answers.first() else {
        return Grade::Disagree;
    };
    match seen.verdict.as_str() {
        "unsupported" => Grade::DiveUnsupported,
        "stopped" => Grade::DiveInconclusive,
        // Apalache evaluates partial operators to arbitrary values and is
        // asked not to look for deadlocks.
        "execution-error" | "deadlock" => Grade::Masked,
        // With deadlock off, the two "nothing found" verdicts differ only in
        // whether executions reach the bound.
        "bounded-safe" | "executions-too-short" | "success" => {
            if golden.verdict == Verdict::Violation {
                Grade::Disagree
            } else {
                Grade::Agree
            }
        }
        "invariant-violation" => {
            let property = seen
                .property
                .as_ref()
                .is_some_and(|p| answer.violated.contains(p));
            if golden.verdict == Verdict::Violation
                && property
                && seen.length == answer.violation_length
            {
                Grade::Agree
            } else {
                Grade::Disagree
            }
        }
        _ => Grade::Disagree,
    }
}

/// Whether `dive check` can be asked this question.
fn askable(q: &Query) -> bool {
    q.kind == Kind::Bounded
        && q.cinit.is_none()
        && q.init.is_none()
        && q.next.is_none()
        && (q.config.is_some() || q.local_config.is_some())
}

/// `cfg` with deadlock checking off. The symbolic strategies take that only
/// from the cfg.
fn without_deadlock(cfg: &str) -> String {
    let mut out = String::new();
    for line in cfg.lines() {
        let line = line
            .replace("CHECK_DEADLOCK TRUE", "")
            .replace("CHECK_DEADLOCK FALSE", "");
        out.push_str(&line);
        out.push('\n');
    }
    out.push_str("CHECK_DEADLOCK FALSE\n");
    out
}

/// Copies the library modules the spec directory lacks beside the module: the
/// symbolic strategies take no library path.
fn add_libraries(module: &Path, libraries: &[std::path::PathBuf]) -> Result<()> {
    let Some(dir) = module.parent() else {
        return Ok(());
    };
    for library in libraries {
        let entries = std::fs::read_dir(library).map_err(|e| Error::io(library, &e))?;
        for entry in entries {
            let from = entry.map_err(|e| Error::io(library, &e))?.path();
            let Some(name) = from.file_name() else {
                continue;
            };
            let to = dir.join(name);
            if from.extension().is_some_and(|x| x == "tla") && !to.exists() {
                std::fs::copy(&from, &to).map_err(|e| Error::io(&from, &e))?;
            }
        }
    }
    Ok(())
}

/// The last JSON line of `stdout` that has a `verdict`.
fn report_of(stdout: &str) -> Option<Value> {
    stdout
        .lines()
        .rev()
        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
        .find(|v| v.get("verdict").is_some())
}

fn observed(report: &Value) -> Observed {
    let text = |v: Option<&Value>| v.and_then(Value::as_str).map(str::to_owned);
    let states = report
        .pointer("/trace/states")
        .and_then(Value::as_array)
        .map(Vec::len);
    Observed {
        verdict: text(report.get("verdict")).unwrap_or_default(),
        property: text(report.pointer("/ending/name")).or_else(|| text(report.get("property"))),
        length: states.and_then(|n| u32::try_from(n.checked_sub(1)?).ok()),
        reason: text(report.get("reason")),
    }
}

fn run_dive(
    dive_bin: &Path,
    ws: &Workspace,
    q: &Query,
    libraries: &[std::path::PathBuf],
    timeout: Duration,
) -> Result<Observed> {
    let scratch = TempDir::new_in(ws.path(), "dive")?;
    add_libraries(&ws.module, libraries)?;
    let mut cmd = Command::new(dive_bin);
    cmd.arg("check").arg(&ws.module);
    if let Some(config) = &ws.config {
        let text = std::fs::read_to_string(config).map_err(|e| Error::io(config, &e))?;
        std::fs::write(config, without_deadlock(&text)).map_err(|e| Error::io(config, &e))?;
        cmd.arg("--config").arg(config);
    }
    cmd.args(["--strategy", "symbolic-path"])
        .args(["--path-bound", &q.length.to_string()])
        .args(["--output", "json"])
        .args(["--time-limit", &format!("{}s", timeout.as_secs())])
        .current_dir(ws.module.parent().unwrap_or_else(|| ws.path()));
    let done = crate::process::run_with_timeout(
        &mut cmd,
        timeout + Duration::from_secs(30),
        scratch.path(),
    )?;
    if done.timed_out {
        return Ok(Observed {
            verdict: "stopped".to_owned(),
            ..Observed::default()
        });
    }
    Ok(report_of(&done.stdout).map_or_else(
        || Observed {
            verdict: format!("no report (exit {:?})", done.exit_code),
            reason: done.stderr.lines().next().map(str::to_owned),
            ..Observed::default()
        },
        |report| observed(&report),
    ))
}

#[derive(Serialize)]
struct Row {
    query: String,
    grade: Grade,
    apalache: Verdict,
    #[serde(skip_serializing_if = "Option::is_none")]
    dive: Option<Observed>,
}

/// `apalache compare`. Returns whether any query disagrees or has no golden.
///
/// # Errors
/// Fails on setup, golden or process errors.
pub fn compare(
    config: &Config,
    cache: &Cache,
    queries: &[Query],
    dive_bin: &Path,
    timeout: Duration,
    out: Option<&Path>,
) -> Result<bool> {
    let pin = oracle(config)?;
    let dive_bin = std::path::absolute(dive_bin).map_err(|e| Error::io(dive_bin, &e))?;
    let fetcher = crate::fetch::Fetcher::new(cache.clone());
    let mut libraries = Vec::new();
    for lib in &config.oracles.module_library {
        libraries.push(fetcher.fetch_library(lib)?.0);
    }
    let mut rows = Vec::new();
    let mut findings = false;
    for q in queries {
        let path = q.golden_path(&config.repo_root, &pin.id);
        if !path.is_file() {
            findings = true;
            let _ = writeln!(std::io::stdout().lock(), "no-golden  {}", q.id());
            continue;
        }
        let text = std::fs::read_to_string(&path).map_err(|e| Error::io(&path, &e))?;
        let golden: Golden = serde_json::from_str(&text)
            .map_err(|e| Error::Golden(format!("{}: {e}", path.display())))?;
        if golden.query.obligations() != q.obligations() {
            return Err(Error::Golden(format!(
                "{} answers a different question than queries.toml asks",
                path.display()
            )));
        }
        let (grade, dive) = if golden.verdict == Verdict::Refused {
            (Grade::OracleRefused, None)
        } else if q.mask.is_some() {
            (Grade::Masked, None)
        } else if askable(q) {
            let corpus = corpus_root(config, cache, &q.corpus)?;
            let ws = workspace(config, q, &corpus)?;
            let seen = run_dive(&dive_bin, &ws, q, &libraries, timeout)?;
            (grade(&golden, &seen), Some(seen))
        } else {
            (Grade::NoDiveCommand, None)
        };
        findings |= grade == Grade::Disagree;
        let row = Row {
            query: q.id(),
            grade,
            apalache: golden.verdict,
            dive,
        };
        let line = serde_json::to_string(&row).map_err(|e| Error::Golden(e.to_string()))?;
        let _ = writeln!(std::io::stdout().lock(), "{line}");
        rows.push(row);
    }
    if let Some(out) = out {
        crate::util::write_atomic(out, crate::golden::to_pretty(&rows)?.as_bytes())?;
    }
    Ok(findings)
}

#[cfg(test)]
mod tests {
    use super::*;

    type Test = std::result::Result<(), Box<dyn std::error::Error>>;

    fn golden(verdict: &str, extra: &str) -> std::result::Result<Golden, serde_json::Error> {
        serde_json::from_str(&format!(
            r#"{{"schema":1,"kind":"apalache-query","oracle":"a",
            "query":{{"corpus":"c","module":"M.tla","name":"n","kind":"bounded"}},
            "verdict":"{verdict}","answers":[{{"asked":{{"name":"bounded","init":null,
            "next":null,"cinit":null,"invariants":["A","B"],"temporal":[],"length":5}},
            "verdict":"{verdict}"{extra}}}],
            "provenance":{{"upstream_commit":"","jar_sha256":"","corpus_commit":"",
            "reason":null,"generator":"","generated_at":""}}}}"#
        ))
    }

    fn seen(verdict: &str, property: &str, length: u32) -> Observed {
        Observed {
            verdict: verdict.to_owned(),
            property: Some(property.to_owned()),
            length: Some(length),
            reason: None,
        }
    }

    #[test]
    fn a_violation_agrees_only_with_its_length_and_property() -> Test {
        let g = golden("violation", r#","violation_length":2,"violated":["B"]"#)?;
        assert_eq!(
            grade(&g, &seen("invariant-violation", "B", 2)),
            Grade::Agree
        );
        assert_eq!(
            grade(&g, &seen("invariant-violation", "A", 2)),
            Grade::Disagree
        );
        assert_eq!(
            grade(&g, &seen("invariant-violation", "B", 3)),
            Grade::Disagree
        );
        assert_eq!(grade(&g, &seen("bounded-safe", "B", 2)), Grade::Disagree);
        Ok(())
    }

    #[test]
    fn reads_the_last_report_line() {
        let out = "{\"progress\":1}\n{\"verdict\":\"invariant-violation\",\
                   \"ending\":{\"name\":\"B\"},\"trace\":{\"states\":[1,2,3]}}\n";
        assert_eq!(
            report_of(out).map(|r| observed(&r)),
            Some(seen("invariant-violation", "B", 2))
        );
        assert_eq!(
            without_deadlock("INIT I\nCHECK_DEADLOCK TRUE"),
            "INIT I\n\nCHECK_DEADLOCK FALSE\n"
        );
    }

    #[test]
    fn what_apalache_does_not_decide_never_agrees() -> Test {
        let g = golden("no-error", "")?;
        assert_eq!(grade(&g, &seen("bounded-safe", "A", 0)), Grade::Agree);
        assert_eq!(grade(&g, &seen("execution-error", "A", 0)), Grade::Masked);
        assert_eq!(grade(&g, &seen("deadlock", "A", 0)), Grade::Masked);
        assert_eq!(
            grade(&g, &seen("unsupported", "A", 0)),
            Grade::DiveUnsupported
        );
        let refused = golden("refused", "")?;
        assert_eq!(
            grade(&refused, &seen("bounded-safe", "A", 0)),
            Grade::OracleRefused
        );
        Ok(())
    }
}
