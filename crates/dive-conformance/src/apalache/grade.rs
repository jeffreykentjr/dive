//! Runs `dive` on a golden's question and grades the two answers.
//!
//! Every query is asked of both symbolic strategies. `symbolic-path` is asked
//! each obligation at its own length, with the obligation's `INIT`, `NEXT` and
//! invariants written into the cfg. `symbolic` searches the whole state space,
//! so it is consistent with a bounded answer when its counterexample, if any,
//! is the bounded one or longer than the bound; inductive queries ask it
//! `--prove-inductive`.
//!
//! Only `agree` is agreement. A question Apalache cannot answer, dive cannot
//! be asked, or whose difference Apalache does not define is reported under
//! its own grade and never counts.

use super::{
    Answer, Golden, Kind, Obligation, Query, Verdict, Workspace, corpus_root, oracle, workspace,
};
use crate::cache::Cache;
use crate::config::Config;
use crate::error::{Error, Result};
use crate::util::TempDir;
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// How dive's answer compares.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Grade {
    // Ordered from best to worst: a query takes its worst obligation's grade.
    /// Same verdict; for a violation, same length and a violated property.
    Agree,
    /// Apalache does not decide this difference (deadlock, partial operator,
    /// nondeterministic `CHOOSE`).
    Masked,
    /// Apalache refuses the question.
    OracleRefused,
    /// dive stopped at a resource limit or did not decide.
    DiveInconclusive,
    /// dive refused.
    DiveUnsupported,
    /// dive failed, or wrote no report.
    DiveError,
    /// A different answer.
    Disagree,
}

/// The symbolic strategies every query is asked of.
pub const STRATEGIES: [&str; 2] = ["symbolic-path", "symbolic"];

/// What dive said.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Observed {
    /// The report's `verdict`, or `proof` for an induction.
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

fn grade_other(verdict: &str) -> Grade {
    match verdict {
        "unsupported" => Grade::DiveUnsupported,
        "stopped" | "inconclusive" => Grade::DiveInconclusive,
        // Apalache evaluates partial operators to arbitrary values and is
        // asked not to look for deadlocks.
        "execution-error" | "deadlock" => Grade::Masked,
        _ => Grade::DiveError,
    }
}

/// Grades one answer. `exhaustive` says dive searched past Apalache's bound.
#[must_use]
pub fn grade(answer: &Answer, seen: &Observed, exhaustive: bool) -> Grade {
    if answer.verdict == Verdict::Refused {
        return Grade::OracleRefused;
    }
    let violated = answer.verdict == Verdict::Violation;
    let same = |right: bool| if right { Grade::Agree } else { Grade::Disagree };
    match seen.verdict.as_str() {
        // With deadlock off, the "nothing found" verdicts differ only in
        // whether executions reach the bound.
        "bounded-safe" | "executions-too-short" | "success" => same(!violated),
        "invariant-violation" => {
            if violated {
                let property = seen
                    .property
                    .as_ref()
                    .is_some_and(|p| answer.violated.contains(p));
                same(property && seen.length == answer.violation_length)
            } else {
                same(exhaustive && seen.length.is_some_and(|n| n > answer.asked.length))
            }
        }
        other => grade_other(other),
    }
}

/// Grades `symbolic --prove-inductive`, which proves the candidate together
/// with the properties it must imply. Only a proof is a claim.
#[must_use]
pub fn grade_proof(golden: &Golden, seen: &Observed) -> Grade {
    match (golden.verdict, seen.verdict.as_str()) {
        (Verdict::Refused, _) => Grade::OracleRefused,
        (Verdict::Violation, "inductive-safety") if golden.query.safety.is_empty() => {
            Grade::Disagree
        }
        // The conjunction may be inductive when the candidate alone is not.
        (Verdict::Violation, "inductive-safety") => Grade::Masked,
        (_, "inductive-safety") => Grade::Agree,
        (_, other) => grade_other(other),
    }
}

const CFG_KEYWORDS: [&str; 16] = [
    "CONSTANT",
    "CONSTANTS",
    "INIT",
    "NEXT",
    "SPECIFICATION",
    "INVARIANT",
    "INVARIANTS",
    "PROPERTY",
    "PROPERTIES",
    "CHECK_DEADLOCK",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "SYMMETRY",
    "VIEW",
];

/// The cfg's words, without comments.
fn words(cfg: &str) -> Vec<String> {
    let mut code = String::new();
    let mut rest = cfg;
    while let Some(c) = rest.chars().next() {
        if let Some(after) = rest.strip_prefix("\\*") {
            rest = after.find('\n').map_or("", |i| &after[i..]);
        } else if let Some(after) = rest.strip_prefix("(*") {
            rest = after.find("*)").map_or("", |i| &after[i + 2..]);
            code.push(' ');
        } else {
            code.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    code.split_whitespace().map(str::to_owned).collect()
}

/// The cfg dive is given for one obligation: the query's constants and
/// behavior, the obligation's predicates, and no deadlock check. The symbolic
/// strategies take all of these only from the cfg.
fn dive_cfg(base: &str, asked: &Obligation) -> String {
    let own_behavior = asked.init.is_some() || asked.next.is_some();
    let mut out = String::new();
    let mut keep = false;
    for word in words(base) {
        if CFG_KEYWORDS.contains(&word.as_str()) {
            keep = match word.as_str() {
                "CONSTANT" | "CONSTANTS" => true,
                "INIT" | "NEXT" | "SPECIFICATION" => !own_behavior,
                _ => false,
            };
            if keep {
                out.push('\n');
            }
        }
        if keep {
            out.push_str(&word);
            out.push(' ');
        }
    }
    out.push('\n');
    let behavior = ["INIT ", "NEXT ", "SPECIFICATION "];
    if own_behavior || !behavior.iter().any(|k| out.contains(k)) {
        let _ = std::fmt::Write::write_fmt(
            &mut out,
            format_args!(
                "INIT {}\nNEXT {}\n",
                asked.init.as_deref().unwrap_or("Init"),
                asked.next.as_deref().unwrap_or("Next")
            ),
        );
    }
    for (keyword, names) in [
        ("INVARIANTS", &asked.invariants),
        ("PROPERTIES", &asked.temporal),
    ] {
        if !names.is_empty() {
            out.push_str(keyword);
            for name in names {
                out.push(' ');
                out.push_str(name);
            }
            out.push('\n');
        }
    }
    out.push_str("CHECK_DEADLOCK FALSE\n");
    out
}

/// Copies the library modules the spec directory lacks beside the module: the
/// symbolic strategies take no library path.
fn add_libraries(module: &Path, libraries: &[PathBuf]) -> Result<()> {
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

/// The last JSON line of `stdout` that has a `verdict` or a `proof`.
fn report_of(stdout: &str) -> Option<Value> {
    stdout
        .lines()
        .rev()
        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
        .find(|v| v.get("verdict").is_some() || v.get("proof").is_some())
}

fn clip(text: &str) -> String {
    text.chars().take(240).collect()
}

fn observed(report: &Value) -> Observed {
    let text = |v: Option<&Value>| v.and_then(Value::as_str).map(str::to_owned);
    let states = report
        .pointer("/trace/states")
        .and_then(Value::as_array)
        .map(Vec::len);
    Observed {
        verdict: text(report.get("verdict").or_else(|| report.get("proof"))).unwrap_or_default(),
        property: text(report.pointer("/ending/name")).or_else(|| text(report.get("property"))),
        length: states.and_then(|n| u32::try_from(n.checked_sub(1)?).ok()),
        reason: text(
            report
                .get("reason")
                .or_else(|| report.get("failed_obligation")),
        )
        .map(|r| clip(&r)),
    }
}

fn run_dive(
    dive_bin: &Path,
    ws: &Workspace,
    asked: &Obligation,
    mode: &[String],
    timeout: Duration,
) -> Result<Observed> {
    let scratch = TempDir::new_in(ws.path(), "dive")?;
    let base = match &ws.config {
        Some(config) => std::fs::read_to_string(config).map_err(|e| Error::io(config, &e))?,
        None => String::new(),
    };
    let cfg = ws.module.with_file_name(format!(
        "dive-{}-{}.cfg",
        mode.join("").replace('-', ""),
        asked.name
    ));
    std::fs::write(&cfg, dive_cfg(&base, asked)).map_err(|e| Error::io(&cfg, &e))?;
    let mut cmd = Command::new(dive_bin);
    cmd.arg("check")
        .arg(&ws.module)
        .arg("--config")
        .arg(&cfg)
        .args(mode)
        .args(["--output", "json", "--max-memory", "16g"])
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
    let stderr = done
        .stderr
        .replace(&ws.path().display().to_string(), "$TMP");
    Ok(report_of(&done.stdout).map_or_else(
        || Observed {
            // Exit 2 is a usage refusal, 3 an unsupported one.
            verdict: match done.exit_code {
                Some(2 | 3) => "unsupported".to_owned(),
                code => format!("no report (exit {code:?})"),
            },
            reason: stderr.lines().next().map(clip),
            ..Observed::default()
        },
        |report| observed(&report),
    ))
}

/// Asks one strategy every obligation of a golden; returns the worst grade and
/// the observation that earned it.
fn ask(
    dive_bin: &Path,
    ws: &Workspace,
    golden: &Golden,
    q: &Query,
    strategy: &str,
    timeout: Duration,
) -> Result<(Grade, Option<Observed>)> {
    let mode = |extra: &[&str]| -> Vec<String> {
        ["--strategy", strategy]
            .iter()
            .chain(extra)
            .map(|a| (*a).to_owned())
            .collect()
    };
    let mut worst: (Grade, Option<Observed>) = (Grade::Agree, None);
    let mut keep = |grade: Grade, seen: Observed| {
        if worst.1.is_none() || grade > worst.0 {
            worst = (grade, Some(seen));
        }
    };
    if strategy == "symbolic" && q.kind == Kind::Inductive {
        let mut candidate = q.obligations().swap_remove(0);
        candidate.invariants.extend(q.safety.iter().cloned());
        let seen = run_dive(
            dive_bin,
            ws,
            &candidate,
            &mode(&["--prove-inductive"]),
            timeout,
        )?;
        keep(grade_proof(golden, &seen), seen);
    } else {
        for answer in &golden.answers {
            let bound = answer.asked.length.to_string();
            let path = strategy == "symbolic-path";
            let mode = if path {
                mode(&["--path-bound", &bound])
            } else {
                mode(&[])
            };
            let seen = run_dive(dive_bin, ws, &answer.asked, &mode, timeout)?;
            let mut grade = grade(answer, &seen, !path);
            // dive has no `--cinit`, so it cannot be told the constant family.
            if answer.asked.cinit.is_some() && grade == Grade::DiveError {
                grade = Grade::DiveUnsupported;
            }
            keep(grade, seen);
        }
    }
    Ok(worst)
}

#[derive(Serialize)]
struct Row {
    query: String,
    strategy: &'static str,
    grade: Grade,
    apalache: Verdict,
    #[serde(skip_serializing_if = "Option::is_none")]
    dive: Option<Observed>,
}

/// The committed tally (`conformance/studies/apalache-lane.json`).
#[derive(Serialize)]
struct Record<'a> {
    oracle: &'a str,
    queries: usize,
    totals: BTreeMap<&'static str, BTreeMap<Grade, usize>>,
    rows: &'a [Row],
}

fn totals(rows: &[Row]) -> BTreeMap<&'static str, BTreeMap<Grade, usize>> {
    let mut all: BTreeMap<&'static str, BTreeMap<Grade, usize>> = BTreeMap::new();
    for row in rows {
        *all.entry(row.strategy)
            .or_default()
            .entry(row.grade)
            .or_default() += 1;
    }
    all
}

/// `apalache compare`. Returns whether any query disagrees, fails or has no
/// golden.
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
        let skip = if golden.verdict == Verdict::Refused {
            Some(Grade::OracleRefused)
        } else {
            q.mask.as_ref().map(|_| Grade::Masked)
        };
        let ws = if skip.is_none() {
            let corpus = corpus_root(config, cache, &q.corpus)?;
            let ws = workspace(config, q, &corpus)?;
            add_libraries(&ws.module, &libraries)?;
            Some(ws)
        } else {
            None
        };
        for strategy in STRATEGIES {
            let (grade, dive) = match (&ws, skip) {
                (Some(ws), _) => ask(&dive_bin, ws, &golden, q, strategy, timeout)?,
                (None, skip) => (skip.unwrap_or(Grade::Masked), None),
            };
            findings |= matches!(grade, Grade::Disagree | Grade::DiveError);
            let row = Row {
                query: q.id(),
                strategy,
                grade,
                apalache: golden.verdict,
                dive,
            };
            let line = serde_json::to_string(&row).map_err(|e| Error::Golden(e.to_string()))?;
            let _ = writeln!(std::io::stdout().lock(), "{line}");
            rows.push(row);
        }
    }
    if let Some(out) = out {
        let record = Record {
            oracle: &pin.id,
            queries: rows.len() / STRATEGIES.len(),
            totals: totals(&rows),
            rows: &rows,
        };
        crate::util::write_atomic(out, crate::golden::to_pretty(&record)?.as_bytes())?;
    }
    Ok(findings)
}

#[cfg(test)]
mod tests {
    use super::*;

    type Test = std::result::Result<(), Box<dyn std::error::Error>>;

    fn answer(verdict: &str, extra: &str) -> std::result::Result<Answer, serde_json::Error> {
        serde_json::from_str(&format!(
            r#"{{"asked":{{"name":"bounded","init":null,"next":null,"cinit":null,
            "invariants":["A","B"],"temporal":[],"length":5}},"verdict":"{verdict}"{extra}}}"#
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
        let a = answer("violation", r#","violation_length":2,"violated":["B"]"#)?;
        let found = |p, n| grade(&a, &seen("invariant-violation", p, n), false);
        assert_eq!(found("B", 2), Grade::Agree);
        assert_eq!(found("A", 2), Grade::Disagree);
        assert_eq!(found("B", 3), Grade::Disagree);
        assert_eq!(
            grade(&a, &seen("bounded-safe", "B", 2), false),
            Grade::Disagree
        );
        Ok(())
    }

    #[test]
    fn an_exhaustive_violation_past_the_bound_is_consistent() -> Test {
        let a = answer("no-error", "")?;
        let found = |n, exhaustive| grade(&a, &seen("invariant-violation", "A", n), exhaustive);
        assert_eq!(found(6, true), Grade::Agree);
        assert_eq!(found(5, true), Grade::Disagree);
        assert_eq!(found(6, false), Grade::Disagree);
        Ok(())
    }

    #[test]
    fn what_is_not_decided_never_agrees() -> Test {
        let a = answer("no-error", "")?;
        let of = |v| grade(&a, &seen(v, "A", 0), false);
        assert_eq!(of("bounded-safe"), Grade::Agree);
        assert_eq!(of("execution-error"), Grade::Masked);
        assert_eq!(of("deadlock"), Grade::Masked);
        assert_eq!(of("unsupported"), Grade::DiveUnsupported);
        assert_eq!(of("no report (exit Some(101))"), Grade::DiveError);
        let refused = answer("refused", "")?;
        let safe = seen("bounded-safe", "A", 0);
        assert_eq!(grade(&refused, &safe, false), Grade::OracleRefused);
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
    }

    #[test]
    fn the_obligation_replaces_the_cfgs_predicates() {
        let asked = Obligation {
            name: "step".to_owned(),
            init: Some("IndInit".to_owned()),
            next: None,
            cinit: None,
            invariants: vec!["IndInv".to_owned()],
            temporal: Vec::new(),
            length: 1,
        };
        let base = "CONSTANT N = 3 \\* INIT Not\nSPECIFICATION Spec\nINVARIANT Old\n(* VIEW v *)";
        assert_eq!(
            dive_cfg(base, &asked),
            "\nCONSTANT N = 3 \nINIT IndInit\nNEXT Next\nINVARIANTS IndInv\nCHECK_DEADLOCK FALSE\n"
        );
        let own = Obligation {
            init: None,
            ..asked
        };
        assert!(dive_cfg(base, &own).contains("SPECIFICATION Spec"));
    }
}
