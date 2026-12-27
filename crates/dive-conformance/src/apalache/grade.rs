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
    Answer, Golden, Kind, Obligation, Query, SCHEMA, Verdict, Workspace, config_digest,
    corpus_root, oracle, workspace,
};
use crate::cache::Cache;
use crate::config::Config;
use crate::error::{Error, Result};
use crate::golden::{ModelGolden, golden_root, model_golden_path};
use crate::tlc::result::TraceEnding;
use crate::trace_check::validate_counterexample;
use crate::util::TempDir;
use dive_api::trace::{SpecModel, TraceOptions};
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
    /// The temporal properties the reported behavior violates.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub temporal: Vec<String>,
    /// For a liveness violation, whether the harness's own replay confirms
    /// the behavior and those names, and the exit code is TLC's for it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub confirmed: Option<bool>,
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
        // Apalache evaluates partial operators to arbitrary values.
        "execution-error" => Grade::Masked,
        // Both are told not to look for deadlocks.
        "deadlock" => Grade::Disagree,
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
        // A bounded search also says whether any execution reaches the
        // bound; an exhaustive one only says it found nothing.
        "bounded-safe" => same(!exhaustive && answer.verdict == Verdict::NoError),
        "executions-too-short" => {
            same(!exhaustive && answer.verdict == Verdict::ExecutionsTooShort)
        }
        "success" => same(exhaustive && !violated),
        "invariant-violation" => {
            if violated {
                let property = seen
                    .property
                    .as_ref()
                    .is_some_and(|p| answer.violated.contains(p));
                same(property && seen.length == answer.violation_length)
            } else {
                // Nothing is longer than the bound if no execution reaches it.
                same(
                    exhaustive
                        && answer.verdict == Verdict::NoError
                        && seen.length.is_some_and(|n| n > answer.asked.length),
                )
            }
        }
        // Lassos may differ, so the length is not compared. Apalache does not
        // say which of several temporal properties it refuted.
        "liveness-violation" => same(
            violated
                && replayed(answer, seen)
                && (answer.violated.is_empty()
                    || seen.temporal.iter().any(|p| answer.violated.contains(p))),
        ),
        other => grade_other(other),
    }
}

/// Whether the harness confirmed the reported liveness violation, and every
/// property it violates was asked.
fn replayed(answer: &Answer, seen: &Observed) -> bool {
    seen.confirmed == Some(true)
        && !seen.temporal.is_empty()
        && seen
            .temporal
            .iter()
            .all(|p| answer.asked.temporal.contains(p))
}

/// Grades a liveness violation of a temporal query. Apalache follows `Next`
/// alone, so where it finds none, only stuttering may break the property:
/// `stutters` says TLC's golden reports that violation.
#[must_use]
pub fn grade_liveness_violation(answer: &Answer, seen: &Observed, stutters: bool) -> Grade {
    match grade(answer, seen, true) {
        Grade::Disagree
            if stutters && answer.verdict != Verdict::Violation && replayed(answer, seen) =>
        {
            Grade::Masked
        }
        grade => grade,
    }
}

/// Whether the committed golden of the default TLC for the query's model
/// reports a violation of the query's temporal property.
fn tlc_reports_violation(config: &Config, q: &Query, corpus_commit: &str) -> Result<bool> {
    let Some(model) = &q.config else {
        return Ok(false);
    };
    // These change the question from the one the cfg asks TLC.
    if q.init.is_some() || q.next.is_some() || q.cinit.is_some() || q.mutation.is_some() {
        return Ok(false);
    }
    let path = model_golden_path(
        &golden_root(&config.repo_root),
        &config.oracles.default_oracle()?.id,
        &q.corpus,
        model,
    );
    if !path.is_file() {
        return Ok(false);
    }
    let text = std::fs::read_to_string(&path).map_err(|e| Error::io(&path, &e))?;
    let golden: ModelGolden = serde_json::from_str(&text)
        .map_err(|e| Error::Golden(format!("{}: {e}", path.display())))?;
    Ok(golden.provenance.corpus_commit == corpus_commit
        && golden.model.module == q.module
        && golden.result.verdict == crate::tlc::result::Verdict::LivenessViolation
        && golden
            .result
            .violated_property
            .is_some_and(|p| q.temporal.contains(&p)))
}

/// Whether a grade fails the lane.
const fn fails(grade: Grade) -> bool {
    matches!(grade, Grade::Disagree | Grade::DiveError)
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
        temporal: Vec::new(),
        confirmed: None,
    }
}

/// Adds to `seen` the properties a `liveness-violation` report names, and
/// whether the harness's replay and the exit code confirm it.
fn confirm(seen: &mut Observed, report: &Value, exit: Option<i32>, module: &Path, cfg: &Path) {
    if seen.verdict != "liveness-violation" {
        return;
    }
    let result = crate::dive::liveness_result(report, exit);
    seen.temporal = report
        .pointer("/trace/properties")
        .and_then(Value::as_array)
        .map(|names| {
            let names = names.iter().filter_map(Value::as_str);
            names.map(str::to_owned).collect()
        })
        .or_else(|| result.violated_property.clone().map(|name| vec![name]))
        .unwrap_or_default();
    // A finite refutation exits as a safety error does.
    let finite = result
        .trace
        .as_ref()
        .is_some_and(|t| t.ending == TraceEnding::Finite);
    let expected = if finite { 12 } else { 13 };
    seen.confirmed = Some(
        exit == Some(expected)
            && SpecModel::load(module, cfg, &TraceOptions::default())
                .is_ok_and(|spec| validate_counterexample(&spec, &result, &result).validated),
    );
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
            // A refusal says so in a report; without one, whatever the exit
            // code, the run is a finding.
            verdict: format!("no report (exit {:?})", done.exit_code),
            reason: stderr.lines().next().map(clip),
            ..Observed::default()
        },
        |report| {
            let mut seen = observed(&report);
            confirm(&mut seen, &report, done.exit_code, &ws.module, &cfg);
            seen
        },
    ))
}

/// What one strategy did with one golden.
struct Asked {
    grade: Grade,
    /// The observation that earned the grade.
    seen: Option<Observed>,
    /// The obligation that decided it; `all` when several agree.
    obligation: String,
}

/// Takes the worst of the obligations' grades.
fn decide(graded: Vec<(String, Grade, Observed)>) -> Asked {
    let several = graded.len() > 1;
    let mut worst: Option<(String, Grade, Observed)> = None;
    for next in graded {
        if worst.as_ref().is_none_or(|w| next.1 > w.1) {
            worst = Some(next);
        }
    }
    // A golden with no answers is stale and never reaches this.
    worst.map_or_else(
        || Asked {
            grade: Grade::DiveError,
            seen: None,
            obligation: "none".to_owned(),
        },
        |(name, grade, seen)| Asked {
            grade,
            seen: Some(seen),
            obligation: if several && grade == Grade::Agree {
                "all".to_owned()
            } else {
                name
            },
        },
    )
}

/// Asks one strategy every obligation of a golden. `run` runs dive on an
/// obligation with the given arguments.
fn ask(
    golden: &Golden,
    q: &Query,
    strategy: &str,
    stutters: bool,
    run: &dyn Fn(&Obligation, &[String]) -> Result<Observed>,
) -> Result<Asked> {
    let mode = |extra: &[&str]| -> Vec<String> {
        ["--strategy", strategy]
            .iter()
            .chain(extra)
            .map(|a| (*a).to_owned())
            .collect()
    };
    let mut graded = Vec::new();
    if strategy == "symbolic" && q.kind == Kind::Inductive {
        let mut candidate = q.obligations().swap_remove(0);
        candidate.invariants.extend(q.safety.iter().cloned());
        let seen = run(&candidate, &mode(&["--prove-inductive"]))?;
        graded.push((
            "prove-inductive".to_owned(),
            grade_proof(golden, &seen),
            seen,
        ));
    } else {
        for answer in &golden.answers {
            let bound = answer.asked.length.to_string();
            let path = strategy == "symbolic-path";
            let mode = if path {
                mode(&["--path-bound", &bound])
            } else {
                mode(&[])
            };
            let seen = run(&answer.asked, &mode)?;
            let grade = if q.kind == Kind::Temporal && seen.verdict == "liveness-violation" {
                grade_liveness_violation(answer, &seen, stutters)
            } else {
                grade(answer, &seen, !path)
            };
            graded.push((answer.asked.name.clone(), grade, seen));
        }
    }
    Ok(decide(graded))
}

/// The parts of a query that change what Apalache is asked.
fn question(q: &Query) -> Result<Value> {
    let q = Query {
        mask: None,
        expect: None,
        tier: None,
        ..q.clone()
    };
    serde_json::to_value(q).map_err(|e| Error::Golden(e.to_string()))
}

/// The inputs a golden must have been generated from.
struct Current<'a> {
    oracle: &'a str,
    jar_sha256: &'a str,
    corpus_commit: &'a str,
    config_sha256: Option<String>,
}

/// Why a golden no longer answers its query, if it does not.
fn stale(golden: &Golden, q: &Query, now: &Current<'_>) -> Result<Option<&'static str>> {
    let made = &golden.provenance;
    Ok(
        if golden.schema != SCHEMA || golden.kind != "apalache-query" {
            Some("golden format")
        } else if golden.oracle != now.oracle {
            Some("oracle")
        } else if made.jar_sha256 != now.jar_sha256 {
            Some("Apalache jar")
        } else if made.corpus_commit != now.corpus_commit {
            Some("corpus")
        } else if made.config_sha256 != now.config_sha256 {
            Some("config")
        } else if question(&golden.query)? != question(q)?
            || !golden.answers.iter().map(|a| &a.asked).eq(&q.obligations())
        {
            Some("question")
        } else {
            None
        },
    )
}

#[derive(Serialize)]
struct Row {
    query: String,
    strategy: &'static str,
    grade: Grade,
    apalache: Verdict,
    /// Set when dive was asked.
    #[serde(skip_serializing_if = "Option::is_none")]
    obligation: Option<String>,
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

/// `apalache compare`. Returns whether any query disagrees, fails, or has a
/// missing or stale golden.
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
    let mut corpora = BTreeMap::new();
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
        if !corpora.contains_key(&q.corpus) {
            corpora.insert(q.corpus.clone(), corpus_root(config, cache, &q.corpus)?);
        }
        let Some(corpus) = corpora.get(&q.corpus) else {
            continue;
        };
        let now = Current {
            oracle: &pin.id,
            jar_sha256: &pin.jar_sha256,
            corpus_commit: &corpus.1,
            config_sha256: config_digest(config, q)?,
        };
        if let Some(what) = stale(&golden, q, &now)? {
            findings = true;
            let _ = writeln!(
                std::io::stdout().lock(),
                "stale-golden  {}  {what} changed",
                q.id()
            );
            continue;
        }
        let skip = if golden.verdict == Verdict::Refused {
            Some(Grade::OracleRefused)
        } else {
            q.mask.as_ref().map(|_| Grade::Masked)
        };
        let ws = if skip.is_none() {
            let ws = workspace(config, q, corpus)?;
            add_libraries(&ws.module, &libraries)?;
            Some(ws)
        } else {
            None
        };
        let stutters = q.kind == Kind::Temporal && tlc_reports_violation(config, q, &corpus.1)?;
        for strategy in STRATEGIES {
            let (grade, dive, obligation) = match (&ws, skip) {
                (Some(ws), _) => {
                    let run = |asked: &Obligation, mode: &[String]| {
                        run_dive(&dive_bin, ws, asked, mode, timeout)
                    };
                    let asked = ask(&golden, q, strategy, stutters, &run)?;
                    (asked.grade, asked.seen, Some(asked.obligation))
                }
                (None, skip) => (skip.unwrap_or(Grade::Masked), None, None),
            };
            findings |= fails(grade);
            let row = Row {
                query: q.id(),
                strategy,
                grade,
                apalache: golden.verdict,
                obligation,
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
            ..Observed::default()
        }
    }

    fn temporal(verdict: &str, extra: &str) -> std::result::Result<Answer, serde_json::Error> {
        serde_json::from_str(&format!(
            r#"{{"asked":{{"name":"temporal","init":null,"next":null,"cinit":null,
            "invariants":[],"temporal":["P","Q"],"length":8}},"verdict":"{verdict}"{extra}}}"#
        ))
    }

    #[test]
    fn a_liveness_violation_agrees_only_confirmed_and_with_a_property_asked() -> Test {
        let seen = |names: &[&str], confirmed| Observed {
            verdict: "liveness-violation".to_owned(),
            temporal: names.iter().map(|&n| n.to_owned()).collect(),
            confirmed,
            ..Observed::default()
        };
        let a = temporal("violation", r#","violation_length":3"#)?;
        let named = temporal("violation", r#","violation_length":3,"violated":["Q"]"#)?;
        assert_eq!(grade(&a, &seen(&["P"], Some(true)), true), Grade::Agree);
        assert_eq!(grade(&named, &seen(&["Q"], Some(true)), true), Grade::Agree);
        assert_eq!(
            grade(&named, &seen(&["P"], Some(true)), true),
            Grade::Disagree
        );
        for (names, confirmed) in [
            (&["P"][..], Some(false)),
            (&["P"][..], None),
            (&["Other"][..], Some(true)),
            (&["P", "Other"][..], Some(true)),
            (&[][..], Some(true)),
        ] {
            let got = grade(&a, &seen(names, confirmed), true);
            assert_eq!(got, Grade::Disagree, "{names:?} {confirmed:?}");
        }
        for other in ["no-error", "executions-too-short"] {
            let got = grade(&temporal(other, "")?, &seen(&["P"], Some(true)), true);
            assert_eq!(got, Grade::Disagree, "{other}");
        }
        for wrong in ["success", "invariant-violation", "deadlock"] {
            let mut wrong_kind = seen(&["P"], Some(true));
            wrong_kind.verdict = wrong.to_owned();
            assert_eq!(grade(&a, &wrong_kind, true), Grade::Disagree, "{wrong}");
        }
        Ok(())
    }

    /// The Lasso model, with reports that differ from the right one.
    #[test]
    fn only_a_replayed_lasso_with_exit_13_is_confirmed() -> Test {
        let probe = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/corpus/apalache-temporal/specifications/Lasso/Lasso.tla");
        let dir = TempDir::new_in(&std::env::temp_dir(), "lasso")?;
        let (module, cfg) = (dir.path().join("Lasso.tla"), dir.path().join("Lasso.cfg"));
        std::fs::copy(probe, &module)?;
        std::fs::write(
            &cfg,
            "INIT Init\nNEXT Next\nPROPERTIES StaysZero\nCHECK_DEADLOCK FALSE\n",
        )?;
        let judge = |states: &[u32], ending: &Value, names: &[&str], exit| {
            let states: Vec<Value> = states
                .iter()
                .map(|x| serde_json::json!({"values": {"x": x}}))
                .collect();
            let report = serde_json::json!({"verdict": "liveness-violation", "ending": ending,
                "trace": {"format": "dive-trace", "version": 1, "variables": ["x"],
                    "states": states, "ending": ending, "properties": names}});
            let mut seen = observed(&report);
            confirm(&mut seen, &report, Some(exit), &module, &cfg);
            seen.confirmed
        };
        let lasso = serde_json::json!({"kind": "lasso", "back_to": 0});
        let stuttering = serde_json::json!({"kind": "stuttering"});
        let ok = &["StaysZero"][..];
        assert_eq!(judge(&[0, 1, 2], &lasso, ok, 13), Some(true));
        for exit in [0, 12] {
            assert_eq!(judge(&[0, 1, 2], &lasso, ok, exit), Some(false));
        }
        assert_eq!(judge(&[0, 2, 1], &lasso, ok, 13), Some(false));
        assert_eq!(judge(&[0, 1], &lasso, ok, 13), Some(false));
        assert_eq!(judge(&[0], &stuttering, ok, 13), Some(false));
        assert_eq!(judge(&[0, 1, 2], &Value::Null, ok, 13), Some(false));
        assert_eq!(judge(&[], &lasso, ok, 13), Some(false));
        for names in [&["ReachesTwo"][..], &[][..], &["StaysZero", "Other"][..]] {
            assert_eq!(judge(&[0, 1, 2], &lasso, names, 13), Some(false));
        }
        Ok(())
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

    /// The Lasso queries with a dive that calls every property false. TLC
    /// agrees where only stuttering breaks one; `safe` holds.
    #[test]
    fn a_wrong_liveness_violation_fails_the_lane() -> Test {
        let config = Config::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))?;
        let filter = ["apalache-temporal/**".to_owned()];
        let mut graded = Vec::new();
        for q in super::super::load_queries(&config, "small", &filter)? {
            let path = q.golden_path(&config.repo_root, &oracle(&config)?.id);
            let golden: Golden = serde_json::from_str(&std::fs::read_to_string(path)?)?;
            let commit = &golden.provenance.corpus_commit;
            let stutters = tlc_reports_violation(&config, &q, commit)?;
            let grade = |confirmed| -> Result<Grade> {
                let wrong = |asked: &Obligation, _: &[String]| {
                    Ok(Observed {
                        verdict: "liveness-violation".to_owned(),
                        temporal: asked.temporal.clone(),
                        confirmed: Some(confirmed),
                        ..Observed::default()
                    })
                };
                Ok(ask(&golden, &q, "symbolic", stutters, &wrong)?.grade)
            };
            graded.push((q.name.clone(), grade(true)?, fails(grade(true)?)));
            // A behavior the harness does not confirm is never excused.
            assert_eq!(grade(false)?, Grade::Disagree, "{}", q.name);

            // Without TLC's golden of the same files, nothing excuses it.
            assert!(!tlc_reports_violation(&config, &q, "other files")?);
            let mut unknown = q.clone();
            unknown.config = None;
            assert!(!tlc_reports_violation(&config, &unknown, commit)?);
        }
        assert_eq!(
            graded,
            [
                ("holds".to_owned(), Grade::Masked, false),
                ("violated".to_owned(), Grade::Agree, false),
                ("safe".to_owned(), Grade::Disagree, true),
            ]
        );
        Ok(())
    }

    #[test]
    fn what_is_not_decided_never_agrees() -> Test {
        let a = answer("no-error", "")?;
        let of = |v| grade(&a, &seen(v, "A", 0), false);
        assert_eq!(of("bounded-safe"), Grade::Agree);
        assert_eq!(of("execution-error"), Grade::Masked);
        assert_eq!(of("unsupported"), Grade::DiveUnsupported);
        assert_eq!(of("no report (exit Some(101))"), Grade::DiveError);
        let refused = answer("refused", "")?;
        let safe = seen("bounded-safe", "A", 0);
        assert_eq!(grade(&refused, &safe, false), Grade::OracleRefused);
        Ok(())
    }

    #[test]
    fn a_constant_answer_agrees_only_where_it_is_right() -> Test {
        use Verdict::{ExecutionsTooShort, NoError};
        // (dive's verdict, exhaustive, the Apalache verdicts it agrees with)
        let fakes: [(&str, bool, &[Verdict]); 6] = [
            ("bounded-safe", false, &[NoError]),
            ("executions-too-short", false, &[ExecutionsTooShort]),
            ("success", false, &[]),
            ("bounded-safe", true, &[]),
            ("executions-too-short", true, &[]),
            ("success", true, &[NoError, ExecutionsTooShort]),
        ];
        let answers = [
            answer("no-error", "")?,
            answer("executions-too-short", "")?,
            answer("violation", r#","violation_length":2,"violated":["B"]"#)?,
        ];
        for (verdict, exhaustive, right) in fakes {
            for a in &answers {
                let got = grade(a, &seen(verdict, "B", 2), exhaustive);
                let want = if right.contains(&a.verdict) {
                    Grade::Agree
                } else {
                    Grade::Disagree
                };
                assert_eq!(got, want, "{verdict} {exhaustive} {:?}", a.verdict);
            }
        }
        // No execution is longer than a bound none reaches.
        let found = seen("invariant-violation", "B", 9);
        assert_eq!(grade(&answers[1], &found, true), Grade::Disagree);
        let deadlock = seen("deadlock", "B", 0);
        assert_eq!(grade(&answers[0], &deadlock, false), Grade::Disagree);
        Ok(())
    }

    #[test]
    fn the_worst_obligation_is_named() {
        let graded = |second| {
            decide(vec![
                ("base".to_owned(), Grade::Agree, Observed::default()),
                ("step".to_owned(), second, Observed::default()),
            ])
        };
        assert_eq!(graded(Grade::Agree).obligation, "all");
        let bad = graded(Grade::Disagree);
        assert_eq!(
            (bad.grade, bad.obligation.as_str()),
            (Grade::Disagree, "step")
        );
    }

    #[test]
    fn a_golden_from_other_inputs_is_stale() -> Test {
        let golden: Golden = serde_json::from_str(
            r#"{"schema":1,"kind":"apalache-query","oracle":"o","verdict":"no-error",
            "query":{"corpus":"examples","module":"M.tla","name":"b","kind":"bounded",
            "length":5,"invariants":["A"],"temporal":[],"safety":[]},
            "answers":[{"asked":{"name":"bounded","init":null,"next":null,"cinit":null,
            "invariants":["A"],"temporal":[],"length":5},"verdict":"no-error"}],
            "provenance":{"upstream_commit":"u","jar_sha256":"j","corpus_commit":"c",
            "reason":null,"generator":"g","generated_at":"t","config_sha256":"d"}}"#,
        )?;
        let now = |oracle, jar_sha256, corpus_commit, config: &str| Current {
            oracle,
            jar_sha256,
            corpus_commit,
            config_sha256: Some(config.to_owned()),
        };
        let q = golden.query.clone();
        let why = |q: &Query, now: Current<'_>| stale(&golden, q, &now);
        assert_eq!(why(&q, now("o", "j", "c", "d"))?, None);
        assert_eq!(why(&q, now("p", "j", "c", "d"))?, Some("oracle"));
        assert_eq!(why(&q, now("o", "k", "c", "d"))?, Some("Apalache jar"));
        assert_eq!(why(&q, now("o", "j", "e", "d"))?, Some("corpus"));
        assert_eq!(why(&q, now("o", "j", "c", "e"))?, Some("config"));
        let longer = Query {
            length: 6,
            ..q.clone()
        };
        assert_eq!(why(&longer, now("o", "j", "c", "d"))?, Some("question"));
        let masked = Query {
            mask: Some("why".to_owned()),
            ..q
        };
        assert_eq!(why(&masked, now("o", "j", "c", "d"))?, None);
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
