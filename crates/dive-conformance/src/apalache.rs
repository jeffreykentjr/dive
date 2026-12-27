//! The Apalache oracle: pinned build, queries and goldens.
//!
//! A query (`conformance/apalache/queries.toml`) asks one question of one
//! module: is there a violation within `length` transitions, is the candidate
//! inductive (three obligations), or does a temporal property have a lasso
//! within `length`. Constant families use `cinit`. Goldens live at
//! `conformance/golden/<apalache-id>/<corpus>/<module>.<name>.json`.
//!
//! What Apalache does not decide is never graded (see [`grade`]): deadlock
//! (always run with `--no-deadlock`), partial operators (`Head(<<>>)`,
//! `CHOOSE` over an empty set and a missing record field are not errors
//! there), and its length counts transitions where TLC's depth counts states.
//! `CONSTRAINT` and `ACTION_CONSTRAINT` are ignored by Apalache, so a cfg
//! carrying one asks a different question and is rejected.

pub mod grade;

use crate::cache::Cache;
use crate::config::{ApalacheOracle, Config};
use crate::error::{Error, Result};
use crate::fetch::{FetchStatus, Fetcher};
use crate::golden::{golden_root, sanitize, to_pretty, write_golden};
use crate::hash::{sha256_file, verify_file};
use crate::util::{TempDir, capture, matches_any};
use serde::{Deserialize, Serialize};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// Corpus id of the dive-owned probe modules under `conformance/apalache/probes`.
pub const PROBES: &str = "apalache-probes";

/// Version of the Apalache golden format.
pub const SCHEMA: u32 = 1;

/// What a query asks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    /// No invariant violation within `length` transitions.
    Bounded,
    /// `Init => Inv`, `Inv /\ Next => Inv'` and `Inv => Safety`.
    Inductive,
    /// No lasso violating a temporal property within `length` transitions.
    Temporal,
}

/// A verdict, of one obligation or of a whole query.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Verdict {
    /// No violation within the bound.
    NoError,
    /// No violation, and no execution reaches the bound.
    ExecutionsTooShort,
    /// A counterexample was found.
    Violation,
    /// Apalache cannot answer: it rejects the module or a construct in it.
    Refused,
}

/// A seeded bug: one textual change to the scratch copy of a module, so a
/// question has a violation for Apalache and dive to find.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Mutation {
    /// Corpus-relative file the change is made in.
    pub file: String,
    /// The text replaced, which must occur exactly once, or be the code of
    /// `line`.
    pub old: String,
    /// What replaces it.
    pub new: String,
    /// The one-based line whose code, comment and indent aside, is `old`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
}

impl Mutation {
    /// `text` with the change made, or nothing if it does not apply.
    fn apply(&self, text: &str) -> Option<String> {
        let Some(number) = self.line else {
            return (text.matches(&self.old).count() == 1)
                .then(|| text.replacen(&self.old, &self.new, 1));
        };
        let mut lines: Vec<String> = text.split('\n').map(str::to_owned).collect();
        let line = lines.get_mut(number.checked_sub(1)?)?;
        let code = line.split("\\*").next().unwrap_or_default().trim_end();
        if code.trim_start() != self.old {
            return None;
        }
        let indent = &code[..code.len() - code.trim_start().len()];
        *line = format!("{indent}{}{}", self.new, &line[code.len()..]);
        Some(lines.join("\n"))
    }
}

/// One question (`[[query]]`).
#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Query {
    /// A pinned corpus or [`PROBES`].
    pub corpus: String,
    /// Corpus-relative module path.
    pub module: String,
    /// Distinguishes the queries of one module.
    pub name: String,
    /// What is asked.
    pub kind: Kind,
    /// Bound in transitions; an inductive query has its own fixed lengths.
    #[serde(default)]
    pub length: u32,
    /// Corpus-relative cfg.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub config: Option<String>,
    /// A cfg kept in this repository, relative to `conformance/apalache`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub local_config: Option<String>,
    /// `--init`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub init: Option<String>,
    /// `--next`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub next: Option<String>,
    /// `--cinit`: the constant family.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cinit: Option<String>,
    /// Invariants; the candidate of an inductive query.
    #[serde(default)]
    pub invariants: Vec<String>,
    /// Temporal properties.
    #[serde(default)]
    pub temporal: Vec<String>,
    /// Inductive queries: the initial predicate of the step and implication
    /// obligations, which must assign every variable.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_init: Option<String>,
    /// Inductive queries: properties the candidate must imply.
    #[serde(default)]
    pub safety: Vec<String>,
    /// `small` (default) or `deep`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tier: Option<String>,
    /// Why Apalache's answer to this query is not TLA+'s; it is never graded.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mask: Option<String>,
    /// The verdict a probe must produce; a different one is not written.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expect: Option<Verdict>,
    /// The seeded bug the question is asked about.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mutation: Option<Mutation>,
}

impl Query {
    /// `<corpus>/<module without .tla>@<name>`.
    #[must_use]
    pub fn id(&self) -> String {
        let module = self.module.strip_suffix(".tla").unwrap_or(&self.module);
        format!("{}/{module}@{}", self.corpus, self.name)
    }

    /// The golden file of this query.
    #[must_use]
    pub fn golden_path(&self, repo_root: &Path, oracle: &str) -> PathBuf {
        let module = self.module.strip_suffix(".tla").unwrap_or(&self.module);
        golden_root(repo_root)
            .join(oracle)
            .join(&self.corpus)
            .join(format!("{}.{}.json", sanitize(module), self.name))
    }

    fn check(&self) -> Result<()> {
        let fail = |m: &str| Err(Error::Config(format!("query {}: {m}", self.id())));
        let safe = |p: &str| !p.split('/').any(|c| c == ".." || c.is_empty());
        if !safe(&self.module)
            || !self
                .name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '-')
        {
            return fail("bad module path or name");
        }
        if self.config.is_some() && self.local_config.is_some() {
            return fail("config and local_config are exclusive");
        }
        if ![&self.config, &self.local_config]
            .iter()
            .all(|p| p.as_deref().is_none_or(safe))
        {
            return fail("bad config path");
        }
        if self.mutation.as_ref().is_some_and(|m| !safe(&m.file)) {
            return fail("bad mutation path");
        }
        match self.kind {
            Kind::Bounded if self.invariants.is_empty() => fail("needs invariants"),
            Kind::Temporal if self.temporal.len() != 1 => fail("needs one temporal property"),
            Kind::Inductive if self.invariants.is_empty() || self.step_init.is_none() => {
                fail("needs invariants and step_init")
            }
            _ => Ok(()),
        }
    }

    /// The `apalache-mc check` runs that answer this query.
    #[must_use]
    pub fn obligations(&self) -> Vec<Obligation> {
        let one = |name: &str, init: &Option<String>, inv: &[String], length| Obligation {
            name: name.to_owned(),
            init: init.clone(),
            next: self.next.clone(),
            cinit: self.cinit.clone(),
            invariants: inv.to_vec(),
            temporal: Vec::new(),
            length,
        };
        match self.kind {
            Kind::Bounded => vec![one("bounded", &self.init, &self.invariants, self.length)],
            Kind::Temporal => {
                let mut o = one("temporal", &self.init, &self.invariants, self.length);
                o.temporal.clone_from(&self.temporal);
                vec![o]
            }
            Kind::Inductive => {
                let mut all = vec![
                    one("base", &self.init, &self.invariants, 0),
                    one("step", &self.step_init, &self.invariants, 1),
                ];
                if !self.safety.is_empty() {
                    all.push(one("implies", &self.step_init, &self.safety, 0));
                }
                all
            }
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct QueriesFile {
    query: Vec<Query>,
}

fn parse_queries(text: &str) -> Result<Vec<Query>> {
    let file: QueriesFile =
        toml::from_str(text).map_err(|e| Error::Config(format!("queries.toml: {e}")))?;
    let mut seen = std::collections::BTreeSet::new();
    for q in &file.query {
        q.check()?;
        if !seen.insert(q.id()) {
            return Err(Error::Config(format!("duplicate query {}", q.id())));
        }
    }
    Ok(file.query)
}

/// The queries selected by tier (`small`, `deep` or `all`) and id globs.
///
/// # Errors
/// Fails if `queries.toml` is unreadable or inconsistent, or nothing matches.
pub fn load_queries(config: &Config, tier: &str, filters: &[String]) -> Result<Vec<Query>> {
    let path = config.repo_root.join("conformance/apalache/queries.toml");
    let text = std::fs::read_to_string(&path).map_err(|e| Error::io(&path, &e))?;
    let selected: Vec<Query> = parse_queries(&text)?
        .into_iter()
        .filter(|q| tier == "all" || q.tier.as_deref().unwrap_or("small") == tier)
        .filter(|q| filters.is_empty() || matches_any(filters, &q.id()))
        .collect();
    if selected.is_empty() {
        return Err(Error::Usage("no Apalache query matches".to_owned()));
    }
    Ok(selected)
}

/// The pinned oracle.
///
/// # Errors
/// Fails unless `oracles.toml` pins exactly one `[[apalache]]`.
pub fn oracle(config: &Config) -> Result<&ApalacheOracle> {
    match config.oracles.apalache.as_slice() {
        [one] => Ok(one),
        _ => Err(Error::Config(
            "oracles.toml must pin exactly one [[apalache]]".to_owned(),
        )),
    }
}

/// The verified files an Apalache run needs.
#[derive(Debug, Clone)]
pub struct Runtime {
    java: PathBuf,
    jar: PathBuf,
    libraries: Vec<PathBuf>,
}

/// Downloads and verifies the jar, its JRE and module libraries.
fn prepare(config: &Config, cache: &Cache) -> Result<Runtime> {
    let pin = oracle(config)?;
    let fetcher = Fetcher::new(cache.clone());
    let key = crate::config::host_platform_key();
    let jre = pin
        .jre
        .platforms
        .get(&key)
        .ok_or_else(|| Error::Config(format!("{}: no JRE pinned for {key}", pin.id)))?;
    let (java, _) = fetcher.fetch_jre(&jre.url, &jre.sha256)?;
    let dir = cache.root().join("apalache").join(&pin.jar_sha256);
    let jar = dir.join("apalache.jar");
    if jar.is_file() {
        verify_file(&jar, &pin.jar_sha256, "apalache.jar")?;
    } else {
        let (layer, _): (PathBuf, FetchStatus) =
            fetcher.fetch_registry_blob("Apalache layer", &pin.url, &pin.token_url, &pin.sha256)?;
        let _lock = cache.lock(&format!("apalache-{}", pin.jar_sha256))?;
        if !jar.is_file() {
            let staging = TempDir::new_in(&cache.tmp_dir(), "apalache")?;
            capture(
                Command::new("tar")
                    .arg("-xzf")
                    .arg(&layer)
                    .arg("-C")
                    .arg(staging.path())
                    .arg(&pin.jar_path),
            )?;
            let unpacked = staging.path().join(&pin.jar_path);
            verify_file(&unpacked, &pin.jar_sha256, "apalache.jar")?;
            std::fs::create_dir_all(&dir).map_err(|e| Error::io(&dir, &e))?;
            std::fs::rename(&unpacked, &jar).map_err(|e| Error::io(&jar, &e))?;
        }
    }
    let mut libraries = Vec::new();
    for id in &pin.module_libraries {
        let lib = config
            .oracles
            .module_library
            .iter()
            .find(|l| &l.id == id)
            .ok_or_else(|| Error::Config(format!("unknown module_library `{id}`")))?;
        libraries.push(fetcher.fetch_library(lib)?.0);
    }
    Ok(Runtime {
        java,
        jar,
        libraries,
    })
}

/// `apalache fetch`.
///
/// # Errors
/// Fails on download or verification failure.
pub fn fetch(config: &Config, cache: &Cache) -> Result<String> {
    let runtime = prepare(config, cache)?;
    Ok(format!(
        "{}: verified {}\n",
        oracle(config)?.id,
        runtime.jar.display()
    ))
}

/// One `apalache-mc check` run of a query.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    /// `bounded`, `temporal`, `base`, `step` or `implies`.
    pub name: String,
    /// `--init`.
    pub init: Option<String>,
    /// `--next`.
    pub next: Option<String>,
    /// `--cinit`.
    pub cinit: Option<String>,
    /// `--inv`.
    pub invariants: Vec<String>,
    /// `--temporal`.
    pub temporal: Vec<String>,
    /// `--length`.
    pub length: u32,
}

impl Obligation {
    fn args(&self, config: Option<&Path>) -> Vec<String> {
        let mut args = vec![
            "check".to_owned(),
            "--no-deadlock".to_owned(),
            format!("--length={}", self.length),
        ];
        if let Some(config) = config {
            args.push(format!("--config={}", config.display()));
        }
        for (flag, value) in [
            ("init", &self.init),
            ("next", &self.next),
            ("cinit", &self.cinit),
        ] {
            if let Some(value) = value {
                args.push(format!("--{flag}={value}"));
            }
        }
        if !self.invariants.is_empty() {
            args.push(format!("--inv={}", self.invariants.join(",")));
        }
        if !self.temporal.is_empty() {
            args.push(format!("--temporal={}", self.temporal.join(",")));
        }
        args
    }
}

/// Why Apalache cannot answer.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Refusal {
    /// Exit code: 75 evaluation, 120 type error, 150 parse error, 255 a\n    /// construct or assignment Apalache rejects.
    pub exit_code: i32,
    /// Apalache's first error line.
    pub message: String,
}

/// The answer to one obligation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Answer {
    /// What was asked.
    pub asked: Obligation,
    /// The verdict.
    pub verdict: Verdict,
    /// Transitions in the shortest counterexample.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub violation_length: Option<u32>,
    /// Invariants violated at that length.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub violated: Vec<String>,
    /// For [`Verdict::Refused`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refusal: Option<Refusal>,
}

/// An Apalache golden. `provenance` is not compared.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Golden {
    /// [`SCHEMA`].
    pub schema: u32,
    /// Always `apalache-query`.
    pub kind: String,
    /// Oracle id.
    pub oracle: String,
    /// The question.
    pub query: Query,
    /// Overall verdict: any violation, else any refusal, else no error.
    pub verdict: Verdict,
    /// One answer per obligation.
    pub answers: Vec<Answer>,
    /// How it was produced.
    pub provenance: Provenance,
}

/// How an Apalache golden was produced.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Provenance {
    /// Upstream commit of the build.
    pub upstream_commit: String,
    /// SHA-256 of the jar.
    pub jar_sha256: String,
    /// Corpus commit, or the digest of the probe files.
    pub corpus_commit: String,
    /// SHA-256 of the query's `local_config`; the corpus commit covers a
    /// corpus cfg.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub config_sha256: Option<String>,
    /// The recorded reason for regeneration.
    pub reason: Option<String>,
    /// `dive-conformance <version>`.
    pub generator: String,
    /// RFC 3339 UTC.
    pub generated_at: String,
}

/// The overall verdict of a query's answers.
#[must_use]
pub fn overall(answers: &[Answer]) -> Verdict {
    for v in [
        Verdict::Violation,
        Verdict::Refused,
        Verdict::ExecutionsTooShort,
    ] {
        if answers.iter().any(|a| a.verdict == v) {
            return v;
        }
    }
    Verdict::NoError
}

/// What one run said. An `Err` is a run that decides nothing and must not
/// become a golden: a timeout, a crash or an SMT timeout.
type Run = std::result::Result<(Verdict, Option<u32>, Option<Refusal>), String>;

/// Transitions to the violation in Apalache's `State N: <kind> invariant`
/// line. An action invariant is reported at its source state.
fn violation_length(stdout: &str) -> Option<u32> {
    stdout.lines().find_map(|line| {
        let rest = line.split_once("State ")?.1;
        let (number, rest) = rest.split_once(": ")?;
        let number: u32 = number.parse().ok()?;
        if !rest.contains(" violated") {
            return None;
        }
        Some(number + u32::from(rest.starts_with("action ")))
    })
}

fn classify(exit: Option<i32>, stdout: &str) -> Run {
    let outcome = stdout.lines().find_map(|l| {
        let rest = l.split_once("The outcome is: ")?.1;
        rest.split_whitespace().next()
    });
    if outcome == Some("SmtTimeout") || stdout.contains("Assuming it holds true") {
        return Err("SMT timeout: Apalache assumed an invariant holds".to_owned());
    }
    match (exit, outcome) {
        (Some(0), Some("NoError")) => Ok((Verdict::NoError, None, None)),
        (Some(0), Some("ExecutionsTooShort")) => Ok((Verdict::ExecutionsTooShort, None, None)),
        (Some(12), Some("Error")) => violation_length(stdout).map_or_else(
            || Err("a violation with no `State N: ... violated` line".to_owned()),
            |n| Ok((Verdict::Violation, Some(n), None)),
        ),
        // 255 also covers crashes; only its static rejections are answers.
        (Some(code @ (75 | 120 | 150 | 255)), None) if code != 255 || static_rejection(stdout) => {
            Ok((
                Verdict::Refused,
                None,
                Some(Refusal {
                    exit_code: code,
                    message: first_error(stdout),
                }),
            ))
        }
        _ => Err(format!(
            "exit {exit:?}, outcome {outcome:?}: {}",
            first_error(stdout)
        )),
    }
}

fn static_rejection(stdout: &str) -> bool {
    let error = first_error(stdout);
    error.contains("Apalache does not support") || error.contains("Assignment error")
}

/// The first error line of Apalache's console log, without its timestamp.
fn first_error(stdout: &str) -> String {
    let line = stdout
        .lines()
        .find(|l| l.contains(" E@"))
        .or_else(|| {
            stdout
                .lines()
                .find(|l| l.to_ascii_lowercase().contains("error"))
        })
        .unwrap_or_default();
    line.split(" E@")
        .next()
        .unwrap_or_default()
        .trim()
        .to_owned()
}

/// cfg keywords Apalache ignores or that change the question.
fn foreign_keyword(cfg: &str, temporal: bool) -> Option<&'static str> {
    let mut code = String::new();
    let mut depth = 0_u32;
    let mut chars = cfg.chars().peekable();
    while let Some(c) = chars.next() {
        match (c, chars.peek()) {
            ('(', Some('*')) => {
                depth += 1;
                chars.next();
            }
            ('*', Some(')')) if depth > 0 => {
                depth -= 1;
                chars.next();
            }
            ('\\', Some('*')) if depth == 0 => {
                for c in chars.by_ref() {
                    if c == '\n' {
                        break;
                    }
                }
                code.push('\n');
            }
            _ if depth == 0 => code.push(c),
            _ => {}
        }
    }
    let banned: &[&str] = &[
        "CONSTRAINT",
        "CONSTRAINTS",
        "ACTION_CONSTRAINT",
        "ACTION_CONSTRAINTS",
        "PROPERTY",
        "PROPERTIES",
    ];
    let banned = if temporal { &banned[..4] } else { banned };
    code.split_whitespace()
        .find_map(|w| banned.iter().find(|b| **b == w).copied())
}

/// A scratch copy of a query's inputs.
pub(crate) struct Workspace {
    scratch: TempDir,
    /// The module in the copy.
    pub(crate) module: PathBuf,
    /// The cfg in the copy.
    pub(crate) config: Option<PathBuf>,
    /// Corpus commit or digest.
    pub(crate) commit: String,
}

impl Workspace {
    pub(crate) fn path(&self) -> &Path {
        self.scratch.path()
    }
}

/// A verified corpus: its root and identity.
pub(crate) type CorpusRoot = (PathBuf, String);

pub(crate) fn corpus_root(config: &Config, cache: &Cache, id: &str) -> Result<CorpusRoot> {
    if id == PROBES {
        let dir = config.repo_root.join("conformance/apalache/probes");
        let digest = crate::corpus::tree_digest(&dir)?;
        return Ok((dir, digest));
    }
    let index = crate::pipeline::load_corpus(config, cache, id)?;
    Ok((index.root, index.commit))
}

/// SHA-256 of the query's `local_config`.
pub(crate) fn config_digest(config: &Config, q: &Query) -> Result<Option<String>> {
    q.local_config
        .as_ref()
        .map(|c| sha256_file(&config.repo_root.join("conformance/apalache").join(c)))
        .transpose()
}

pub(crate) fn workspace(config: &Config, q: &Query, corpus: &CorpusRoot) -> Result<Workspace> {
    let scratch = TempDir::new("apalache")?;
    let work = crate::oracle::isolate(&corpus.0, &q.module, scratch.path())?;
    if let Some(mutation) = &q.mutation {
        let path = work.join(&mutation.file);
        let text = std::fs::read_to_string(&path).map_err(|e| Error::io(&path, &e))?;
        let mutated = mutation.apply(&text).ok_or_else(|| {
            Error::Config(format!("query {}: its mutation does not apply", q.id()))
        })?;
        std::fs::write(&path, mutated).map_err(|e| Error::io(&path, &e))?;
    }
    let cfg = match (&q.config, &q.local_config) {
        (Some(c), _) => Some(work.join(c)),
        (None, Some(c)) => {
            let from = config.repo_root.join("conformance/apalache").join(c);
            let to = work
                .join(&q.module)
                .with_file_name(from.file_name().unwrap_or_default());
            std::fs::copy(&from, &to).map_err(|e| Error::io(&from, &e))?;
            Some(to)
        }
        (None, None) => None,
    };
    if let Some(cfg) = &cfg {
        let text = std::fs::read_to_string(cfg).map_err(|e| Error::io(cfg, &e))?;
        if let Some(word) = foreign_keyword(&text, q.kind == Kind::Temporal) {
            return Err(Error::Config(format!(
                "query {}: its cfg has {word}, which asks Apalache a different question",
                q.id()
            )));
        }
    }
    Ok(Workspace {
        module: work.join(&q.module),
        config: cfg,
        commit: corpus.1.clone(),
        scratch,
    })
}

/// Settings of `apalache generate`.
#[derive(Debug, Clone)]
pub struct GenerateOptions {
    /// Queries run in parallel.
    pub jobs: usize,
    /// JVM heap per run.
    pub xmx: String,
    /// Limit per Apalache run.
    pub timeout: Duration,
    /// Recorded reason; required to overwrite.
    pub reason: Option<String>,
}

fn run_apalache(
    runtime: &Runtime,
    ws: &Workspace,
    asked: &Obligation,
    opts: &GenerateOptions,
) -> Result<Run> {
    let scratch = TempDir::new_in(ws.path(), "run")?;
    let (tmp, home) = (scratch.path().join("tmp"), scratch.path().join("home"));
    for dir in [&tmp, &home] {
        std::fs::create_dir_all(dir).map_err(|e| Error::io(dir, &e))?;
    }
    let mut cmd = Command::new(&runtime.java);
    cmd.arg(format!("-Xmx{}", opts.xmx))
        .arg("-XX:+UseG1GC")
        .arg("--sun-misc-unsafe-memory-access=allow")
        .arg("--enable-native-access=ALL-UNNAMED")
        .arg(format!("-Djava.io.tmpdir={}", tmp.display()))
        .arg(format!("-Duser.home={}", home.display()));
    if !runtime.libraries.is_empty() {
        let joined = std::env::join_paths(&runtime.libraries)
            .map_err(|e| Error::Config(format!("module library path: {e}")))?;
        let mut arg = std::ffi::OsString::from("-DTLA-Library=");
        arg.push(joined);
        cmd.arg(arg);
    }
    cmd.arg("-jar")
        .arg(&runtime.jar)
        .arg(format!(
            "--out-dir={}",
            scratch.path().join("out").display()
        ))
        .args(asked.args(ws.config.as_deref()))
        .arg(&ws.module)
        .current_dir(ws.module.parent().unwrap_or_else(|| ws.path()))
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("OUT_DIR")
        .env_remove("RUN_DIR")
        .env_remove("SMT_SOLVER")
        .env_remove("SMT_ENCODING")
        .env_remove("CONFIG_FILE");
    let done = crate::process::run_with_timeout(&mut cmd, opts.timeout, scratch.path())?;
    if done.timed_out {
        return Ok(Err(format!("timeout after {} s", opts.timeout.as_secs())));
    }
    let stdout = done
        .stdout
        .replace(&ws.path().display().to_string(), "$TMP");
    Ok(classify(done.exit_code, &stdout))
}

/// Answers one obligation. With several invariants, a violation is
/// attributed by asking about each alone at the violating length.
fn answer(
    runtime: &Runtime,
    ws: &Workspace,
    asked: Obligation,
    opts: &GenerateOptions,
) -> Result<std::result::Result<Answer, String>> {
    let (verdict, length, refusal) = match run_apalache(runtime, ws, &asked, opts)? {
        Ok(run) => run,
        Err(why) => return Ok(Err(why)),
    };
    let mut violated = Vec::new();
    if let Some(length) = length {
        if asked.invariants.len() <= 1 {
            violated.clone_from(&asked.invariants);
        } else {
            for invariant in &asked.invariants {
                let alone = Obligation {
                    invariants: vec![invariant.clone()],
                    length,
                    ..asked.clone()
                };
                match run_apalache(runtime, ws, &alone, opts)? {
                    Ok((Verdict::Violation, _, _)) => violated.push(invariant.clone()),
                    Ok(_) => {}
                    Err(why) => return Ok(Err(why)),
                }
            }
        }
    }
    Ok(Ok(Answer {
        asked,
        verdict,
        violation_length: length,
        violated,
        refusal,
    }))
}

fn generate_one(
    config: &Config,
    runtime: &Runtime,
    q: &Query,
    corpus: &CorpusRoot,
    opts: &GenerateOptions,
) -> Result<std::result::Result<String, String>> {
    let pin = oracle(config)?;
    let ws = workspace(config, q, corpus)?;
    let mut answers = Vec::new();
    for asked in q.obligations() {
        match answer(runtime, &ws, asked, opts)? {
            Ok(a) => answers.push(a),
            Err(why) => return Ok(Err(why)),
        }
    }
    let verdict = overall(&answers);
    if let Some(expect) = q.expect.filter(|e| *e != verdict) {
        return Ok(Err(format!(
            "expected {expect:?}, Apalache said {verdict:?} ({answers:?})"
        )));
    }
    let golden = Golden {
        schema: SCHEMA,
        kind: "apalache-query".to_owned(),
        oracle: pin.id.clone(),
        query: q.clone(),
        verdict,
        answers,
        provenance: Provenance {
            upstream_commit: pin.upstream_commit.clone(),
            jar_sha256: pin.jar_sha256.clone(),
            corpus_commit: ws.commit.clone(),
            config_sha256: config_digest(config, q)?,
            reason: opts.reason.clone(),
            generator: format!("dive-conformance {}", env!("CARGO_PKG_VERSION")),
            generated_at: crate::util::rfc3339(crate::util::unix_now()),
        },
    };
    let path = q.golden_path(&config.repo_root, &pin.id);
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir).map_err(|e| Error::io(dir, &e))?;
    }
    let status = write_golden(&path, &to_pretty(&golden)?, opts.reason.as_deref())?;
    Ok(Ok(format!("{verdict:?} {status:?}")))
}

/// `apalache generate`. Returns whether any query produced no golden.
///
/// # Errors
/// Fails on setup errors; a failing query is reported and the rest continue.
pub fn generate(
    config: &Config,
    cache: &Cache,
    queries: &[Query],
    opts: &GenerateOptions,
) -> Result<bool> {
    let runtime = prepare(config, cache)?;
    let mut corpora = std::collections::BTreeMap::new();
    for q in queries {
        if !corpora.contains_key(&q.corpus) {
            corpora.insert(q.corpus.clone(), corpus_root(config, cache, &q.corpus)?);
        }
    }
    let next = AtomicUsize::new(0);
    let failed = AtomicUsize::new(0);
    let output = Mutex::new(());
    std::thread::scope(|scope| {
        for _ in 0..opts.jobs {
            scope.spawn(|| {
                while let Some(q) = queries.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let Some(corpus) = corpora.get(&q.corpus) else {
                        continue;
                    };
                    let started = std::time::Instant::now();
                    let line = match generate_one(config, &runtime, q, corpus, opts) {
                        Ok(Ok(line)) => line,
                        Ok(Err(why)) => {
                            failed.fetch_add(1, Ordering::Relaxed);
                            format!("NO GOLDEN: {why}")
                        }
                        Err(e) => {
                            failed.fetch_add(1, Ordering::Relaxed);
                            format!("NO GOLDEN: {e}")
                        }
                    };
                    let _guard = output.lock();
                    let _ = writeln!(
                        std::io::stdout().lock(),
                        "{}  {line}  [{} s]",
                        q.id(),
                        started.elapsed().as_secs()
                    );
                }
            });
        }
    });
    Ok(failed.load(Ordering::Relaxed) > 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    type Test = std::result::Result<(), Box<dyn std::error::Error>>;

    #[test]
    fn a_mutation_applies_only_where_its_text_is() {
        let mutation = |old: &str, line| Mutation {
            file: "M.tla".to_owned(),
            old: old.to_owned(),
            new: "TRUE".to_owned(),
            line,
        };
        let text = "A ==\n  /\\ x = 1  \\* guard\n  /\\ y\n";
        assert_eq!(
            mutation("/\\ x = 1", Some(2)).apply(text).as_deref(),
            Some("A ==\n  TRUE  \\* guard\n  /\\ y\n")
        );
        assert_eq!(mutation("/\\ x = 1", Some(3)).apply(text), None);
        assert_eq!(mutation("/\\ x = 1", Some(0)).apply(text), None);
        assert_eq!(mutation("/\\", None).apply(text), None);
        assert_eq!(mutation("absent", None).apply(text), None);
        assert!(mutation("x = 1", None).apply(text).is_some());
    }

    #[test]
    fn classifies_runs() {
        let violated = "State 3: state invariant 0 violated.  E@1\nThe outcome is: Error  I@1\n";
        assert_eq!(
            classify(Some(12), violated),
            Ok((Verdict::Violation, Some(3), None))
        );
        let action = "State 3: action invariant 0 violated.\nThe outcome is: Error\n";
        assert_eq!(
            classify(Some(12), action),
            Ok((Verdict::Violation, Some(4), None))
        );
        assert_eq!(
            classify(Some(0), "The outcome is: NoError  I@1"),
            Ok((Verdict::NoError, None, None))
        );
        // Exit 12 also covers runtime errors and deadlocks.
        assert!(classify(Some(12), "The outcome is: RuntimeError").is_err());
        let timeout = "State 1: state invariant 0 => TIMEOUT. Assuming it holds true.\nThe outcome is: NoError";
        assert!(classify(Some(0), timeout).is_err());
        assert!(classify(Some(255), "boom").is_err());
        assert!(matches!(
            classify(
                Some(255),
                "Assignment error: Missing assignments to: x   E@1"
            ),
            Ok((Verdict::Refused, None, Some(_)))
        ));
        assert!(matches!(
            classify(Some(120), "Typing input error: x   E@12:00:00.000"),
            Ok((Verdict::Refused, None, Some(Refusal { message, .. }))) if message == "Typing input error: x"
        ));
    }

    /// The annotated probes ask about the models the proof tests use.
    #[test]
    fn proof_probes_match_the_corpus_models() -> Test {
        let conformance = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
        for (corpus, module) in [
            ("symbolic-smt", "TCommit"),
            ("symbolic-smt", "TCommitMutant"),
            ("symbolic-whole-proof", "WholeProof"),
            ("symbolic-whole-proof", "WholeProofBad"),
        ] {
            let words = |path: PathBuf| -> std::io::Result<Vec<String>> {
                Ok(std::fs::read_to_string(path)?
                    .lines()
                    .filter(|l| !l.contains("@type:") && !l.starts_with("IndInit =="))
                    .flat_map(str::split_whitespace)
                    .map(str::to_owned)
                    .collect())
            };
            let file = format!("{module}.tla");
            let original = conformance.join(format!("corpus/{corpus}/specifications/{module}"));
            let probe = conformance.join("apalache/probes/specs");
            assert_eq!(words(probe.join(&file))?, words(original.join(&file))?);
        }
        Ok(())
    }

    #[test]
    fn inductive_queries_ask_three_obligations() -> Test {
        let queries = parse_queries(
            "[[query]]\ncorpus = 'examples'\nmodule = 'specifications/a/M.tla'\nname = 'ind'\n\
             kind = 'inductive'\ninvariants = ['IndInv']\nstep_init = 'IndInit'\nsafety = ['Safe']\n",
        )?;
        let q = queries.first().ok_or("no query")?;
        assert_eq!(q.id(), "examples/specifications/a/M@ind");
        let asked: Vec<_> = q
            .obligations()
            .into_iter()
            .map(|o| (o.name, o.init, o.invariants, o.length))
            .collect();
        let s = |v: &str| v.to_owned();
        assert_eq!(
            asked,
            [
                (s("base"), None, vec![s("IndInv")], 0),
                (s("step"), Some(s("IndInit")), vec![s("IndInv")], 1),
                (s("implies"), Some(s("IndInit")), vec![s("Safe")], 0),
            ]
        );
        Ok(())
    }

    #[test]
    fn cfg_keywords_outside_comments_are_found() {
        assert_eq!(
            foreign_keyword("INVARIANT A\nCONSTRAINT C", false),
            Some("CONSTRAINT")
        );
        assert_eq!(
            foreign_keyword("\\* CONSTRAINT C\n(* PROPERTY P *)", false),
            None
        );
        assert_eq!(foreign_keyword("PROPERTY P", true), None);
    }

    #[test]
    fn committed_queries_are_consistent() -> Test {
        let queries = parse_queries(include_str!("../../../conformance/apalache/queries.toml"))?;
        assert!(
            queries
                .iter()
                .any(|q| q.corpus == PROBES && q.expect.is_some())
        );
        Ok(())
    }
}
