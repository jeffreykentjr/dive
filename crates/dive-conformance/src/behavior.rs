//! Behavior records of the symbolic strategies.
//!
//! `conformance/symbolic-behavior/corpus/*.toml` holds small models with the
//! options of one symbolic check each. `records/<corpus file>.json` holds
//! what that check answers, as a user sees it: verdict or proof, counts,
//! depth, violated property, refusal reason and exit status.
//!
//! - [`record`] runs every entry, runs the pinned TLC on every revision and
//!   writes a record only for an entry whose answers agree with TLC
//!   ([`disagreement`]). It is the only writer of the records.
//! - [`check`] runs every entry and compares it with its record, without
//!   TLC. Every entry must have a record and every record an entry.
//!
//! The engine side is the `symbolic_behavior` example of `dive-api`
//! (`--runner`), one process per entry.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde::Deserialize;
use serde_json::{Map, Value, json};

use crate::cache::Cache;
use crate::config::Config;
use crate::error::{Error, Result};
use crate::oracle::{CheckMode, OracleEnv, TlcJob};
use crate::pipeline::{self, parallel_map};
use crate::tlc::messages;
use crate::tlc::result::{OracleResult, RunFacts, classify};

const FORMAT: &str = "dive-symbolic-behavior-v1";
/// The evidence policy's limit on one committed item.
const LIMIT: usize = 100 * 1024;
/// One entry TLC cannot confirm, listed by hand in `exceptions.json` with the
/// verdict TLC gives instead and why that is not a dive error.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Exception {
    /// TLC's verdict on the revision that does not agree.
    tlc: String,
    /// The registered divergence, or why TLC cannot answer.
    why: String,
}

fn exceptions(repo: &Path) -> Result<BTreeMap<String, Exception>> {
    let path = root(repo).join("exceptions.json");
    let text = std::fs::read_to_string(&path).map_err(|e| Error::io(&path, &e))?;
    serde_json::from_str(&text).map_err(|e| Error::Golden(format!("{}: {e}", path.display())))
}

const RUNNER_TIMEOUT: Duration = Duration::from_secs(600);
const TLC_TIMEOUT: Duration = Duration::from_secs(300);
/// The fields of a result row that are behavior. The others are timings,
/// paths, digests and sizes of internal structures.
const FIELDS: &[&str] = &[
    "verdict",
    "proof",
    "result",
    "reason",
    "distinct",
    "generated",
    "depth",
    "path_depth",
    "ending",
    "property",
    "failed_obligation",
    "deadlock",
    "model_proved",
    "completed_bounds",
    "reused",
    "reused_obligations",
    "unchecked_invariants",
    "layout",
    "encoding",
    "invariants",
    "implied_invariants",
];

/// What to run.
#[derive(Debug, Clone)]
pub struct Options {
    /// The `symbolic_behavior` executable.
    pub runner: PathBuf,
    /// The directory `scripts/symbolic/fetch-recomp-inputs.py` prints.
    pub recomp: Option<PathBuf>,
    /// Entries run at once.
    pub jobs: usize,
    /// Threads of one forward image.
    pub image_threads: usize,
    /// Why existing records are replaced.
    pub reason: Option<String>,
}

#[derive(Debug, Clone, Deserialize)]
struct CorpusFile {
    #[serde(default)]
    entry: Vec<Entry>,
}

#[derive(Debug, Clone, Deserialize)]
struct Entry {
    id: String,
    kind: String,
    #[serde(default)]
    options: toml::Table,
    revisions: Vec<(String, String)>,
    #[serde(default)]
    files: BTreeMap<String, Source>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(untagged)]
enum Source {
    Named(String),
    Text {
        text: String,
    },
    Edited {
        from: String,
        #[serde(default)]
        replace: Vec<(String, String)>,
    },
}

/// What one run of an entry showed.
#[derive(Debug, Clone, PartialEq)]
struct Observed {
    exit: u64,
    answers: Vec<Value>,
}

fn root(repo: &Path) -> PathBuf {
    repo.join("conformance/symbolic-behavior")
}

/// The corpus files, by name, each with its entries.
fn corpus(repo: &Path) -> Result<Vec<(String, Vec<Entry>)>> {
    let folder = root(repo).join("corpus");
    let mut paths = std::fs::read_dir(&folder)
        .map_err(|e| Error::io(&folder, &e))?
        .map(|item| item.map(|i| i.path()).map_err(|e| Error::io(&folder, &e)))
        .collect::<Result<Vec<_>>>()?;
    paths.sort();
    let mut ids = BTreeSet::new();
    let mut files = Vec::new();
    for path in paths {
        let name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| Error::Config(format!("{}: not a corpus file", path.display())))?
            .to_owned();
        let text = std::fs::read_to_string(&path).map_err(|e| Error::io(&path, &e))?;
        let file: CorpusFile =
            toml::from_str(&text).map_err(|e| Error::Config(format!("{}: {e}", path.display())))?;
        if let Some(twice) = file.entry.iter().find(|e| !ids.insert(e.id.clone())) {
            return Err(Error::Config(format!("duplicate entry `{}`", twice.id)));
        }
        files.push((name, file.entry));
    }
    if ids.is_empty() {
        return Err(Error::Config(format!("{}: no entry", folder.display())));
    }
    Ok(files)
}

struct Roots {
    repo: PathBuf,
    examples: PathBuf,
    recomp: Option<PathBuf>,
}

impl Roots {
    fn read(&self, id: &str, origin: &str) -> Result<String> {
        let bad = || Error::Config(format!("{id}: no file root for `{origin}`"));
        let (scheme, relative) = origin.split_once(':').ok_or_else(bad)?;
        let root = match scheme {
            "repo" => &self.repo,
            "examples" => &self.examples,
            "recomp" => self
                .recomp
                .as_ref()
                .ok_or_else(|| Error::Usage(format!("{id} reads `{origin}`: give --recomp DIR")))?,
            _ => return Err(bad()),
        };
        let path = root.join(relative);
        std::fs::read_to_string(&path).map_err(|e| Error::io(&path, &e))
    }
}

/// Writes the entry's source files and its request into `folder`.
fn materialize(entry: &Entry, folder: &Path, roots: &Roots) -> Result<()> {
    std::fs::create_dir_all(folder).map_err(|e| Error::io(folder, &e))?;
    for (name, source) in &entry.files {
        let text = match source {
            Source::Text { text } => text.clone(),
            Source::Named(origin) => roots.read(&entry.id, origin)?,
            Source::Edited { from, replace } => {
                let mut text = roots.read(&entry.id, from)?;
                for (old, new) in replace {
                    if text.matches(old.as_str()).count() != 1 {
                        return Err(Error::Config(format!(
                            "{}: {name}: expected one occurrence of {old:?}",
                            entry.id
                        )));
                    }
                    text = text.replace(old.as_str(), new);
                }
                text
            }
        };
        let path = folder.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| Error::io(parent, &e))?;
        }
        std::fs::write(&path, text).map_err(|e| Error::io(&path, &e))?;
    }
    let request = json!({
        "kind": entry.kind,
        "options": entry.options,
        "revisions": entry.revisions,
    });
    let path = folder.join("request.json");
    std::fs::write(&path, request.to_string()).map_err(|e| Error::io(&path, &e))
}

/// The behavior fields of one result row, with `folder` removed from texts.
fn reduce(row: &Value, folder: &str) -> Value {
    let mut kept = Map::new();
    for name in FIELDS {
        match row.get(*name) {
            Some(Value::Null) | None => {}
            Some(Value::String(text)) => {
                let text = text.replace(&format!("{folder}/"), "");
                kept.insert((*name).to_owned(), Value::String(text));
            }
            Some(value) => {
                kept.insert((*name).to_owned(), value.clone());
            }
        }
    }
    if let Some(states) = row["trace"]["states"].as_array() {
        kept.insert("length".to_owned(), states.len().into());
    }
    Value::Object(kept)
}

/// Puts every integer of `line` that fits neither `i64` nor `u64` in quotes:
/// state counts reach any size and a float would round them.
fn quote_wide_integers(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let (mut quoted, mut escaped) = (false, false);
    let mut number = String::new();
    let flush = |number: &mut String, out: &mut String| {
        let digits = number.strip_prefix('-').unwrap_or(number);
        let wide = !digits.is_empty()
            && digits.bytes().all(|b| b.is_ascii_digit())
            && number.parse::<i64>().is_err()
            && number.parse::<u64>().is_err();
        if wide {
            out.push('"');
        }
        out.push_str(number);
        if wide {
            out.push('"');
        }
        number.clear();
    };
    for c in line.chars() {
        if quoted {
            out.push(c);
            quoted = escaped || c != '"';
            escaped = !escaped && c == '\\';
        } else if c.is_ascii_digit()
            || c == '-'
            || (!number.is_empty() && matches!(c, '.' | '+' | 'e' | 'E'))
        {
            number.push(c);
        } else {
            flush(&mut number, &mut out);
            out.push(c);
            quoted = c == '"';
        }
    }
    flush(&mut number, &mut out);
    out
}

fn observe(options: &Options, folder: &Path, extra: &[String]) -> Result<Observed> {
    let scratch = folder.join(format!("run{}", extra.concat()));
    std::fs::create_dir_all(&scratch).map_err(|e| Error::io(&scratch, &e))?;
    let mut command = Command::new(&options.runner);
    command
        .arg("--image-threads")
        .arg(options.image_threads.to_string())
        .args(extra)
        .arg(folder.join("request.json"))
        .current_dir(folder)
        .env_remove("DIVE_SYMBOLIC_PROOF_KEY")
        .env_remove("DIVE_COMPAT");
    let outcome = crate::process::run_with_timeout(&mut command, RUNNER_TIMEOUT, &scratch)?;
    let prefix = folder.to_string_lossy().into_owned();
    let mut rows = outcome
        .stdout
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(&quote_wide_integers(line)).ok())
        .collect::<Vec<_>>();
    let exit = rows.pop().and_then(|last| last["exit"].as_u64());
    match exit {
        Some(exit) if outcome.exit_code == Some(0) => Ok(Observed {
            exit,
            answers: rows.iter().map(|row| reduce(row, &prefix)).collect(),
        }),
        _ => Err(Error::Config(format!(
            "the runner did not finish (exit {:?}, signal {:?}, timed out {}): {}",
            outcome.exit_code,
            outcome.signal,
            outcome.timed_out,
            outcome.stderr.trim().chars().take(600).collect::<String>()
        ))),
    }
}

/// Runs one entry twice, the second time building every product `Init` as a
/// predicate, which must change nothing.
fn observe_entry(options: &Options, folder: &Path) -> Result<Observed> {
    let observed = observe(options, folder, &[])?;
    let predicate = observe(
        options,
        folder,
        &["--initial-predicate-above".to_owned(), "0".to_owned()],
    )?;
    if predicate == observed {
        Ok(observed)
    } else {
        Err(Error::Config(format!(
            "a predicate `Init` changes the answer: {observed:?} becomes {predicate:?}"
        )))
    }
}

/// What TLC answered for one revision, as the records keep it.
fn oracle_answer(result: &OracleResult) -> Value {
    let mut kept = Map::new();
    let verdict = serde_json::to_value(result.verdict).unwrap_or_default();
    kept.insert("verdict".to_owned(), verdict);
    for (name, value) in [
        ("distinct", result.counts.distinct_states),
        ("generated", result.counts.states_generated),
        ("depth", result.counts.depth),
        ("length", result.trace.as_ref().map(|t| t.length)),
    ] {
        if let Some(value) = value {
            kept.insert(name.to_owned(), value.into());
        }
    }
    if let Some(property) = &result.violated_property {
        kept.insert("property".to_owned(), property.clone().into());
    }
    Value::Object(kept)
}

fn tlc(env: &OracleEnv, folder: &Path, module: &str, config: &str) -> Result<OracleResult> {
    // TLC runs from the module's own directory: give a revision in a
    // subfolder a copy of the whole model with its own files on top.
    let (folder, module) = match module.rsplit_once('/') {
        None => (folder.to_owned(), module),
        Some((revision, name)) => {
            let overlay = folder.with_extension(revision.replace('/', "-"));
            copy_tree(folder, &overlay)?;
            copy_tree(&folder.join(revision), &overlay)?;
            (overlay, name)
        }
    };
    let job = TlcJob {
        corpus_root: &folder,
        module,
        config,
        mode: CheckMode::Exhaustive,
        features: &[],
        workers: 1,
        timeout: TLC_TIMEOUT,
        xmx: "3g",
        seed: 0,
        lncheck: "final",
        fp: 0,
        dump_trace: false,
    };
    let run = env.run_tlc(&job)?;
    Ok(classify(
        &messages::parse(&run.outcome.stdout),
        &RunFacts {
            exit_code: run.outcome.exit_code,
            timed_out: run.outcome.timed_out,
            trace_json: None,
            simulate: false,
            stderr: Some(&run.outcome.stderr),
        },
    ))
}

fn copy_tree(from: &Path, to: &Path) -> Result<()> {
    std::fs::create_dir_all(to).map_err(|e| Error::io(to, &e))?;
    for item in std::fs::read_dir(from).map_err(|e| Error::io(from, &e))? {
        let item = item.map_err(|e| Error::io(from, &e))?;
        let target = to.join(item.file_name());
        if item.path().is_dir() {
            copy_tree(&item.path(), &target)?;
        } else {
            std::fs::copy(item.path(), &target).map_err(|e| Error::io(&target, &e))?;
        }
    }
    Ok(())
}

/// Whether `answer` says anything TLC can contradict.
fn claims(answer: &Value) -> bool {
    let verdict = answer["verdict"].as_str().unwrap_or_default();
    let proof = answer["proof"].as_str().unwrap_or("inconclusive");
    matches!(
        verdict,
        "success"
            | "invariant-violation"
            | "deadlock"
            | "bounded-safe"
            | "executions-too-short"
            | "inductive-safety"
    ) || proof != "inconclusive"
        || answer["result"] == "proved"
}

/// Why `answer`, one reduced row of the engine, disagrees with `oracle`,
/// TLC's answer for the same revision. A refusal, a stop, an error and an
/// inconclusive proof claim nothing and never disagree.
#[must_use]
pub fn disagreement(answer: &Value, oracle: &Value) -> Option<String> {
    let text = |value: &Value, key: &str| value[key].as_str().unwrap_or_default().to_owned();
    let tlc = text(oracle, "verdict");
    let refuted = matches!(tlc.as_str(), "safety-violation" | "deadlock");
    let differ = |what: &str| Some(format!("{what}: dive {answer}, TLC {oracle}"));
    let verdict = text(answer, "verdict");
    match verdict.as_str() {
        "success" => {
            if tlc != "success" {
                return differ("success");
            }
            ["distinct", "generated", "depth"]
                .into_iter()
                .find(|key| !answer[key].is_null() && answer[key] != oracle[key])
                .and_then(differ)
        }
        "invariant-violation" | "deadlock" => {
            let ours = answer["length"].as_u64();
            let theirs = oracle["length"].as_u64();
            let same = if verdict == "deadlock" {
                tlc == "deadlock"
            } else {
                tlc == "safety-violation" && answer["ending"]["name"] == oracle["property"]
            };
            // D-030: another violation no deeper than TLC's.
            if refuted && ours.is_some() && (if same { ours == theirs } else { ours <= theirs }) {
                None
            } else {
                differ("violation")
            }
        }
        "bounded-safe" | "executions-too-short" => {
            let bound = answer["completed_bounds"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|b| b["path_bound"].as_u64())
                .max()
                .unwrap_or(0);
            let beyond = oracle["length"].as_u64().is_some_and(|l| l > bound + 1);
            if tlc == "success" || (refuted && beyond) {
                None
            } else {
                differ("bounded answer")
            }
        }
        _ => {
            let proof = text(answer, "proof");
            let proved = verdict == "inductive-safety"
                || text(answer, "result") == "proved"
                || (!proof.is_empty() && proof != "inconclusive");
            if proved && tlc != "success" {
                differ("proof")
            } else {
                None
            }
        }
    }
}

struct Outcome {
    observed: Observed,
    oracle: Vec<Value>,
    exception: Option<String>,
}

impl Outcome {
    fn line(&self, id: &str) -> Value {
        let mut line = json!({
            "id": id,
            "exit": self.observed.exit,
            "answers": self.observed.answers,
        });
        if !self.oracle.is_empty() {
            line["tlc"] = Value::Array(self.oracle.clone());
        }
        if let Some(why) = &self.exception {
            line["unconfirmed"] = Value::from(why.as_str());
        }
        line
    }
}

/// One corpus file's records, one entry per line so a change diffs by entry.
fn render(slice: &str, oracle: &str, reason: &str, lines: &[Value]) -> Result<String> {
    let header = json!({"format": FORMAT, "slice": slice, "oracle": oracle, "reason": reason});
    let header = header.to_string();
    let lines = lines.iter().map(Value::to_string).collect::<Vec<_>>();
    let text = format!(
        "{},\"entries\":[\n{}\n]}}\n",
        header.strip_suffix('}').unwrap_or(&header),
        lines.join(",\n")
    );
    if text.len() > LIMIT {
        return Err(Error::Golden(format!(
            "{slice}.json: {} bytes; the evidence policy allows {LIMIT}: split the corpus file",
            text.len()
        )));
    }
    Ok(text)
}

/// The committed records, by corpus file and entry id.
fn records(repo: &Path) -> Result<BTreeMap<String, BTreeMap<String, Value>>> {
    let folder = root(repo).join("records");
    let mut files = BTreeMap::new();
    if !folder.is_dir() {
        return Ok(files);
    }
    for item in std::fs::read_dir(&folder).map_err(|e| Error::io(&folder, &e))? {
        let path = item.map_err(|e| Error::io(&folder, &e))?.path();
        let bad = |why: &str| Error::Golden(format!("{}: {why}", path.display()));
        let text = std::fs::read_to_string(&path).map_err(|e| Error::io(&path, &e))?;
        let file: Value = serde_json::from_str(&text).map_err(|e| bad(&e.to_string()))?;
        if file["format"] != FORMAT {
            return Err(bad("not a behavior record"));
        }
        let slice = file["slice"].as_str().ok_or_else(|| bad("no slice"))?;
        let entries = file["entries"]
            .as_array()
            .ok_or_else(|| bad("no entries"))?;
        let entries = entries
            .iter()
            .map(|e| (e["id"].as_str().unwrap_or_default().to_owned(), e.clone()))
            .collect();
        files.insert(slice.to_owned(), entries);
    }
    Ok(files)
}

fn roots(config: &Config, cache: &Cache, options: &Options) -> Result<Roots> {
    Ok(Roots {
        repo: config.repo_root.clone(),
        examples: pipeline::load_corpus(config, cache, "examples")?
            .root
            .join("specifications"),
        recomp: options.recomp.clone(),
    })
}

/// Runs every entry and compares it with its committed record. Returns one
/// line for each difference; none means the engine behaves as recorded.
///
/// # Errors
/// An unreadable corpus or record, or a source file that is missing.
pub fn check(config: &Config, cache: &Cache, options: &Options) -> Result<Vec<String>> {
    let files = corpus(&config.repo_root)?;
    let records = records(&config.repo_root)?;
    let roots = roots(config, cache, options)?;
    let work = cache
        .tmp_dir()
        .join(format!("behavior-{}", std::process::id()));
    let entries = files
        .iter()
        .flat_map(|(slice, entries)| entries.iter().map(move |e| (slice, e)))
        .collect::<Vec<_>>();
    let mut problems = parallel_map(&entries, options.jobs, |number, (slice, entry)| {
        let Some(record) = records.get(*slice).and_then(|r| r.get(&entry.id)) else {
            return Some(format!("{slice}/{}: no record", entry.id));
        };
        let folder = work.join(number.to_string());
        let observed =
            materialize(entry, &folder, &roots).and_then(|()| observe_entry(options, &folder));
        match observed {
            Err(error) => Some(format!("{slice}/{}: {error}", entry.id)),
            Ok(observed) => {
                let answers = Value::Array(observed.answers);
                (record["exit"] != observed.exit || record["answers"] != answers).then(|| {
                    format!(
                        "{slice}/{}: recorded exit {} {}, now exit {} {answers}",
                        entry.id, record["exit"], record["answers"], observed.exit
                    )
                })
            }
        }
    })
    .into_iter()
    .flatten()
    .collect::<Vec<_>>();
    for (slice, recorded) in &records {
        let known = files
            .iter()
            .find(|(name, _)| name == slice)
            .map(|(_, entries)| entries);
        for id in recorded.keys() {
            if !known.is_some_and(|entries| entries.iter().any(|e| &e.id == id)) {
                problems.push(format!("{slice}/{id}: a record of no corpus entry"));
            }
        }
    }
    let _ = std::fs::remove_dir_all(&work);
    Ok(problems)
}

/// How the committed records stand against TLC, as one line: entries TLC
/// agrees with, entries listed as unconfirmed, and entries whose answers
/// claim nothing TLC could contradict.
///
/// # Errors
/// An unreadable record file.
pub fn tally(repo: &Path) -> Result<String> {
    let (mut agree, mut unconfirmed, mut unasked) = (0_usize, 0_usize, 0_usize);
    for record in records(repo)?.values().flat_map(BTreeMap::values) {
        if !record["unconfirmed"].is_null() {
            unconfirmed += 1;
        } else if record["tlc"].is_null() {
            unasked += 1;
        } else {
            agree += 1;
        }
    }
    Ok(format!(
        "{agree} agree with TLC, {unconfirmed} unconfirmed, {unasked} claim nothing"
    ))
}

/// Runs every entry and the pinned TLC, and writes the records of the
/// entries whose answers agree with TLC. Returns one line for each entry
/// that got none.
///
/// # Errors
/// An unreadable corpus, a missing source file, an oracle setup failure, or
/// records that exist and no reason to replace them.
pub fn record(config: &Config, cache: &Cache, options: &Options) -> Result<Vec<String>> {
    let files = corpus(&config.repo_root)?;
    let folder = root(&config.repo_root).join("records");
    let reason = options.reason.as_deref().map(str::trim).unwrap_or_default();
    if reason.is_empty() {
        return Err(Error::Golden(
            "writing behavior records requires --reason \"<why>\"".to_owned(),
        ));
    }
    let mut exceptions = exceptions(&config.repo_root)?;
    let oracle = config.oracles.default_oracle()?.id.clone();
    let java = crate::oracle::Java::resolve(config, cache, None)?;
    let env = OracleEnv::prepare(config, cache, &oracle, &java)?;
    let roots = roots(config, cache, options)?;
    let work = cache
        .tmp_dir()
        .join(format!("behavior-{}", std::process::id()));
    std::fs::create_dir_all(&folder).map_err(|e| Error::io(&folder, &e))?;
    let entries = files
        .iter()
        .flat_map(|(slice, entries)| entries.iter().map(move |e| (slice, e)))
        .collect::<Vec<_>>();
    let results = parallel_map(&entries, options.jobs, |number, (slice, entry)| {
        let folder = work.join(number.to_string());
        materialize(entry, &folder, &roots)?;
        let observed = observe_entry(options, &folder)?;
        let mut oracle = Vec::new();
        if observed.answers.iter().any(claims) {
            for (module, config) in entry.revisions.iter().take(observed.answers.len()) {
                let started = std::time::Instant::now();
                oracle.push(oracle_answer(&tlc(&env, &folder, module, config)?));
                let elapsed = started.elapsed().as_secs();
                if elapsed >= 20 {
                    let id = &entry.id;
                    let _ = writeln!(
                        std::io::stderr(),
                        "{slice}/{id}: TLC took {elapsed} s on {config}"
                    );
                }
            }
        }
        Ok::<_, Error>(Outcome {
            observed,
            oracle,
            exception: None,
        })
    });
    let mut refused = Vec::new();
    let mut lines = files
        .iter()
        .map(|(slice, _)| (slice.clone(), Vec::new()))
        .collect::<BTreeMap<_, _>>();
    for ((slice, entry), result) in entries.iter().zip(results) {
        let id = format!("{slice}/{}", entry.id);
        let exception = exceptions.remove(&id);
        let why = match result {
            Err(error) => error.to_string(),
            Ok(mut outcome) => {
                // A terminal row past the last revision claims nothing.
                let why = outcome
                    .observed
                    .answers
                    .iter()
                    .zip(&outcome.oracle)
                    .find_map(|(answer, tlc)| {
                        disagreement(answer, tlc).map(|why| (why, tlc["verdict"].clone()))
                    });
                let why = match (why, exception) {
                    (None, None) => None,
                    (None, Some(_)) => Some("TLC agrees: drop the exception".to_owned()),
                    (Some((_, verdict)), Some(known)) if verdict == known.tlc.as_str() => {
                        outcome.exception = Some(known.why);
                        None
                    }
                    (Some((why, _)), _) => Some(why),
                };
                if let Some(why) = why {
                    why
                } else {
                    if let Some(slice) = lines.get_mut(*slice) {
                        slice.push(outcome.line(&entry.id));
                    }
                    continue;
                }
            }
        };
        refused.push(format!("{id}: {why}"));
    }
    refused.extend(
        exceptions
            .keys()
            .map(|id| format!("{id}: an exception without a corpus entry")),
    );
    for (slice, lines) in &lines {
        let path = folder.join(format!("{slice}.json"));
        let text = render(slice, &oracle, reason, lines)?;
        crate::util::write_atomic(&path, text.as_bytes())?;
    }
    let _ = std::fs::remove_dir_all(&work);
    Ok(refused)
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::{claims, disagreement, quote_wide_integers};

    #[test]
    fn a_success_needs_tlc_to_report_the_same_counts() {
        let answer = json!({"verdict": "success", "distinct": 3, "generated": 4, "depth": 3});
        let mut oracle = json!({"verdict": "success", "distinct": 3, "generated": 4, "depth": 3});
        assert_eq!(disagreement(&answer, &oracle), None);
        oracle["generated"] = json!(5);
        assert!(disagreement(&answer, &oracle).is_some());
        assert!(disagreement(&answer, &json!({"verdict": "timeout"})).is_some());
    }

    #[test]
    fn an_inductive_safety_verdict_needs_tlc_success() {
        let answer = json!({"verdict": "inductive-safety"});
        assert!(claims(&answer));
        assert!(disagreement(&answer, &json!({"verdict": "safety-violation"})).is_some());
        assert_eq!(disagreement(&answer, &json!({"verdict": "success"})), None);
    }

    #[test]
    fn wide_counts_stay_exact() {
        let line = r#"{"a":340282366920938463463374607431768211456,"b":18446744073709551615,"c":1.5e-05,"d":"x 99999999999999999999 \"1","e":-9223372036854775809}"#;
        assert_eq!(
            quote_wide_integers(line),
            r#"{"a":"340282366920938463463374607431768211456","b":18446744073709551615,"c":1.5e-05,"d":"x 99999999999999999999 \"1","e":"-9223372036854775809"}"#
        );
    }

    #[test]
    fn a_refusal_claims_nothing() {
        let answer = json!({"verdict": "unsupported", "reason": "x"});
        assert_eq!(disagreement(&answer, &json!({"verdict": "success"})), None);
    }
}
