//! Random-model differential: every finite symbolic strategy against Core on
//! seeded, typed random models ([`generate`]).
//!
//! The rules, per model and profile:
//!
//! - an `error` row, an internal error or a panic is a finding;
//! - a refusal is tallied by reason, unless it is the engine's own replay
//!   rejecting what it computed;
//! - a success needs a Core success, with Core's distinct and generated
//!   counts for the search strategies; a bounded success is also allowed
//!   when Core's violation lies past the bound;
//! - a counterexample needs a Core violation that is not shallower, or a
//!   Core evaluation error; it replays in its profile;
//! - `--workers 1` and `4` of a strategy give the same answer.
//!
//! The fast test runs a few seeds. The campaign runs any range:
//!
//! ```text
//! RANDOM_SEEDS=0..100000 RANDOM_JOBS=14 RANDOM_OUT=/tmp/random \
//!   cargo nextest run --release -p dive-api --test symbolic \
//!   --run-ignored only -E 'test(=symbolic_random::campaign)' --no-capture
//! ```
//!
//! `RANDOM_OUT` receives `findings.txt`, `summary.txt` and, under `models/`,
//! every model with a finding and every `RANDOM_SAMPLE`th model with Core's
//! answer, for `scripts/symbolic/random_tlc.py` to check against TLC.

mod generate;
mod shapes;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use dive_api::symbolic::{self, CheckRequest, Mode, Outcome, PathReceipt, Status, Strategy};
use serde_json::{Value, json};

type Checked<T> = Result<T, Box<dyn std::error::Error>>;

/// The seeds of the fast test.
const FAST: u64 = 40;

/// The path bound asked of `symbolic-path`.
const BOUND: u32 = 8;

/// A check's answer.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Answer {
    Success {
        distinct: String,
        generated: String,
    },
    /// An invariant violation, or a deadlock under the name `deadlock`, with
    /// the number of states of its trace.
    Violation {
        name: String,
        depth: usize,
    },
    /// A refusal, a stop, an evaluation error or a rejected model.
    NoVerdict {
        kind: String,
        reason: String,
    },
    Broken(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Route {
    /// Exhaustive search with exact counts.
    Search,
    /// Exhaustive, without counts to compare.
    Certificate,
    /// Bounded paths, or induction from the invariants.
    Bounded,
    Inductive,
    /// `--property-proof Inv`.
    Proof,
}

struct Case {
    label: &'static str,
    strategy: Strategy,
    mode: Mode,
    route: Route,
    threads: usize,
}

fn cases(seed: u64) -> Vec<Case> {
    let case = |label, strategy, route, threads| Case {
        label,
        strategy,
        mode: Mode::Search,
        route,
        threads,
    };
    let induction = seed.is_multiple_of(2).then_some(2);
    let path = Strategy::symbolic_path(vec![BOUND], induction, PathReceipt::default());
    let mut cases = vec![
        case("symbolic", Strategy::Symbolic, Route::Search, 1),
        case("symbolic", Strategy::Symbolic, Route::Search, 4),
        case("compiled", Strategy::compiled(1), Route::Search, 1),
        case("compiled", Strategy::compiled(4), Route::Search, 4),
        case("auto", Strategy::auto(1), Route::Search, 1),
        case("auto", Strategy::auto(4), Route::Search, 4),
        case("occupancy", Strategy::occupancy(None), Route::Search, 1),
        case(
            "finite-induction",
            Strategy::FiniteInduction,
            Route::Certificate,
            1,
        ),
        case("symbolic-path", path.clone(), Route::Bounded, 1),
        case("symbolic-path", path, Route::Bounded, 4),
    ];
    let mut prove = case("prove-inductive", Strategy::Symbolic, Route::Inductive, 1);
    prove.mode = Mode::ProveInductive;
    cases.push(prove);
    let mut proof = case("property-proof", Strategy::Symbolic, Route::Proof, 1);
    proof.mode = Mode::PropertyProof {
        property: "Inv".to_owned(),
    };
    cases.push(proof);
    cases
}

fn count(value: &Value) -> String {
    value.to_string()
}

/// Core's answer at one worker.
fn core(module: &Path, config: &Path, compat_tlc: bool) -> Answer {
    let request = dive_api::CheckRequest {
        file: module.to_path_buf(),
        config: Some(config.to_path_buf()),
        compat_tlc,
        seed: Some(0),
        fp: Some(0),
        workers: Some(1),
        time_limit: dive_api::BudgetSetting::Explicit(Duration::from_secs(30)),
        max_memory: dive_api::BudgetSetting::Unlimited,
        ..dive_api::CheckRequest::default()
    };
    let report = match dive_api::check_file(&request) {
        Ok(report) => report.to_json(),
        Err(error) => {
            return Answer::NoVerdict {
                kind: "rejected".to_owned(),
                reason: error.to_string(),
            };
        }
    };
    let depth = || {
        report["counterexample"]["trace"]["states"]
            .as_array()
            .map_or(0, Vec::len)
    };
    match report["verdict"].as_str().unwrap_or("") {
        "success" => Answer::Success {
            distinct: count(&report["statistics"]["distinct"]),
            generated: count(&report["statistics"]["generated"]),
        },
        "invariant-violation" => Answer::Violation {
            name: report["property"].as_str().unwrap_or("").to_owned(),
            depth: depth(),
        },
        "deadlock" => Answer::Violation {
            name: "deadlock".to_owned(),
            depth: depth(),
        },
        "internal-error" => Answer::Broken(report["message"].to_string()),
        other => Answer::NoVerdict {
            kind: other.to_owned(),
            reason: report["message"].as_str().unwrap_or("").to_owned(),
        },
    }
}

/// A strategy's answer, or `None` when `auto` hands the model to Core.
fn strategy(
    module: &Path,
    config: &Path,
    case: &Case,
    compat_tlc: bool,
) -> Checked<Option<Answer>> {
    let mut request = CheckRequest::new(
        module.to_path_buf(),
        config.to_path_buf(),
        case.strategy.clone(),
    );
    request.compat_tlc = compat_tlc;
    request.mode = case.mode.clone();
    request.budget.image_threads = case.threads;
    request.budget.time_limit = Some(Duration::from_secs(60));
    request.budget.max_memory = Some(u64::MAX);
    let mut rows = Vec::new();
    let outcome = match symbolic::check(&request, &mut |row| rows.push(row.clone())) {
        Ok(outcome) => outcome,
        Err(error) => {
            return Ok(Some(Answer::NoVerdict {
                kind: "usage".to_owned(),
                reason: error.to_string(),
            }));
        }
    };
    let status = match outcome {
        Outcome::UseCore { .. } => return Ok(None),
        Outcome::Done(status) => status,
        _ => return Err("an outcome this test does not know".into()),
    };
    let Some(row) = rows.last() else {
        return Err("no row".into());
    };
    let parsed: Value = serde_json::from_str(&row.dumps()?)?;
    let text = |key: &str| parsed[key].as_str().unwrap_or("").to_owned();
    let answer = match status {
        Status::Success => Answer::Success {
            distinct: count(&parsed["distinct"]),
            generated: count(&parsed["generated"]),
        },
        Status::Violation => {
            let name = if text("verdict") == "deadlock" {
                "deadlock".to_owned()
            } else {
                parsed["ending"]["name"]
                    .as_str()
                    .or_else(|| parsed["trace"]["ending"]["name"].as_str())
                    .unwrap_or("")
                    .to_owned()
            };
            Answer::Violation {
                name,
                depth: parsed["trace"]["states"].as_array().map_or_else(
                    || usize::try_from(parsed["depth"].as_u64().unwrap_or(0)).unwrap_or(0),
                    Vec::len,
                ),
            }
        }
        Status::Unsupported | Status::Stopped => {
            let reason = text("reason");
            Answer::NoVerdict {
                kind: text("verdict"),
                reason: if reason.is_empty() {
                    text("failed_obligation")
                } else {
                    reason
                },
            }
        }
        _ => Answer::Broken(row.dumps()?),
    };
    Ok(Some(answer))
}

/// Why `got` disagrees with Core's `want`, or `None`.
fn disagreement(route: Route, want: &Answer, got: &Answer) -> Option<&'static str> {
    match got {
        Answer::Broken(_) => Some("internal error"),
        Answer::NoVerdict { reason, .. } => reason
            .contains("trace validation failed")
            .then_some("the engine's replay rejects its own answer"),
        Answer::Success { .. } => match want {
            Answer::Success { .. } => {
                (route == Route::Search && got != want).then_some("state counts differ from Core")
            }
            Answer::Violation { depth, .. } => {
                if route == Route::Bounded && *depth > BOUND as usize + 1 {
                    None
                } else {
                    Some("success where Core finds a violation")
                }
            }
            Answer::NoVerdict { .. } if route == Route::Bounded => None,
            Answer::NoVerdict { .. } => Some("success where Core stops with an error"),
            Answer::Broken(_) => None,
        },
        Answer::Violation { name, depth } => match want {
            Answer::Success { .. } => Some("violation where Core succeeds"),
            Answer::Violation { .. } if route == Route::Proof => None,
            Answer::Violation {
                depth: core_depth, ..
            } => {
                if depth > core_depth {
                    Some("counterexample deeper than Core's")
                } else if depth < core_depth && name != "deadlock" {
                    Some("invariant counterexample shallower than Core's")
                } else {
                    None
                }
            }
            Answer::NoVerdict { kind, .. } => {
                (kind == "rejected").then_some("violation of a model Core rejects")
            }
            Answer::Broken(_) => None,
        },
    }
}

#[derive(Default)]
struct Tally {
    findings: Vec<String>,
    /// Core's answers by kind, and each strategy's verdicts and refusals.
    counts: BTreeMap<String, u64>,
    /// The least seed of each refusal of a model Core decides.
    examples: BTreeMap<String, u64>,
}

impl Tally {
    fn add(&mut self, key: String) {
        *self.counts.entry(key).or_default() += 1;
    }

    fn example(&mut self, key: String, seed: u64) {
        let least = self.examples.entry(key).or_insert(seed);
        *least = (*least).min(seed);
    }
}

fn kind(answer: &Answer) -> String {
    match answer {
        Answer::Success { .. } => "success".to_owned(),
        Answer::Violation { name, .. } => format!("violation {name}"),
        Answer::NoVerdict { kind, reason } => {
            let reason: String = reason
                .lines()
                .next()
                .unwrap_or("")
                .chars()
                .take(100)
                .collect();
            format!("{kind}: {reason}")
        }
        Answer::Broken(_) => "broken".to_owned(),
    }
}

/// Checks the model of `seed` every way, and returns its findings.
#[allow(clippy::too_many_lines, reason = "one walk over profiles and cases")]
fn check_seed(
    seed: u64,
    directory: &Path,
    tally: &mut Tally,
    running: Option<&Path>,
) -> Checked<(Vec<String>, Value, generate::Model)> {
    let model = generate::model(seed);
    let module = directory.join(format!("{}.tla", model.name));
    let config = directory.join(format!("{}.cfg", model.name));
    std::fs::write(&module, &model.module)?;
    std::fs::write(&config, &model.config)?;
    let mut findings = Vec::new();
    let mut expected = json!({});
    // The TLC profile differs little on small values: one seed in eight.
    let profiles: &[bool] = if seed.is_multiple_of(8) {
        &[false, true]
    } else {
        &[false]
    };
    for &compat_tlc in profiles {
        let profile = if compat_tlc { "tlc" } else { "default" };
        let note = |step: &str| {
            if let Some(path) = running {
                let _ = std::fs::write(
                    path,
                    format!(
                        "seed {seed} {profile} {step}\n{}{}",
                        model.module, model.config
                    ),
                );
            }
        };
        note("core");
        let started = std::time::Instant::now();
        let want = core(&module, &config, compat_tlc);
        if started.elapsed() > Duration::from_secs(10) {
            tally.add(format!("slow core {profile} seed {seed}"));
        }
        tally.add(format!("core {profile} {}", kind(&want)));
        if let Answer::Broken(message) = &want {
            findings.push(format!("{profile} core: internal error: {message}"));
        }
        if !compat_tlc {
            expected = match &want {
                Answer::Success {
                    distinct,
                    generated,
                } => json!({"verdict": "success", "distinct": distinct, "generated": generated}),
                Answer::Violation { name, depth } => {
                    json!({"verdict": "violation", "name": name, "depth": depth})
                }
                Answer::NoVerdict { kind, reason } => {
                    json!({"verdict": "none", "kind": kind, "reason": reason})
                }
                Answer::Broken(message) => json!({"verdict": "broken", "reason": message}),
            };
        }
        let mut single: BTreeMap<&str, Option<Answer>> = BTreeMap::new();
        for case in cases(seed) {
            if compat_tlc && case.route == Route::Certificate {
                continue;
            }
            let label = case.label;
            let threads = case.threads;
            note(&format!("{label} t{threads}"));
            let started = std::time::Instant::now();
            let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                strategy(&module, &config, &case, compat_tlc).map_err(|e| e.to_string())
            }))
            .unwrap_or_else(|panic| {
                let message = panic
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| panic.downcast_ref::<&str>().map(|s| (*s).to_owned()))
                    .unwrap_or_default();
                Ok(Some(Answer::Broken(format!("panic: {message}"))))
            })
            .unwrap_or_else(|error| Some(Answer::Broken(error)));
            if started.elapsed() > Duration::from_secs(10) {
                tally.add(format!("slow {label} {profile} seed {seed}"));
            }
            if let Some(got) = &got {
                tally.add(format!("{label} {profile} {}", kind(got)));
                if threads == 1
                    && matches!(want, Answer::Success { .. } | Answer::Violation { .. })
                    && matches!(got, Answer::NoVerdict { .. })
                {
                    tally.add(format!(
                        "refused-valid {label} {profile} {} {}",
                        model.shape,
                        kind(got)
                    ));
                    tally.example(format!("{label} {}", kind(got)), seed);
                }
                if let Some(why) = disagreement(case.route, &want, got) {
                    findings.push(format!(
                        "{profile} {label} t{threads}: {why}: got {got:?}, Core {want:?}"
                    ));
                }
            } else {
                tally.add(format!("{label} {profile} use core"));
            }
            if threads == 1 {
                single.insert(label, got);
            } else if let Some(one) = single.get(label)
                && *one != got
            {
                findings.push(format!(
                    "{profile} {label}: {threads} threads give {got:?}, 1 gives {one:?}"
                ));
            }
        }
    }
    std::fs::remove_file(&module)?;
    std::fs::remove_file(&config)?;
    Ok((findings, expected, model))
}

fn export(out: &Path, model: &generate::Model, expected: &Value) -> Checked<()> {
    let directory = out.join("models");
    std::fs::create_dir_all(&directory)?;
    std::fs::write(directory.join(format!("{}.tla", model.name)), &model.module)?;
    std::fs::write(directory.join(format!("{}.cfg", model.name)), &model.config)?;
    std::fs::write(
        directory.join(format!("{}.json", model.name)),
        expected.to_string(),
    )?;
    Ok(())
}

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn sweep(
    seeds: std::ops::Range<u64>,
    jobs: usize,
    out: Option<&Path>,
    sample: u64,
    label: &str,
) -> Checked<()> {
    let directory = Directory(std::env::temp_dir().join(format!(
        "dive-symbolic-random-{label}-{}",
        std::process::id()
    )));
    std::fs::create_dir_all(&directory.0)?;
    if let Some(out) = out {
        std::fs::create_dir_all(out)?;
    }
    let next = AtomicU64::new(seeds.start);
    let total = Mutex::new(Tally::default());
    std::thread::scope(|scope| {
        for job in 0..jobs.max(1) {
            let (next, total, seeds, directory) = (&next, &total, &seeds, &directory);
            scope.spawn(move || {
                let mut tally = Tally::default();
                loop {
                    let seed = next.fetch_add(1, Ordering::Relaxed);
                    if seed >= seeds.end {
                        break;
                    }
                    let running = out.map(|out| out.join(format!("running-{job}")));
                    let result = check_seed(seed, &directory.0, &mut tally, running.as_deref());
                    let (found, expected, model) = match result {
                        Ok(result) => result,
                        Err(error) => {
                            tally
                                .findings
                                .push(format!("seed {seed}: harness: {error}"));
                            continue;
                        }
                    };
                    if let Some(out) = out
                        && (!found.is_empty() || (sample > 0 && seed.is_multiple_of(sample)))
                        && let Err(error) = export(out, &model, &expected)
                    {
                        tally.findings.push(format!("seed {seed}: export: {error}"));
                    }
                    if !found.is_empty() {
                        let mut report = String::new();
                        for finding in &found {
                            let _ = writeln!(report, "seed {seed}: {finding}");
                        }
                        eprint!("{report}");
                        let mut total = total
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner);
                        total.findings.push(report);
                        if let Some(out) = out {
                            let _ =
                                std::fs::write(out.join("findings.txt"), total.findings.concat());
                        }
                    }
                }
                if let Some(out) = out {
                    let _ = std::fs::remove_file(out.join(format!("running-{job}")));
                }
                let mut total = total
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                total.findings.append(&mut tally.findings);
                for (key, value) in tally.counts {
                    *total.counts.entry(key).or_default() += value;
                }
                for (key, seed) in tally.examples {
                    total.example(key, seed);
                }
            });
        }
    });
    let total = total
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let mut summary = format!(
        "{label}: seeds {}..{}, {} seeds with findings\n",
        seeds.start,
        seeds.end,
        total.findings.len()
    );
    for (key, value) in &total.counts {
        let _ = writeln!(summary, "{value:>8}  {key}");
    }
    for (key, seed) in &total.examples {
        let _ = writeln!(summary, "example seed {seed}: {key}");
    }
    eprintln!("{summary}");
    if let Some(out) = out {
        std::fs::write(out.join("summary.txt"), &summary)?;
        std::fs::write(out.join("findings.txt"), total.findings.concat())?;
    }
    assert!(total.findings.is_empty(), "{}", total.findings.concat());
    Ok(())
}

#[test]
fn every_strategy_agrees_with_core_on_random_models() -> Checked<()> {
    sweep(0..FAST, 1, None, 0, "fast")
}

#[test]
#[ignore = "the campaign; set RANDOM_SEEDS and run with --ignored"]
fn campaign() -> Checked<()> {
    let seeds = std::env::var("RANDOM_SEEDS").unwrap_or_else(|_| "0..1000".to_owned());
    let (start, end) = seeds.split_once("..").ok_or("RANDOM_SEEDS is START..END")?;
    let jobs = std::env::var("RANDOM_JOBS").map_or(Ok(1), |v| v.parse())?;
    let sample = std::env::var("RANDOM_SAMPLE").map_or(Ok(100), |v| v.parse())?;
    let out = std::env::var_os("RANDOM_OUT").map(PathBuf::from);
    sweep(
        start.trim().parse()?..end.trim().parse()?,
        jobs,
        out.as_deref(),
        sample,
        "campaign",
    )
}

/// Prints the models of the seeds in `RANDOM_PRINT` (comma-separated), to
/// reproduce a finding by hand.
#[test]
#[ignore = "a debugging aid; run with --ignored --no-capture"]
fn print_models() {
    let seeds = std::env::var("RANDOM_PRINT").unwrap_or_default();
    for seed in seeds.split(',').filter_map(|seed| seed.trim().parse().ok()) {
        let model = generate::model(seed);
        eprintln!("== {}\n{}{}", model.name, model.module, model.config);
    }
}
