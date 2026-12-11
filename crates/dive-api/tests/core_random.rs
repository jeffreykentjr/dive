//! `RandomElement`, `RandomSubset` and `RandomSetOfSubsets` on the new core
//! (`docs/developer/core/03-value-model.md` §6.1): the core draws from
//! `dive-stdlib`'s streams, the start-up
//! stream for `Init` and, for each expanded state, the stream TLC seeds with
//! the state's fingerprint. So at every seed and in both profiles a run the
//! core completes gives the agreed result (`support/agreed.rs`): verdict, counts,
//! output and the counterexample's states; `--seed` replays it; and under
//! `--compat=tlc` the `Rd*` fixtures (`tests/fixtures/core-lib`) give the
//! pinned TLC's counts and printed lines at `-seed 0`.
//!
//! What the core does not run is refused by name: a draw in `Init` after
//! start-up drew (TLC's trace rebuild restarts that stream, D-002), a
//! `LET`-bound draw used in more than one conjunct (TLC draws it again at
//! each, fixture `RndLetRedraw`), under `--compat=tlc` such a draw used
//! twice in one conjunct, under a quantifier or after a conjunct with
//! several successors (#1479), and a printed draw TLC may hold in another
//! form (fixture `RndNext`).
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]
#[path = "support/agreed.rs"]
mod agreed;
const AGREED: &str = include_str!("fixtures/agreed/core_random.json");

use std::path::{Path, PathBuf};

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

const ORACLE: &str = "tlc-2026.10.06.014338";

const SEEDS: &[i64] = &[0, 7, -3, i64::MAX];

/// The random fixtures the core refuses, with a word its refusal contains.
const REFUSED: &[(&str, &str)] = &[
    ("RndBfs", "more than one conjunct"),
    // Two uses in one `PrintT` of `Init`, and uses in three conjuncts.
    (
        "RndLetRedraw",
        "an effect (Print, PrintT, RandomElement) used",
    ),
    ("RndNext", "printing a set of consecutive integers"),
    ("RndStartup", "ASSUMEs drew"),
    ("RndTraceAssume", "ASSUMEs drew"),
    ("TmRandom", "ASSUMEs drew"),
    // The binder refuses random streams under VIEW or SYMMETRY.
    ("RdView", "randomness under VIEW is not supported"),
];

fn refused(name: &str) -> bool {
    REFUSED.iter().any(|(n, _)| *n == name)
}

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn specs(dir: &str, prefix: &str) -> Vec<(String, PathBuf)> {
    let root = repo().join(dir).join("specs");
    let mut out: Vec<_> = std::fs::read_dir(root)
        .expect("fixture directory")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.is_dir())
        .filter_map(|p| {
            let name = p.file_name()?.to_str()?.to_owned();
            name.starts_with(prefix)
                .then(|| (name.clone(), p.join(format!("{name}.tla"))))
        })
        .collect();
    out.sort();
    out
}

fn run(spec: &Path, compat_tlc: bool, seed: i64, workers: usize) -> Value {
    let report = check_file(&CheckRequest {
        config: Some(spec.with_extension("cfg")),
        file: spec.to_path_buf(),
        workers: Some(workers),
        seed: Some(seed),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    })
    .expect("check runs");
    let mut j = report.to_json();
    j["exit"] = Value::from(report.exit_code());
    j
}

fn observed(v: &Value) -> Value {
    serde_json::json!({
        "verdict": v["verdict"],
        "property": v["property"],
        "message": v["message"],
        "generated": v["statistics"]["generated"],
        "distinct": v["statistics"]["distinct"],
        "depth": v["statistics"]["depth"],
        "queue": v["statistics"]["left_on_queue"],
        "exit": v["exit"],
        "output": v["output"],
        "trace": v["counterexample"]["states"],
    })
}

fn all() -> Vec<(String, PathBuf)> {
    let mut v = specs("crates/dive-api/tests/fixtures/core-lib", "Rd");
    v.extend(specs("crates/dive-stdlib/tests/fixtures/random", "Rnd"));
    v.extend(specs(
        "crates/dive-api/tests/fixtures/checker/tlc-module",
        "TmRandom",
    ));
    v
}

/// Every random fixture, at four seeds and in both profiles: the core's
/// result is the agreed record, or a named refusal.
#[test]
fn draws_match_the_reference_engine() {
    let mut agreed = 0;
    for (name, spec) in all() {
        for &compat in &[false, true] {
            for &seed in SEEDS {
                let core = run(&spec, compat, seed, 1);
                let at = format!("{name} compat={compat} seed={seed}");
                if let Some((_, word)) = REFUSED.iter().find(|(n, _)| *n == name) {
                    assert_eq!(core["verdict"], "unsupported", "{at}: {core:#}");
                    assert!(
                        core["message"].as_str().is_some_and(|m| m.contains(word)),
                        "{at}: {core:#}"
                    );
                    continue;
                }
                assert_eq!(core["engine"], "core", "{at}");
                let reference = run(&spec, compat, seed, 1);
                agreed::check_eq(
                    AGREED,
                    "draws_match_the_reference_engine/0",
                    &(observed(&core)),
                    &(observed(&reference)),
                );
                agreed += 1;
            }
        }
    }
    // Rd*: four fixtures; Rnd*: the ten start-up error endings;
    // TmRandomStartup, whose start-up draws `Init` does not continue.
    assert!(agreed >= 15 * 8, "only {agreed} runs agreed");
}

/// The same seed gives the same run, at any requested worker count (the
/// core draws on one worker and reports why).
#[test]
fn a_seed_replays() {
    for (name, spec) in specs("crates/dive-api/tests/fixtures/core-lib", "Rd") {
        if refused(&name) {
            continue;
        }
        for &compat in &[false, true] {
            let first = run(&spec, compat, 7, 1);
            let again = run(&spec, compat, 7, 4);
            assert_eq!(observed(&first), observed(&again), "{name}");
            assert_eq!(again["options"]["workers"]["used"], 1, "{name}: {again:#}");
            assert!(
                again["options"]["workers"]["reason"]
                    .as_str()
                    .is_some_and(|r| r.contains("RandomElement") || r.contains("Print")),
                "{name}: {again:#}"
            );
        }
        let a = run(&spec, false, 0, 1);
        let b = run(&spec, false, 1, 1);
        if name == "RdBfs" {
            assert_ne!(
                a["output"], b["output"],
                "{name}: the seed changes the draws"
            );
        }
    }
}

/// TLC's printed lines: the transcript's lines outside its tool-mode
/// messages, after SANY's output.
fn tlc_printed(transcript: &Path) -> Vec<String> {
    let text = std::fs::read_to_string(transcript).expect("transcript");
    let mut out = Vec::new();
    let mut in_message = false;
    let mut started = false;
    for line in text.lines() {
        if line.starts_with("@!@!@STARTMSG") {
            in_message = true;
        } else if line.starts_with("@!@!@ENDMSG") {
            in_message = false;
        } else if line.starts_with("Linting of module") {
            started = true;
        } else if started && !in_message {
            out.push(line.to_owned());
        }
    }
    out
}

fn tlc_counts(transcript: &Path) -> Option<(u64, u64)> {
    let text = std::fs::read_to_string(transcript).ok()?;
    text.lines()
        .filter_map(|l| {
            let (g, rest) = l.split_once(" states generated, ")?;
            let (d, _) = rest.split_once(" distinct states found, ")?;
            let n = |s: &str| s.replace(',', "").parse::<u64>().ok();
            Some((n(g)?, n(d)?))
        })
        .next_back()
}

/// Under `--compat=tlc` at `-seed 0`, the core draws what the pinned TLC
/// drew: its counts and, for a run that ends in success, its printed lines.
#[test]
fn compat_draws_match_tlc() {
    let root = repo().join("crates/dive-api/tests/fixtures/core-lib");
    for (name, spec) in specs("crates/dive-api/tests/fixtures/core-lib", "Rd") {
        if refused(&name) {
            continue;
        }
        let transcript = root.join(ORACLE).join(format!("{name}.stdout"));
        let core = run(&spec, true, 0, 1);
        let (g, d) = tlc_counts(&transcript).expect("TLC counts");
        assert_eq!(
            (
                core["statistics"]["generated"].as_u64(),
                core["statistics"]["distinct"].as_u64()
            ),
            (Some(g), Some(d)),
            "{name}: {core:#}"
        );
        if core["verdict"] == "success" {
            let printed: Vec<String> = core["output"]
                .as_array()
                .expect("output")
                .iter()
                .flat_map(|l| {
                    l.as_str()
                        .unwrap_or("")
                        .lines()
                        .map(str::to_owned)
                        .collect::<Vec<_>>()
                })
                .collect();
            assert_eq!(printed, tlc_printed(&transcript), "{name}");
        }
    }
}

/// `RandomSubset` and `RandomSetOfSubsets` in `Init` and `Next`
/// (`conformance/corpus/random-subset`): under `--compat=tlc` at seed 0 the
/// core gives the pinned TLC's verdict, property and counts; in both
/// profiles the verdict is the golden's and a seed replays at any width.
#[test]
fn subset_draws_match_the_pinned_tlc_and_replay() {
    let corpus = repo().join("conformance/corpus/random-subset/specifications");
    let goldens = repo()
        .join("conformance/golden")
        .join(ORACLE)
        .join("random-subset/specifications");
    let mut models = 0;
    for entry in std::fs::read_dir(&corpus).expect("corpus") {
        let dir = entry.expect("entry").path();
        let name = dir
            .file_name()
            .and_then(|n| n.to_str())
            .expect("name")
            .to_owned();
        let spec = dir.join(format!("{name}.tla"));
        let golden: Value = serde_json::from_str(
            &std::fs::read_to_string(goldens.join(&name).join(format!("{name}.cfg.json")))
                .expect("golden"),
        )
        .expect("golden JSON");
        let want = &golden["result"];
        let verdict = match want["verdict"].as_str() {
            Some("safety-violation") => "invariant-violation",
            other => other.expect("verdict"),
        };
        let tlc = run(&spec, true, 0, 1);
        assert_eq!(tlc["verdict"], verdict, "{name}: {tlc:#}");
        assert_eq!(tlc["exit"], want["exit_code"], "{name}");
        assert_eq!(tlc["property"], want["violated_property"], "{name}");
        let (got, counts) = (&tlc["statistics"], &want["counts"]);
        assert_eq!(got["distinct"], counts["distinct_states"], "{name}");
        assert_eq!(got["generated"], counts["states_generated"], "{name}");
        assert_eq!(
            got["left_on_queue"], counts["states_left_on_queue"],
            "{name}"
        );
        assert_eq!(got["depth"], counts["depth"], "{name}");
        assert_eq!(
            tlc["counterexample"]["length"], want["trace"]["length"],
            "{name}"
        );
        for compat in [false, true] {
            let first = run(&spec, compat, 7, 1);
            let again = run(&spec, compat, 7, 4);
            assert_eq!(first["verdict"], verdict, "{name}: {first:#}");
            assert_eq!(observed(&first), observed(&again), "{name}");
            assert_eq!(again["options"]["workers"]["used"], 1, "{name}");
            assert!(
                again["options"]["workers"]["reason"]
                    .as_str()
                    .is_some_and(|r| r.contains("Randomization")),
                "{name}: {again:#}"
            );
        }
        models += 1;
    }
    assert_eq!(models, 13);
}

/// What a search does not draw stays a named refusal: a draw in a state
/// check, and a draw while a temporal property's graph is captured.
#[test]
fn subset_draws_outside_init_and_next_refuse_by_name() {
    let dir = std::env::temp_dir().join(format!("dive-core-random-subset-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    let head = "EXTENDS Naturals, Randomization\nVARIABLE x\nInit == x = 0\n";
    for (name, body, cfg, word) in [
        (
            "RsConstraint",
            "Next == x' = (x + 1) % 4\nCon == x \\in RandomSubset(3, 0..3)\n",
            "INIT Init\nNEXT Next\nCONSTRAINT Con\n",
            "in an invariant, constraint or implied action",
        ),
        (
            "RsTemporal",
            "Next == x' \\in RandomSubset(2, 0..3)\nSpec == Init /\\ [][Next]_x\nLive == <>(x = 3)\n",
            "SPECIFICATION Spec\nPROPERTY Live\n",
            "graph capture with random operators",
        ),
    ] {
        let spec = dir.join(format!("{name}.tla"));
        std::fs::write(
            &spec,
            format!("---- MODULE {name} ----\n{head}{body}====\n"),
        )
        .expect("module");
        std::fs::write(spec.with_extension("cfg"), cfg).expect("config");
        for compat in [false, true] {
            let report = run(&spec, compat, 0, 1);
            assert_eq!(report["verdict"], "unsupported", "{name}: {report:#}");
            assert!(
                report["message"].as_str().is_some_and(|m| m.contains(word)),
                "{name}: {report:#}"
            );
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// A random helper that no role reaches is never evaluated, so a temporal
/// property's graph is captured. A draw that a role reaches, in the role's
/// own body, through a helper, through a configured redirect or through an
/// instantiated module's substituted constant, still refuses graph capture
/// by name (#1666).
#[test]
#[allow(clippy::too_many_lines, reason = "one table of cases")]
fn an_unused_random_helper_does_not_refuse_graph_capture() {
    let dir = std::env::temp_dir().join(format!("dive-core-random-unused-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    let init = "Init == x = 0\n";
    let next = "Next == \\E i \\in {0, 1} : x' = i\n";
    let prop = "Prop == []<>(x = 0)\n";
    let spec_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let plain_cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let helper = "RInit == x \\in RandomSubset(1, {0, 1})\n";
    let fair = "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n";
    let capture = Some("graph capture with random operators");
    // Name, definitions, configuration, and the refusal's words, if any. A
    // property makes graph capture the first check a draw meets.
    let cases: Vec<(&str, String, String, Option<&str>)> = vec![
        (
            "RsUnused",
            format!("{init}{helper}{next}{fair}{prop}"),
            spec_cfg.into(),
            None,
        ),
        (
            "RsInProperty",
            format!("{init}{next}{fair}Prop == []<>(x \\in RandomSubset(1, {{0, 1}}))\n"),
            spec_cfg.into(),
            capture,
        ),
        (
            "RsPropertyBody",
            format!(
                "{init}Next == x' = 1 - x\nProp == []<>(RandomElement({{TRUE, FALSE}}) \\/ x = 0)\n"
            ),
            plain_cfg.into(),
            capture,
        ),
        (
            "RsPropertySubset",
            format!("{init}{next}Prop == []<>(x \\in RandomSubset(1, {{0, 1}}))\n"),
            plain_cfg.into(),
            capture,
        ),
        (
            "RsPropertyHelper",
            format!("{init}{next}{helper}Prop == []<>RInit\n"),
            plain_cfg.into(),
            capture,
        ),
        (
            "RsInitBody",
            format!("Init == x = RandomElement({{0, 1}})\n{next}{prop}"),
            plain_cfg.into(),
            capture,
        ),
        (
            "RsNextBody",
            format!("{init}Next == x' = RandomElement({{0, 1}})\n{prop}"),
            plain_cfg.into(),
            capture,
        ),
        (
            "RsRedirect",
            format!(
                "CONSTANT Pick(_)\nD(v) == RandomElement({{v, 1 - v}})\n{init}\
                 Next == x' = Pick(x)\n{prop}"
            ),
            format!("{plain_cfg}CONSTANT Pick <- D\n"),
            capture,
        ),
        (
            "RsSubstOperator",
            format!(
                "CONSTANT F(_)\nINSTANCE Inner\nD(v) == RandomElement({{v, 1 - v}})\n{init}\
                 Next == Step\n{prop}"
            ),
            format!("{plain_cfg}CONSTANT F <- D\n"),
            capture,
        ),
        (
            "RsSubstNamed",
            format!(
                "CONSTANT F(_)\nI == INSTANCE Inner\nD(v) == RandomElement({{v, 1 - v}})\n{init}\
                 Next == I!Step\n{prop}"
            ),
            format!("{plain_cfg}CONSTANT F <- D\n"),
            capture,
        ),
        (
            "RsNativeRedirect",
            format!(
                "Card(S) == RandomElement({{1, 2}})\n{init}\
                 Next == x' = Cardinality({{x}}) - 1\n{prop}"
            ),
            format!("{plain_cfg}CONSTANT Cardinality <- Card\n"),
            capture,
        ),
        (
            "RsConstraint",
            format!(
                "{init}{next}{prop}Con == RandomElement({{TRUE, FALSE}}) \\/ x \\in {{0, 1}}\n"
            ),
            format!("{plain_cfg}CONSTRAINT Con\n"),
            capture,
        ),
        (
            "RsAlias",
            format!("{init}{next}{prop}Al == [x |-> x, r |-> RandomElement(1..1000)]\n"),
            format!("{plain_cfg}ALIAS Al\n"),
            capture,
        ),
        (
            "RsView",
            format!("{init}{next}{prop}Vw == <<x, RandomElement({{0, 1}})>>\n"),
            format!("{plain_cfg}VIEW Vw\n"),
            Some("randomness under VIEW is not supported"),
        ),
    ];
    // A module whose constant operator the cases above substitute.
    std::fs::write(
        dir.join("Inner.tla"),
        "---- MODULE Inner ----\nEXTENDS Naturals\nCONSTANT F(_)\nVARIABLE x\nStep == x' = F(x)\n====\n",
    )
    .expect("instantiated module");
    for (name, body, cfg, refusal) in cases {
        let spec = dir.join(format!("{name}.tla"));
        let module = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets, TLC, Randomization\nVARIABLE x\n{body}====\n"
        );
        std::fs::write(&spec, module).expect("module");
        std::fs::write(spec.with_extension("cfg"), cfg).expect("config");
        for compat in [false, true] {
            let report = run(&spec, compat, 0, 1);
            if let Some(words) = refusal {
                assert_eq!(
                    report["verdict"], "unsupported",
                    "{name} {compat}: {report:#}"
                );
                assert!(
                    report["message"]
                        .as_str()
                        .is_some_and(|m| m.contains(words)),
                    "{name} {compat}: {report:#}"
                );
            } else {
                assert_eq!(report["verdict"], "success", "{name} {compat}: {report:#}");
                assert_eq!(report["statistics"]["distinct"], 2, "{report:#}");
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// The independent validation of `document` against `spec`.
fn validation(spec: &Path, compat_tlc: bool, document: &Value) -> dive_api::trace::Validation {
    let model = dive_api::trace::SpecModel::load(
        spec,
        &spec.with_extension("cfg"),
        &dive_api::trace::TraceOptions {
            compat_tlc,
            run: Some((0, 0)),
            ..Default::default()
        },
    )
    .expect("trace model");
    let trace = dive_api::trace::TraceDoc::from_json(document).expect("trace document");
    model.validate(&trace).validation
}

/// A counterexample whose steps drew carries each step's draws, so the
/// independent validator confirms it when the draw is not the direct
/// right-hand side of an assignment: bound by `LET`, or the argument of
/// another operator. The record carries no trust. A changed state is invalid
/// whatever the record says, and where the validator cannot try every result
/// itself (`BigLet`), a forged or missing record leaves the trace
/// unvalidated, never valid.
#[test]
fn a_counterexample_records_its_draws_for_independent_validation() {
    use dive_api::trace::Validation;
    let dir = std::env::temp_dir().join(format!("dive-core-random-draws-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    let head = "EXTENDS Naturals, Randomization, TLC\nVARIABLES x, n\nInit == x = 1 /\\ n = 0\n";
    for (name, next, per_step, complete) in [
        (
            "DrawLet",
            "LET s == RandomSubset(2, 1..6) IN x' \\in s /\\ n' = n + 1",
            1,
            true,
        ),
        (
            "DrawNested",
            "x' = RandomElement(RandomSubset(2, 1..6)) /\\ n' = n + 1",
            2,
            true,
        ),
        (
            "BigLet",
            "LET s == RandomSubset(3, 1..40) IN x' \\in s /\\ n' = n + 1",
            1,
            false,
        ),
    ] {
        let spec = dir.join(format!("{name}.tla"));
        std::fs::write(
            &spec,
            format!("---- MODULE {name} ----\n{head}Next == {next}\nInv == n < 3\n====\n"),
        )
        .expect("module");
        std::fs::write(
            spec.with_extension("cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .expect("config");
        for compat in [false, true] {
            let wide = run(&spec, compat, 0, 4);
            let report = run(&spec, compat, 0, 1);
            assert_eq!(
                report["counterexample"]["trace"], wide["counterexample"]["trace"],
                "{name}: {wide:#}"
            );
            assert_eq!(
                report["verdict"], "invariant-violation",
                "{name}: {report:#}"
            );
            let document = report["counterexample"]["trace"].clone();
            let states = document["states"].as_array().expect("states");
            assert_eq!(states.len(), 4, "{name}: {document:#}");
            assert!(states[0].get("draws").is_none(), "{name}: {document:#}");
            for state in &states[1..] {
                assert_eq!(
                    state["draws"].as_array().map(Vec::len),
                    Some(per_step),
                    "{name}: {document:#}"
                );
            }
            assert_eq!(
                validation(&spec, compat, &document),
                Validation::Valid,
                "{name}: {document:#}"
            );

            // A state no draw gives, with the record kept.
            let mut changed = document.clone();
            changed["states"][2]["values"]["x"] = Value::from(99);
            let outcome = validation(&spec, compat, &changed);
            assert!(!outcome.is_valid(), "{name}: {outcome:?}");
            assert_eq!(
                matches!(outcome, Validation::Invalid(_)),
                complete,
                "{name}: {outcome:?}"
            );

            // A forged record that would give that state.
            changed["states"][2]["draws"][0] = serde_json::json!({"set": [98, 99]});
            if per_step == 2 {
                changed["states"][2]["draws"][1] = Value::from(99);
            }
            let outcome = validation(&spec, compat, &changed);
            assert!(!outcome.is_valid(), "{name}: {outcome:?}");
            assert_eq!(
                matches!(outcome, Validation::Invalid(_)),
                complete,
                "{name}: {outcome:?}"
            );

            // A forged record beside the reported states proves nothing
            // either way: the states alone decide.
            let mut forged = document.clone();
            forged["states"][2]["draws"][0] = serde_json::json!({"set": [98, 99]});
            let outcome = validation(&spec, compat, &forged);
            assert_eq!(outcome.is_valid(), complete, "{name}: {outcome:?}");
            assert!(
                !matches!(outcome, Validation::Invalid(_)),
                "{name}: {outcome:?}"
            );
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// A one-variable module `name` in `dir` with the definitions `body` (which
/// define `Init` and `Next`) and the extra configuration lines `cfg`.
fn drawing_module(dir: &Path, name: &str, body: &str, cfg: &str) -> PathBuf {
    std::fs::create_dir_all(dir).expect("private directory");
    let head = "EXTENDS Naturals, FiniteSets, Randomization, TLC\nVARIABLE x\n";
    let spec = dir.join(format!("{name}.tla"));
    std::fs::write(
        &spec,
        format!("---- MODULE {name} ----\n{head}{body}\n====\n"),
    )
    .expect("module");
    std::fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}"),
    )
    .expect("config");
    spec
}

/// [`drawing_module`] starting at `x = 0` with the next-state relation `next`.
fn drawing_spec(dir: &Path, name: &str, next: &str) -> PathBuf {
    drawing_module(dir, name, &format!("Init == x = 0\nNext ==\n  {next}"), "")
}

/// The number of draws a document records for its last state's expansion.
fn ending_draws(document: &Value) -> usize {
    document["ending_draws"].as_array().map_or(0, |actions| {
        actions
            .iter()
            .map(|action| action.as_array().map_or(0, Vec::len))
            .sum()
    })
}

/// A one-state document claiming a deadlock at `x = 0` with `record`.
fn claimed_deadlock(record: &Value) -> Value {
    serde_json::json!({
        "format": "dive-trace", "version": 1, "variables": ["x"], "length": 1,
        "states": [{"action": null, "values": {"x": 0}}],
        "ending": {"kind": "deadlock"},
        "ending_draws": record,
    })
}

/// A deadlock of a specification that draws is confirmed by the independent
/// validator, in both profiles. The document records what the last state's
/// expansion drew under `ending_draws`, one list per action (nothing in
/// `Through` and `Actions`, whose guards are false before any draw), and the
/// validator generates the last state's successors once with those results.
/// A shorter trace, which claims a deadlock where a step exists, is never
/// valid, and is invalid when the step is generated before any draw.
#[test]
fn a_deadlock_reached_through_draws_is_independently_validated() {
    use dive_api::trace::Validation;
    let dir =
        std::env::temp_dir().join(format!("dive-core-random-deadlock-{}", std::process::id()));
    for (name, next, length, drawn) in [
        ("Through", "x < 2 /\\ x' = x + RandomElement({1})", 3, 0),
        ("InSet", "x' \\in RandomSubset(1, {x + 1}) /\\ x' < 3", 3, 1),
        (
            "Actions",
            "\\/ x = 1 /\\ x' = 7\n  \\/ x = 7 /\\ x' = 7\n  \\/ x < 2 /\\ x' = x + RandomElement({1})",
            3,
            0,
        ),
        (
            "OnDraw",
            "LET r == RandomElement({1, 2}) IN r = 0 /\\ x' = x + 1",
            1,
            1,
        ),
        (
            "OnSubset",
            "LET s == RandomSubset(1, {1, 2}) IN s = {0} /\\ x' = x + 1",
            1,
            1,
        ),
        (
            "TwoActions",
            "\\/ RandomSubset(1, {1, 2}) = {0} /\\ x' = 1\n  \\/ RandomSubset(1, {3, 4}) = {0} /\\ x' = 2",
            1,
            2,
        ),
    ] {
        let spec = drawing_spec(&dir, name, next);
        for compat in [false, true] {
            let report = run(&spec, compat, 0, 1);
            assert_eq!(report["verdict"], "deadlock", "{name}: {report:#}");
            let wide = run(&spec, compat, 0, 4);
            assert_eq!(
                report["counterexample"]["trace"], wide["counterexample"]["trace"],
                "{name}: {wide:#}"
            );
            let document = report["counterexample"]["trace"].clone();
            assert_eq!(document["ending"]["kind"], "deadlock", "{name}");
            assert_eq!(
                document["states"].as_array().map(Vec::len),
                Some(length),
                "{name}: {document:#}"
            );
            assert_eq!(ending_draws(&document), drawn, "{name}: {document:#}");
            assert_eq!(
                validation(&spec, compat, &document),
                Validation::Valid,
                "{name}: {document:#}"
            );
            if length > 1 {
                // A shorter trace claims a deadlock where a step exists.
                let mut short = document.clone();
                short["states"].as_array_mut().expect("states").pop();
                short["length"] = Value::from(length - 1);
                let outcome = validation(&spec, compat, &short);
                assert!(!outcome.is_valid(), "{name}: {outcome:?}");
                // `Actions` steps from x = 1 to 7 before any draw.
                assert_eq!(
                    matches!(outcome, Validation::Invalid(_)),
                    name == "Actions",
                    "{name}: {outcome:?}"
                );
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// A deadlock that depends on the result drawn stands only for a result
/// that disables `Next`. The record carries no trust: without it, with a
/// result that enables a step, with a value the operator cannot return, or
/// with a value no call takes, the trace is left unvalidated.
#[test]
fn a_draw_dependent_deadlock_needs_a_disabling_draw() {
    use dive_api::trace::Validation;
    let dir = std::env::temp_dir().join(format!("dive-core-random-coin-{}", std::process::id()));
    for (name, next, enabling) in [
        (
            "Coin",
            "LET r == RandomElement({0, 1}) IN r = 0 /\\ x' = 1 - x",
            serde_json::json!(0),
        ),
        (
            "Pick",
            "LET s == RandomSubset(1, {0, 1}) IN s = {0} /\\ x' = 1 - x",
            serde_json::json!({"set": [0]}),
        ),
    ] {
        let spec = drawing_spec(&dir, name, next);
        for compat in [false, true] {
            // Some seed draws the disabling result in a reachable state.
            let document = SEEDS
                .iter()
                .map(|&seed| run(&spec, compat, seed, 1))
                .find(|report| report["verdict"] == "deadlock")
                .map(|report| report["counterexample"]["trace"].clone())
                .expect("a seed that deadlocks");
            assert_eq!(ending_draws(&document), 1, "{name}: {document:#}");
            let disabling = document["ending_draws"][0][0].clone();
            assert_ne!(disabling, enabling, "{name}");
            assert_eq!(
                validation(&spec, compat, &document),
                Validation::Valid,
                "{name}: {document:#}"
            );
            for record in [
                Value::Null,
                serde_json::json!([[]]),
                serde_json::json!([[enabling]]),
                serde_json::json!([[99]]),
                serde_json::json!([[disabling, disabling]]),
                serde_json::json!([[disabling], [disabling]]),
                serde_json::json!([[], [disabling]]),
            ] {
                let mut forged = document.clone();
                forged["ending_draws"] = record.clone();
                let outcome = validation(&spec, compat, &forged);
                assert!(
                    matches!(&outcome, Validation::Unsupported(why) if why.contains("ending_draws")),
                    "{name} with {record}: {outcome:?}"
                );
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// A recorded draw belongs to one place of the whole expansion. In `Shared`
/// the `LET`-bound draw `s` is one draw used on both branches of `x'`, and
/// either result gives a step, so `dive check` never deadlocks (under
/// `--compat=tlc` it refuses, since TLC draws `s` again on each branch); no record
/// validates a claimed deadlock, including one that would give `s` a
/// different value on each branch. In `Split` each action draws on its own,
/// and the honest record validates while a reordered, duplicated, merged or
/// extended one does not.
#[test]
fn a_recorded_draw_is_bound_to_one_place_of_the_expansion() {
    use dive_api::trace::Validation;
    use serde_json::json;
    let dir = std::env::temp_dir().join(format!("dive-core-random-calls-{}", std::process::id()));
    let shared = drawing_spec(
        &dir,
        "Shared",
        "LET s == RandomSubset(1, {1, 2}) IN\n  /\\ x' \\in {1, 2}\n  /\\ IF x' = 2 THEN Cardinality(RandomSubset(1, {2, 5})) = 1 ELSE TRUE\n  /\\ s = {x'}",
    );
    let split = drawing_spec(
        &dir,
        "Split",
        "\\/ RandomSubset(1, {1, 2}) = {1} /\\ x' = 1\n  \\/ RandomSubset(1, {1, 2}) = {2} /\\ x' = 2",
    );
    let sets = [
        json!({"set": [1]}),
        json!({"set": [2]}),
        json!({"set": [5]}),
    ];
    for compat in [false, true] {
        for &seed in SEEDS {
            let report = run(&shared, compat, seed, 1);
            let expected = if compat { "unsupported" } else { "success" };
            assert_eq!(report["verdict"], expected, "Shared: {report:#}");
        }
        // Every record of up to three of the values a call can return.
        let mut records = vec![Value::Null, json!([]), json!([[]])];
        for a in &sets {
            records.push(json!([[a]]));
            for b in &sets {
                records.push(json!([[a, b]]));
                records.push(json!([[a], [b]]));
                for c in &sets {
                    records.push(json!([[a, b, c]]));
                }
            }
        }
        for record in &records {
            let outcome = validation(&shared, compat, &claimed_deadlock(record));
            assert!(!outcome.is_valid(), "Shared with {record}: {outcome:?}");
        }

        let document = SEEDS
            .iter()
            .map(|&seed| run(&split, compat, seed, 1))
            .find(|report| report["verdict"] == "deadlock")
            .map(|report| report["counterexample"]["trace"].clone())
            .expect("a seed that deadlocks");
        let honest = json!([[{"set": [2]}], [{"set": [1]}]]);
        assert_eq!(document["ending_draws"], honest, "Split: {document:#}");
        assert_eq!(
            validation(&split, compat, &document),
            Validation::Valid,
            "Split: {document:#}"
        );
        for record in [
            json!([[{"set": [1]}], [{"set": [2]}]]),
            json!([[{"set": [2]}], [{"set": [2]}]]),
            json!([[{"set": [1]}], [{"set": [1]}]]),
            json!([[{"set": [2]}, {"set": [1]}]]),
            json!([[{"set": [2]}, {"set": [1]}], []]),
            json!([[], [{"set": [2]}, {"set": [1]}]]),
            json!([[{"set": [2]}], [{"set": [1]}], [{"set": [1]}]]),
            json!([[{"set": [2]}], [{"set": [1]}, {"set": [1]}]]),
            json!([[{"set": [2]}]]),
        ] {
            let outcome = validation(&split, compat, &claimed_deadlock(&record));
            assert!(!outcome.is_valid(), "Split with {record}: {outcome:?}");
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// The deadlock of a drawing specification validates with a `CONSTRAINT`,
/// an `ACTION_CONSTRAINT` and several initial states, in both profiles. A
/// draw made inside a recursive definition is one draw per depth: its
/// deadlock validates for any record of two results.
#[test]
fn a_drawing_deadlock_validates_with_constraints_initial_states_and_recursion() {
    use dive_api::trace::Validation;
    let dir = std::env::temp_dir().join(format!("dive-core-random-forms-{}", std::process::id()));
    let step = "Next == x < 2 /\\ x' = x + RandomElement({1})";
    for (name, body, cfg, drawn) in [
        (
            "Constrained",
            format!("Init == x = 0\n{step}\nSmall == x <= 2"),
            "CONSTRAINT Small\n",
            0,
        ),
        (
            "ActionConstrained",
            format!("Init == x = 0\n{step}\nUp == x' > x"),
            "ACTION_CONSTRAINT Up\n",
            0,
        ),
        (
            "ManyInit",
            "Init == x \\in {0, 1, 5}\nNext == x # 5 /\\ x' = x + RandomElement({1})\n".to_owned(),
            "",
            0,
        ),
        (
            "Recursive",
            "RECURSIVE Sum(_)\nSum(n) == IF n = 0 THEN 0 ELSE RandomElement({1, 2}) + Sum(n - 1)\nInit == x = 0\nNext == Sum(2) = 0 /\\ x' = x + 1".to_owned(),
            "",
            2,
        ),
    ] {
        let spec = drawing_module(&dir, name, &body, cfg);
        for compat in [false, true] {
            let report = run(&spec, compat, 0, 1);
            assert_eq!(report["verdict"], "deadlock", "{name}: {report:#}");
            let document = report["counterexample"]["trace"].clone();
            assert_eq!(ending_draws(&document), drawn, "{name}: {document:#}");
            let outcome = validation(&spec, compat, &document);
            assert_eq!(outcome, Validation::Valid, "{name}: {document:#}");
            if drawn == 0 {
                continue;
            }
            // The recursion draws once per depth, so every pair of results
            // is an honest record (#1471).
            for record in [
                serde_json::json!([[1, 1]]),
                serde_json::json!([[1, 2]]),
                serde_json::json!([[2, 1]]),
                serde_json::json!([[2, 2]]),
            ] {
                let mut same = document.clone();
                same["ending_draws"] = record;
                assert_eq!(
                    validation(&spec, compat, &same),
                    Validation::Valid,
                    "{name}"
                );
            }
            for record in [
                serde_json::json!([[2]]),
                serde_json::json!([[3, 3]]),
                serde_json::json!([[1, 1, 1]]),
                serde_json::json!([[]]),
            ] {
                let mut forged = document.clone();
                forged["ending_draws"] = record.clone();
                let outcome = validation(&spec, compat, &forged);
                assert!(
                    matches!(outcome, Validation::Unsupported(_)),
                    "{name} with {record}: {outcome:?}"
                );
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// Every record of up to two actions and two values from `values`, with the
/// absent and empty records.
fn forged_records(values: &[Value]) -> Vec<Value> {
    use serde_json::json;
    let mut records = vec![Value::Null, json!([]), json!([[]]), json!([[], []])];
    for a in values {
        records.push(json!([[a]]));
        records.push(json!([[], [a]]));
        for b in values {
            records.push(json!([[a, b]]));
            records.push(json!([[a], [b]]));
            records.push(json!([[a, b], []]));
        }
    }
    records
}

/// The two ways a configuration puts a draw where the module's text has
/// none: a constant operator bound to a drawing definition, and a pure
/// definition replaced by one.
const SUBSTITUTED: [(&str, &str); 2] = [
    ("Const", "CONSTANT Pick(_)\nReal(T) == RandomElement(T)\n"),
    (
        "Redef",
        "Pick(T) == CHOOSE v \\in T : TRUE\nReal(T) == RandomElement(T)\n",
    ),
];

/// A draw that reaches `Next` only through a configuration substitution is
/// a draw: the claimed deadlock of a specification that always has a
/// successor never validates, whatever the trace records, and the honest
/// deadlocks behind the same substitution validate as visible draws do.
#[test]
fn a_draw_behind_a_substitution_is_replayed() {
    use dive_api::trace::Validation;
    use serde_json::json;
    let dir = std::env::temp_dir().join(format!("dive-core-random-subst-{}", std::process::id()));
    let cfg = "CONSTANT Pick <- Real\n";
    for (kind, defs) in SUBSTITUTED {
        let module = |name: &str, init: &str, next: &str| {
            let name = format!("{kind}{name}");
            let body = format!("{defs}Init == {init}\nNext ==\n  {next}");
            drawing_module(&dir, &name, &body, cfg)
        };
        // Either result of the draw gives a step.
        let live = module(
            "Live",
            "x = 0",
            "LET s == Pick({1, 2}) IN x' \\in {1, 2} /\\ s = x'",
        );
        // No result gives a step; a result of 1 does not; a step, then none.
        let dead = module("Dead", "x = 0", "Pick({1, 2}) = 0 /\\ x' = 1");
        let coin = module(
            "Coin",
            "x = 0",
            "LET r == Pick({0, 1}) IN r = 0 /\\ x' = 1 - x",
        );
        let step = module("Step", "x = 0", "x < 2 /\\ x' = x + Pick({1})");
        let init = module("Init", "x = Pick({0, 1})", "x < 2 /\\ x' = x + 1");
        for compat in [false, true] {
            for &seed in SEEDS {
                let report = run(&live, compat, seed, 1);
                assert_ne!(report["verdict"], "deadlock", "{kind}: {report:#}");
            }
            for record in forged_records(&[json!(1), json!(2), json!(5)]) {
                let outcome = validation(&live, compat, &claimed_deadlock(&record));
                assert!(
                    matches!(outcome, Validation::Unsupported(_)),
                    "{kind} with {record}: {outcome:?}"
                );
            }

            let report = run(&dead, compat, 0, 1);
            assert_eq!(report["verdict"], "deadlock", "{kind}: {report:#}");
            let document = report["counterexample"]["trace"].clone();
            assert_eq!(ending_draws(&document), 1, "{kind}: {document:#}");
            assert_eq!(validation(&dead, compat, &document), Validation::Valid);

            let document = SEEDS
                .iter()
                .map(|&seed| run(&coin, compat, seed, 1))
                .find(|report| report["verdict"] == "deadlock")
                .map(|report| report["counterexample"]["trace"].clone())
                .expect("a seed that deadlocks");
            assert_eq!(validation(&coin, compat, &document), Validation::Valid);
            for record in [Value::Null, json!([[0]]), json!([[7]]), json!([[1, 1]])] {
                let mut forged = document.clone();
                forged["ending_draws"] = record.clone();
                let outcome = validation(&coin, compat, &forged);
                assert!(
                    matches!(outcome, Validation::Unsupported(_)),
                    "{kind} with {record}: {outcome:?}"
                );
            }

            // Steps and Init behind the substitution: the honest trace
            // validates and a changed state does not.
            for (spec, length) in [(&step, 3), (&init, 0)] {
                let report = run(spec, compat, 0, 1);
                assert_eq!(report["verdict"], "deadlock", "{kind}: {report:#}");
                let document = report["counterexample"]["trace"].clone();
                let states = document["states"].as_array().expect("states").len();
                assert!(length == 0 || states == length, "{kind}: {document:#}");
                assert_eq!(
                    validation(spec, compat, &document),
                    Validation::Valid,
                    "{kind}: {document:#}"
                );
                let mut changed = document.clone();
                changed["states"][0]["values"]["x"] = json!(5);
                let outcome = validation(spec, compat, &changed);
                assert!(!outcome.is_valid(), "{kind}: {outcome:?}");
                if states > 1 {
                    let mut short = document.clone();
                    short["states"].as_array_mut().expect("states").pop();
                    short["length"] = json!(states - 1);
                    let outcome = validation(spec, compat, &short);
                    assert!(!outcome.is_valid(), "{kind}: {outcome:?}");
                }
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// A place has one value in the whole expansion: a helper operator two
/// actions call validates when both draw the same result, and is unsupported,
/// never valid, when the record gives the place a value per action. A draw
/// bound outside the disjunction the actions were split from is one draw in
/// all of them, and no record validates its deadlock.
#[test]
fn a_drawing_helper_shared_by_two_actions_has_one_value_per_place() {
    use dive_api::trace::Validation;
    use serde_json::json;
    let dir = std::env::temp_dir().join(format!("dive-core-random-helper-{}", std::process::id()));
    let helper = "Pick(T) == RandomElement(T)\nSub(T) == RandomSubset(1, T)\n";
    let module = |name: &str, next: &str| {
        let body = format!("{helper}Init == x = 0\nNext ==\n  {next}");
        drawing_module(&dir, name, &body, "")
    };
    let never = module(
        "Never",
        "\\/ Pick({1, 2}) = 0 /\\ x' = 1\n  \\/ Pick({3, 4}) = 0 /\\ x' = 2",
    );
    let split = module(
        "Split",
        "\\/ Sub({1, 2}) = {1} /\\ x' = 1\n  \\/ Sub({1, 2}) = {2} /\\ x' = 2",
    );
    let sets = [json!({"set": [1]}), json!({"set": [2]})];
    for compat in [false, true] {
        // The two calls cannot return one value: the honest record gives the
        // place two.
        let report = run(&never, compat, 0, 1);
        assert_eq!(report["verdict"], "deadlock", "Never: {report:#}");
        let document = report["counterexample"]["trace"].clone();
        assert_eq!(ending_draws(&document), 2, "Never: {document:#}");
        let outcome = validation(&never, compat, &document);
        assert!(
            matches!(outcome, Validation::Unsupported(_)),
            "Never: {outcome:?}"
        );

        let document = SEEDS
            .iter()
            .map(|&seed| run(&split, compat, seed, 1))
            .find(|report| report["verdict"] == "deadlock")
            .map(|report| report["counterexample"]["trace"].clone())
            .expect("a seed that deadlocks");
        let honest = json!([[{"set": [2]}], [{"set": [1]}]]);
        assert_eq!(document["ending_draws"], honest, "Split: {document:#}");
        let outcome = validation(&split, compat, &document);
        assert!(
            matches!(outcome, Validation::Unsupported(_)),
            "Split: {outcome:?}"
        );
        for record in forged_records(&sets) {
            let outcome = validation(&split, compat, &claimed_deadlock(&record));
            assert!(!outcome.is_valid(), "Split with {record}: {outcome:?}");
        }

        // One draw used by both actions: a `LET` around the disjunction or
        // around an existential, and an operator's argument.
        for (name, next) in [
            (
                "LetOuter",
                "LET s == Sub({1, 2}) IN\n    \\/ s = {1} /\\ x' = 1\n    \\/ s = {2} /\\ x' = 2",
            ),
            (
                "ExOuter",
                "LET s == Sub({1, 2}) IN \\E i \\in {1, 2} : s = {i} /\\ x' = i",
            ),
            ("Argument", "Both(Sub({1, 2}))"),
        ] {
            let both = "Both(s) ==\n  \\/ s = {1} /\\ x' = 1\n  \\/ s = {2} /\\ x' = 2\n";
            let body = format!("{helper}{both}Init == x = 0\nNext ==\n  {next}");
            let spec = drawing_module(&dir, name, &body, "");
            for &seed in SEEDS {
                let report = run(&spec, compat, seed, 1);
                assert_ne!(report["verdict"], "deadlock", "{name}: {report:#}");
            }
            for record in forged_records(&sets) {
                let outcome = validation(&spec, compat, &claimed_deadlock(&record));
                assert!(!outcome.is_valid(), "{name} with {record}: {outcome:?}");
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// Definitions and configuration lines for a draw behind a replaced
/// standard operator, and a module whose `Real` an instance imports.
const STD_DEFS: &str =
    "Rc(T) == RandomElement(T)\nH(T) == RandomElement(T)\nW(T) == Cardinality(T)\n";
const STD_PLAIN: &str = "CONSTANT Cardinality <- Rc\n";
const STD_SCOPED: &str = "CONSTANT Cardinality <- [FiniteSets] Rc\n";
const INSTANCE_DEFS: &str = "CONSTANT Pick(_)\nINSTANCE Ext\n";

/// A private directory holding `Ext`, and a writer of one-variable modules
/// in it from definitions, `Init`, `Next` and configuration lines.
fn substituted_modules(tag: &str) -> (PathBuf, impl Fn(&str, &str, &str, &str, &str) -> PathBuf) {
    let dir = std::env::temp_dir().join(format!("dive-core-random-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    std::fs::write(
        dir.join("Ext.tla"),
        "---- MODULE Ext ----\nEXTENDS TLC\nReal(T) == RandomElement(T)\n====\n",
    )
    .expect("module");
    let at = dir.clone();
    let module = move |name: &str, defs: &str, init: &str, next: &str, cfg: &str| {
        let body = format!("{defs}Init == {init}\nNext ==\n  {next}");
        drawing_module(&at, name, &body, cfg)
    };
    (dir, module)
}

/// One draw `s`, bound by a `LET` around two disjuncts, gives a successor
/// for either result. Hidden behind a replaced standard operator
/// (`Cardinality <- Rc`, also module-scoped) or a definition of an
/// instantiated module it is still one draw: no record gives it a value in
/// each action, so a claimed deadlock never validates.
#[test]
fn a_shared_draw_behind_a_replaced_standard_operator_is_one_draw() {
    use serde_json::json;
    let (dir, module) = substituted_modules("std-shared");
    let helper = "(s = 1 /\\ H({0}) = 0 /\\ x' = 1) \\/ (s = 2 /\\ H({0}) = 0 /\\ x' = 2)";
    let shared = [
        module(
            "StdThird",
            STD_DEFS,
            "x = 0",
            "\\/ LET s == Cardinality({x + 1, x + 2}) IN (s = 1 /\\ x' = 1) \\/ (s = 2 /\\ x' = 2)\n  \\/ RandomElement({0}) = 1 /\\ x' = 9",
            STD_PLAIN,
        ),
        module(
            "StdHelper",
            STD_DEFS,
            "x = 0",
            &format!("LET s == Cardinality({{x + 1, x + 2}}) IN {helper}"),
            STD_PLAIN,
        ),
        module(
            "StdConstant",
            STD_DEFS,
            "x = 0",
            &format!("LET s == Cardinality({{1, 2}}) IN {helper}"),
            STD_PLAIN,
        ),
        module(
            "StdScoped",
            STD_DEFS,
            "x = 0",
            &format!("LET s == W({{x + 1, x + 2}}) IN {helper}"),
            STD_SCOPED,
        ),
        module(
            "InstanceShared",
            INSTANCE_DEFS,
            "x = 0",
            "LET s == Pick({1, 2}) IN (s = 1 /\\ x' = 1) \\/ (s = 2 /\\ x' = 2)",
            "CONSTANT Pick <- Real\n",
        ),
    ];
    let records = [
        json!([[2], [1], [0]]),
        json!([[2], [1]]),
        json!([[1], [2]]),
        json!([[2, 0], [1, 0]]),
        json!([[1, 0], [2, 0]]),
        json!([[2, 0], [1]]),
        json!([[2], [1, 0]]),
        json!([[1], [0]]),
        json!([[2], [0]]),
        json!([[2]]),
        json!([[1]]),
        json!([[2, 1, 0]]),
        json!([[2, 0]]),
        json!([[2, 1]]),
        json!([[0], [0]]),
        json!([]),
        Value::Null,
    ];
    for compat in [false, true] {
        for spec in &shared {
            for &seed in SEEDS {
                let report = run(spec, compat, seed, 1);
                assert_ne!(report["verdict"], "deadlock", "{spec:?}: {report:#}");
            }
            for record in &records {
                let outcome = validation(spec, compat, &claimed_deadlock(record));
                assert!(!outcome.is_valid(), "{spec:?} with {record}: {outcome:?}");
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// The honest deadlocks, steps and initial states of a specification whose
/// draw sits behind a replaced standard operator (plain, module-scoped,
/// infix), a chain of replacements or a definition of an instantiated
/// module validate, and a forged record or a changed state does not.
#[test]
fn a_draw_behind_a_replaced_standard_operator_is_replayed() {
    use dive_api::trace::Validation;
    use serde_json::json;
    let (dir, module) = substituted_modules("std-honest");
    // No result of the draw gives a step.
    let dead = [
        module(
            "StdDead",
            STD_DEFS,
            "x = 0",
            "Cardinality({1, 2}) = 0 /\\ x' = 1",
            STD_PLAIN,
        ),
        module(
            "StdScopedDead",
            STD_DEFS,
            "x = 0",
            "W({1, 2}) = 0 /\\ x' = 1",
            STD_SCOPED,
        ),
        module(
            "StdInfix",
            "Rp(a, b) == RandomElement({a, b})\n",
            "x = 0",
            "(1 + 2) = 0 /\\ x' = 1",
            "CONSTANT + <- Rp\n",
        ),
        module(
            "Chain",
            "CONSTANT Pick(_)\nMid(T) == Pick(T)\nReal(T) == RandomElement(T)\nTop(T) == CHOOSE v \\in T : TRUE\n",
            "x = 0",
            "Top({1, 2}) = 0 /\\ x' = 1",
            "CONSTANT Pick <- Real\nCONSTANT Top <- Mid\n",
        ),
        module(
            "InstanceDead",
            INSTANCE_DEFS,
            "x = 0",
            "Pick({1, 2}) = 0 /\\ x' = 1",
            "CONSTANT Pick <- Real\n",
        ),
    ];
    let step = module(
        "StdStep",
        STD_DEFS,
        "x = 0",
        "x < 2 /\\ x' = x + Cardinality({1})",
        STD_PLAIN,
    );
    let init = module(
        "StdInit",
        STD_DEFS,
        "x = Cardinality({0, 1})",
        "x < 2 /\\ x' = x + 1",
        STD_PLAIN,
    );
    for compat in [false, true] {
        for spec in &dead {
            let report = run(spec, compat, 0, 1);
            assert_eq!(report["verdict"], "deadlock", "{spec:?}: {report:#}");
            let document = report["counterexample"]["trace"].clone();
            assert_eq!(ending_draws(&document), 1, "{spec:?}: {document:#}");
            assert_eq!(
                validation(spec, compat, &document),
                Validation::Valid,
                "{spec:?}: {document:#}"
            );
            let mut forged = document.clone();
            forged["ending_draws"] = json!([[0]]);
            let outcome = validation(spec, compat, &forged);
            assert!(!outcome.is_valid(), "{spec:?}: {outcome:?}");
        }
        for spec in [&step, &init] {
            let report = run(spec, compat, 0, 1);
            assert_eq!(report["verdict"], "deadlock", "{spec:?}: {report:#}");
            let document = report["counterexample"]["trace"].clone();
            assert_eq!(
                validation(spec, compat, &document),
                Validation::Valid,
                "{spec:?}: {document:#}"
            );
            let mut changed = document.clone();
            changed["states"][0]["values"]["x"] = json!(5);
            let outcome = validation(spec, compat, &changed);
            assert!(!outcome.is_valid(), "{spec:?}: {outcome:?}");
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// Records of small integers for a claimed one-state deadlock of a
/// specification with a shared draw from `{1, 2}`.
fn integer_records() -> Vec<Value> {
    use serde_json::json;
    vec![
        json!([[2], [1]]),
        json!([[2], [1], []]),
        json!([[1], [2]]),
        json!([[2], [1], [0]]),
        json!([[2, 2], [1, 1]]),
        json!([[2, 1]]),
        json!([[1, 2]]),
        json!([[2]]),
        json!([[1]]),
        json!([[], [2], [1]]),
        json!([[2], [], [1]]),
        json!([]),
        Value::Null,
    ]
}

/// A value can hold a draw that runs later: a set filter over `Nat` keeps
/// its predicate. Passed to an operator whose body is two disjuncts, or
/// bound by an `\E` around them, the one filter reaches both actions inside
/// a value, a record, a tuple, a union or a set of sequences. Either
/// membership answer gives a successor, so no record validates a deadlock.
#[test]
fn a_shared_draw_inside_a_bound_value_is_one_draw() {
    let dir = std::env::temp_dir().join(format!("dive-core-random-value-{}", std::process::id()));
    let b = "(1 \\in S /\\ x' = 1) \\/ (1 \\notin S /\\ x' = 2)";
    let f = "{i \\in Nat : RandomElement({1, 2}) = 1}";
    let g = format!("G(S) == {b}\nRc(T) == RandomElement(T)\n");
    let rc = "Rc(T) == RandomElement(T)\n";
    let on = |test: &str| format!("({test} /\\ x' = 1) \\/ (~({test}) /\\ x' = 2)");
    let replaced = "CONSTANT Cardinality <- Rc\n";
    let shapes: Vec<(&str, String, String, &str)> = vec![
        ("Argument", g.clone(), format!("G({f})"), ""),
        (
            "Bound",
            String::new(),
            format!("\\E S \\in {{{f}}} : {b}"),
            "",
        ),
        (
            "Field",
            format!("GR(r) == {}\n", on("1 \\in r.a")),
            format!("GR([a |-> {f}])"),
            "",
        ),
        (
            "BoundField",
            String::new(),
            format!("\\E r \\in {{[a |-> {f}]}} : {}", on("1 \\in r.a")),
            "",
        ),
        (
            "Element",
            format!("GT(t) == {}\n", on("1 \\in t[1]")),
            format!("GT(<<{f}>>)"),
            "",
        ),
        ("Union", g.clone(), format!("G({f} \\cup {{5}})"), ""),
        (
            "BoundUnion",
            String::new(),
            format!("\\E S \\in {{{f} \\cup {{5}}}} : {b}"),
            "",
        ),
        (
            "SeqFilter",
            format!("GS(S) == {}\n", on("<<1>> \\in S")),
            "GS({s \\in Seq({1}) : RandomElement({1, 2}) = 1})".to_owned(),
            "",
        ),
        (
            "Helper",
            g.clone(),
            "G({i \\in Nat : Rc({1, 2}) = 1})".to_owned(),
            "",
        ),
        (
            "BoundHelper",
            rc.to_owned(),
            format!("\\E S \\in {{{{i \\in Nat : Rc({{1, 2}}) = 1}}}} : {b}"),
            "",
        ),
        (
            "Replaced",
            g.clone(),
            "G({i \\in Nat : Cardinality({1, 2}) = 1})".to_owned(),
            replaced,
        ),
        (
            "BoundReplaced",
            rc.to_owned(),
            format!("\\E S \\in {{{{i \\in Nat : Cardinality({{1, 2}}) = 1}}}} : {b}"),
            replaced,
        ),
    ];
    for (name, defs, next, cfg) in &shapes {
        let body = format!(
            "LOCAL INSTANCE Sequences\n{defs}Init == x = 0\nSt == x # 0 /\\ x' = x\nNext ==\n  \\/ {next}\n  \\/ St"
        );
        let spec = drawing_module(&dir, name, &body, cfg);
        for compat in [false, true] {
            for &seed in SEEDS {
                let report = run(&spec, compat, seed, 1);
                assert_ne!(report["verdict"], "deadlock", "{name}: {report:#}");
            }
            for record in integer_records() {
                let outcome = validation(&spec, compat, &claimed_deadlock(&record));
                assert!(!outcome.is_valid(), "{name} with {record}: {outcome:?}");
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// Two actions drawing through one helper, under a `LET` whose values cannot
/// draw: the honest deadlock validates when both drew the same result and is
/// unsupported when they drew different ones, since a place has one value in
/// the whole expansion. It is never invalid.
#[test]
fn actions_drawing_different_results_at_one_place_are_unsupported() {
    use dive_api::trace::Validation;
    let dir = std::env::temp_dir().join(format!("dive-core-random-let-{}", std::process::id()));
    let pick = "Pick(T) == RandomElement(T)\n";
    let constant = drawing_module(
        &dir,
        "ConstantLet",
        &format!(
            "CONSTANT N\n{pick}Init == x = 0\nNext ==\n  LET top == N + 1 IN\n    \\/ x < top /\\ Pick({{0, 1}}) = 1 /\\ x' = x + 1\n    \\/ x < top /\\ Pick({{0, 1, 2}}) = 2 /\\ x' = x + 2"
        ),
        "CONSTANT N = 3\n",
    );
    let state = drawing_module(
        &dir,
        "StateLet",
        &format!(
            "{pick}Init == x = 0\nNext ==\n  LET lim == x + 2\n      r == [sum |-> x + 1, room |-> 4 - x] IN\n    \\/ x < lim /\\ r.room > 0 /\\ Pick({{0, 1}}) = 1 /\\ x' = x + 1\n    \\/ x < lim /\\ r.room > 0 /\\ Pick({{0, 1, 2}}) = 2 /\\ x' = x + 2"
        ),
        "",
    );
    for spec in [&constant, &state] {
        for compat in [false, true] {
            let (mut same, mut apart) = (false, false);
            for seed in 0..12 {
                let report = run(spec, compat, seed, 1);
                if report["verdict"] != "deadlock" {
                    continue;
                }
                let document = report["counterexample"]["trace"].clone();
                let draws = &document["ending_draws"];
                let outcome = validation(spec, compat, &document);
                if draws[0][0] == draws[1][0] {
                    same = true;
                    assert_eq!(outcome, Validation::Valid, "{spec:?} at seed {seed}");
                } else {
                    apart = true;
                    assert!(
                        matches!(outcome, Validation::Unsupported(_)),
                        "{spec:?} at seed {seed}: {outcome:?}"
                    );
                }
            }
            assert!(same && apart, "{spec:?}: same {same}, apart {apart}");
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// Modules whose two disjuncts read one definition holding the deferred
/// draw `f`: a name, the definitions, the disjuncts and configuration lines.
fn definition_shapes(f: &str) -> Vec<(&'static str, String, String, &'static str)> {
    let on = |test: &str| format!("({test} /\\ x' = 1) \\/ (~({test}) /\\ x' = 2)");
    let member = on("1 \\in S");
    let drawn = "(F[1] = 1 /\\ x' = 1) \\/ (F[1] = 2 /\\ x' = 2)";
    vec![
        ("DefFilter", format!("S == {f}\n"), member.clone(), ""),
        (
            "DefHelper",
            "Pick(T) == RandomElement(T)\nS == {i \\in Nat : Pick({1, 2}) = 1}\n".to_owned(),
            member.clone(),
            "",
        ),
        (
            "DefConstant",
            format!("CONSTANT C\nS == {f}\n"),
            on("1 \\in C"),
            "CONSTANT C <- S\n",
        ),
        (
            "DefInstance",
            "I == INSTANCE InstM\n".to_owned(),
            on("1 \\in I!S"),
            "",
        ),
        (
            "DefBound",
            format!("S == {f}\nA(p) == p \\in S /\\ x' = 1\nB(p) == p \\notin S /\\ x' = 2\n"),
            "\\E p \\in {1} : A(p) \\/ B(p)".to_owned(),
            "",
        ),
        (
            "DefSubset",
            format!("S == SUBSET {f}\n"),
            on("{1} \\in S"),
            "",
        ),
        (
            "DefFcnSet",
            format!("S == [{{1}} -> {f}]\n"),
            on("[i \\in {1} |-> 1] \\in S"),
            "",
        ),
        (
            "DefRecord",
            format!("R == [a |-> {f}]\n"),
            on("1 \\in R.a"),
            "",
        ),
        (
            "DefValues",
            "F == [i \\in {1, 2} |-> {j \\in Nat : RandomElement({1, 2}) = 1}]\n".to_owned(),
            on("1 \\in F[1]"),
            "",
        ),
        (
            "DefLazy",
            "F == [i \\in Nat |-> RandomElement({1, 2})]\n".to_owned(),
            drawn.to_owned(),
            "",
        ),
        (
            "DefMade",
            "Mk(r) == [i \\in Nat |-> r]\nF == Mk(RandomElement({1, 2}))\n".to_owned(),
            drawn.to_owned(),
            "",
        ),
        (
            "StateFilter",
            "S == {i \\in Nat : RandomElement({x + 1, x + 2}) = 1}\n".to_owned(),
            member.clone(),
            "",
        ),
        (
            "StateLazy",
            "F == [i \\in Nat |-> RandomElement({x + 1, x + 2})]\n".to_owned(),
            drawn.to_owned(),
            "",
        ),
    ]
}

/// A definition can hold a draw that runs later without being bound in any
/// action's context: a set filter over `Nat`, a function over `Nat`, alone or
/// inside `SUBSET`, a function set, a record or a function's values, behind a
/// helper, a substituted constant, an instance or an `\E`, at constant or
/// state level. Two disjuncts reading it read one value, either answer gives
/// a successor, and no record validates a deadlock.
#[test]
fn a_shared_draw_inside_a_definition_is_one_draw() {
    let dir = std::env::temp_dir().join(format!("dive-core-random-def-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    let f = "{i \\in Nat : RandomElement({1, 2}) = 1}";
    std::fs::write(
        dir.join("InstM.tla"),
        format!("---- MODULE InstM ----\nEXTENDS Naturals, TLC\nS == {f}\n====\n"),
    )
    .expect("module");
    for (name, defs, next, cfg) in &definition_shapes(f) {
        let body =
            format!("{defs}Init == x = 0\nSt == x # 0 /\\ x' = x\nNext ==\n  \\/ {next}\n  \\/ St");
        let spec = drawing_module(&dir, name, &body, cfg);
        for compat in [false, true] {
            for &seed in SEEDS {
                let report = run(&spec, compat, seed, 1);
                assert_ne!(report["verdict"], "deadlock", "{name}: {report:#}");
            }
            for record in integer_records() {
                let outcome = validation(&spec, compat, &claimed_deadlock(&record));
                assert!(
                    matches!(outcome, dive_api::trace::Validation::Unsupported(_)),
                    "{name} with {record}: {outcome:?}"
                );
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// A draw bound by `Init` or an action around the conjunct that uses it is
/// one value per binding in the default profile, its TLA+ meaning (D-050):
/// `x' = s + s` reaches only 2 and 4, so `Inv` holds. TLC evaluates such a
/// binding again at every use and can reach 3 (#1479). `--compat=tlc`
/// refuses, by name, a second use in one conjunct, a use under a bound variable
/// and a use after a conjunct with several successors. One use, and a
/// binding inside the conjunct that TLC evaluates once, still run.
#[test]
fn a_reused_let_draw_is_one_value_by_default_and_refused_under_compat() {
    let dir = std::env::temp_dir().join(format!("dive-core-random-reuse-{}", std::process::id()));
    let module = |name: &str, init: &str, next: &str| {
        let body = format!("Init == {init}\nNext ==\n  {next}\nInv == x # 3");
        drawing_module(&dir, name, &body, "INVARIANT Inv\n")
    };
    let draw = "LET s == RandomElement({1, 2}) IN";
    let twice = "used more than once in one conjunct";
    let again = "used under a quantifier or after a conjunct with several successors";
    let refused = [
        (
            "Twice",
            "x = 0".to_owned(),
            format!("{draw} x' = s + s"),
            twice,
        ),
        (
            "InitTwice",
            format!("{draw} x = s + s"),
            "x' = x".to_owned(),
            twice,
        ),
        (
            "Under",
            "x = 0".to_owned(),
            format!("{draw} x' = CHOOSE v \\in {{2, 4}} : v >= s"),
            again,
        ),
        (
            "After",
            "x = 0".to_owned(),
            format!("{draw} /\\ x' \\in {{2, 4}} /\\ s # 0"),
            again,
        ),
    ];
    for (name, init, next, word) in &refused {
        let spec = module(name, init, next);
        for &seed in SEEDS {
            let report = run(&spec, true, seed, 1);
            assert_eq!(report["verdict"], "unsupported", "{name}: {report:#}");
            assert!(
                report["message"].as_str().is_some_and(|m| m.contains(word)),
                "{name}: {report:#}"
            );
            let report = run(&spec, false, seed, 1);
            assert_ne!(report["verdict"], "unsupported", "{name}: {report:#}");
        }
    }
    // The issue's model: one value per binding, so no state has x = 3.
    let spec = module("Twice", "x = 0", &format!("{draw} x' = s + s"));
    for &seed in SEEDS {
        let report = run(&spec, false, seed, 1);
        assert_eq!(report["verdict"], "success", "seed {seed}: {report:#}");
    }
    let runs = [
        ("Once", format!("{draw} x' = 2 * s")),
        ("Inside", format!("x' = {draw} s + s")),
    ];
    for (name, next) in &runs {
        let spec = module(name, "x = 0", next);
        for compat in [false, true] {
            for &seed in SEEDS {
                let report = run(&spec, compat, seed, 1);
                assert_eq!(
                    report["verdict"], "success",
                    "{name} compat={compat}: {report:#}"
                );
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

#[test]
fn draws_reused_after_a_quantifier_or_through_recursion_refuse_under_compat() {
    let dir = std::env::temp_dir().join(format!("dive-core-random-reach-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    let write = |name: &str, body: &str| {
        let spec = dir.join(format!("{name}.tla"));
        let head = "EXTENDS Naturals, TLC\nVARIABLES x, y\n";
        std::fs::write(
            &spec,
            format!("---- MODULE {name} ----\n{head}{body}\n====\n"),
        )
        .expect("module");
        std::fs::write(
            spec.with_extension("cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .expect("config");
        spec
    };
    let again = "used under a quantifier or after a conjunct with several successors";
    let twice = "used more than once in one conjunct";
    let refused = [
        // TLC draws `s` again for each `i`, and finds x = 2 /\ y = 25.
        (
            "QuantInit",
            "Init == LET s == RandomElement(1..100) IN\n  /\\ \\E i \\in {1, 2} : x = i\n  /\\ y = s\n\
             Next == UNCHANGED <<x, y>>\nInv == ~(x = 2 /\\ y = 25)",
            again,
        ),
        (
            "QuantNext",
            "Init == x = 0 /\\ y = 0\n\
             Next == LET s == RandomElement(1..3) IN\n  /\\ \\E i \\in {1, 2} : x' = i\n  /\\ y' = s\n\
             Inv == TRUE",
            again,
        ),
        // An operator argument used under a bound variable: TLC draws it
        // again for each `i` and finds the violation at seed 0 (C1).
        (
            "ArgQuantInit",
            "Op(d) == \\E i \\in {1, 2} : x = i /\\ y = d\n\
             Init == Op(RandomElement(1..1000000))\n\
             Next == UNCHANGED <<x, y>>\nInv == ~(x = 2 /\\ y = 240537)",
            again,
        ),
        // The same in an action, after a conjunct with several successors
        // (B2).
        (
            "ArgQuantNext",
            "Op(d) == /\\ \\E i \\in {1, 2} : x' = 1\n          /\\ y' = d\n\
             Init == x = 0 /\\ y = 0\n\
             Next == (x = 0 /\\ Op(RandomElement(1..1000000))) \\/ (x = 1 /\\ UNCHANGED <<x, y>>)\n\
             Inv == TRUE",
            again,
        ),
        // A RECURSIVE operator reaches the draw: TLC draws at each use.
        (
            "Recursive",
            "RECURSIVE Draw(_)\nDraw(n) == IF n = 0 THEN RandomElement({1, 2}) ELSE Draw(n - 1)\n\
             Init == x = 0 /\\ y = 0\nNext == LET s == Draw(1) IN x' = s + s /\\ y' = y\n\
             Inv == x # 3",
            twice,
        ),
    ];
    for (name, body, word) in refused {
        let spec = write(name, body);
        for &seed in SEEDS {
            let report = run(&spec, true, seed, 1);
            assert_eq!(report["verdict"], "unsupported", "{name}: {report:#}");
            assert!(
                report["message"].as_str().is_some_and(|m| m.contains(word)),
                "{name}: {report:#}"
            );
            let report = run(&spec, false, seed, 1);
            assert_ne!(report["verdict"], "unsupported", "{name}: {report:#}");
        }
    }
    // One use in a set the raw plan compiles again, an operator argument
    // used twice in one conjunct, which TLC caches, and one under a
    // quantifier `Next` splits into actions (TLC: 7 generated, 3 distinct):
    // all run in either profile.
    let runs = [
        (
            "UnionOnce",
            "Init == x = 0 /\\ y = 0\n\
             Next == LET s == RandomElement({1, 2}) IN x' \\in UNION {{1, 2}, {s}} /\\ y' = y\n\
             Inv == x # 3",
        ),
        (
            "ArgTwice",
            "Op(a) == a + a\nInit == x = 0 /\\ y = 0\n\
             Next == x' = Op(RandomElement({1, 2})) /\\ y' = y\nInv == x # 3",
        ),
        (
            "ArgSplitNext",
            "Op(d) == \\E i \\in {1, 2} : x' = i /\\ y' = d\n\
             Init == x = 0 /\\ y = 0\nNext == Op(RandomElement(1..3))\nInv == TRUE",
        ),
    ];
    for (name, body) in runs {
        let spec = write(name, body);
        for compat in [false, true] {
            for &seed in SEEDS {
                let report = run(&spec, compat, seed, 1);
                assert_eq!(
                    report["verdict"], "success",
                    "{name} compat={compat}: {report:#}"
                );
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// The shapes of #1471: a draw under `\E i` and one in a `RECURSIVE`
/// operator draw a different result per binding or depth. Their honest
/// deadlocks validate in both profiles, with whatever results the run drew.
#[test]
fn draws_told_apart_by_a_bound_variable_or_recursion_depth_validate() {
    use dive_api::trace::Validation;
    let dir = std::env::temp_dir().join(format!("dive-core-random-bound-{}", std::process::id()));
    let quantified = drawing_spec(
        &dir,
        "Quantified",
        "(\\E i \\in {1, 2} : RandomElement({i}) = 0) /\\ x' = 1",
    );
    let recursive = drawing_module(
        &dir,
        "Recursive",
        "RECURSIVE Sum(_)\nSum(n) == IF n = 0 THEN 0 ELSE RandomElement({1, 2}) + Sum(n - 1)\nInit == x = 0\nNext == Sum(2) = 0 /\\ x' = x + 1",
        "",
    );
    for compat in [false, true] {
        // RandomElement({i}) is i: the record is [[1, 2]].
        assert_eq!(
            validation(
                &quantified,
                compat,
                &claimed_deadlock(&serde_json::json!([[1, 2]]))
            ),
            Validation::Valid
        );
        let mut apart = false;
        for seed in 0..12 {
            for spec in [&quantified, &recursive] {
                let report = run(spec, compat, seed, 1);
                assert_eq!(report["verdict"], "deadlock", "{spec:?}: {report}");
                let document = report["counterexample"]["trace"].clone();
                let draws = &document["ending_draws"][0];
                apart |= spec == &recursive && draws[0] != draws[1];
                assert_eq!(
                    validation(spec, compat, &document),
                    Validation::Valid,
                    "{spec:?} at seed {seed}: {document}"
                );
            }
        }
        assert!(apart, "no seed drew two different results in Sum");
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// A `LET` the generator evaluates on two branches is one draw per binding
/// of `i`, so a specification that always has a successor never validates
/// a deadlock, whatever the record says.
#[test]
fn a_let_draw_under_a_bound_variable_is_one_draw_per_binding() {
    use dive_api::trace::Validation;
    let dir =
        std::env::temp_dir().join(format!("dive-core-random-bound-let-{}", std::process::id()));
    let spec = drawing_spec(
        &dir,
        "BoundLet",
        "\\E i \\in {1, 2} : LET s == RandomElement({1, 2}) IN (s = 1 /\\ x' = i) \\/ (s = 2 /\\ x' = i + 2)",
    );
    let values = [Value::from(1), Value::from(2)];
    for compat in [false, true] {
        for record in forged_records(&values) {
            let outcome = validation(&spec, compat, &claimed_deadlock(&record));
            assert_ne!(outcome, Validation::Valid, "{record}");
        }
        let mut records = Vec::new();
        for a in &values {
            for b in &values {
                for c in &values {
                    for d in &values {
                        records.push(serde_json::json!([[a, b, c, d]]));
                        records.push(serde_json::json!([[a, b], [c, d]]));
                        records.push(serde_json::json!([[a], [b], [c], [d]]));
                    }
                }
            }
        }
        for record in records {
            let outcome = validation(&spec, compat, &claimed_deadlock(&record));
            assert_ne!(outcome, Validation::Valid, "{record}");
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// Where how many draws a call makes is not settled, two different results
/// at one place stay `unsupported`: a draw in a set constructor, under a
/// bound variable whose domain reads a primed variable, and in a definition
/// reached through a configuration substitution or an `INSTANCE`.
#[test]
fn draws_whose_identity_is_open_keep_one_value_per_place() {
    use dive_api::trace::Validation;
    let dir = std::env::temp_dir().join(format!("dive-core-random-open-{}", std::process::id()));
    let filter = drawing_spec(
        &dir,
        "Filter",
        "{i \\in {1, 2} : RandomElement({i}) = i} = {} /\\ x' = 1",
    );
    let primed = drawing_spec(
        &dir,
        "Primed",
        "x' \\in {1, 2} /\\ (\\E i \\in {x'} : RandomElement({i}) = 0)",
    );
    let substituted = drawing_module(
        &dir,
        "Substituted",
        "CONSTANT D\nReal == \\E i \\in {1, 2} : RandomElement({i}) = 0\nInit == x = 0\nNext == D /\\ x' = 1",
        "CONSTANT D <- Real\n",
    );
    std::fs::write(
        dir.join("Inner.tla"),
        "---- MODULE Inner ----\nEXTENDS Naturals, TLC\nReal == \\E i \\in {1, 2} : RandomElement({i}) = 0\n====\n",
    )
    .expect("inner module");
    let instance = drawing_module(
        &dir,
        "Instanced",
        "I == INSTANCE Inner\nInit == x = 0\nNext == I!Real /\\ x' = 1",
        "",
    );
    for spec in [&filter, &primed, &substituted, &instance] {
        for compat in [false, true] {
            let outcome = validation(
                spec,
                compat,
                &claimed_deadlock(&serde_json::json!([[1, 2]])),
            );
            assert!(
                matches!(outcome, Validation::Unsupported(_)),
                "{spec:?}: {outcome:?}"
            );
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// A zero-arity definition that draws is computed once at start-up, as TLC
/// does, so `D` and `~D` in two actions read one value and the expansion
/// makes no draw. A record claiming a deadlock from a draw of `D` (Q7y), or
/// from draws under a bound variable inside `D` (Q7x), is never valid. Nor
/// is one for the variants where `D` draws at each use: a `LET`, an
/// operator with an argument and an instantiated definition.
#[test]
fn a_definition_read_by_two_actions_is_one_value_in_a_deadlock() {
    use dive_api::trace::Validation;
    let dir = std::env::temp_dir().join(format!("dive-core-random-q7-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    std::fs::write(
        dir.join("Q7Inner.tla"),
        "---- MODULE Q7Inner ----\nEXTENDS Naturals, TLC\nD == RandomElement({1, 2}) = 1\n====\n",
    )
    .expect("inner module");
    let split = |d: &str, pos: &str, neg: &str| {
        format!(
            "{d}\nInit == x = 0\nNext == (x = 0 /\\ {pos} /\\ x' = 1) \\/ (x = 0 /\\ {neg} /\\ x' = 2)"
        )
    };
    let forged = [
        serde_json::json!([[1]]),
        serde_json::json!([[2]]),
        serde_json::json!([[1, 2]]),
        serde_json::json!([[2, 1]]),
        serde_json::json!([[2], [1]]),
        serde_json::json!([[1], [2]]),
        serde_json::json!([[2], [2]]),
        serde_json::json!([[2, 1], [2, 1]]),
        serde_json::json!([[]]),
    ];
    let mut specs = vec![
        drawing_module(
            &dir,
            "Q7y",
            &split("D == RandomElement({1, 2}) = 1", "D", "~D"),
            "",
        ),
        drawing_module(
            &dir,
            "Q7x",
            &split(
                "D == \\E i \\in {1, 2} : RandomElement({1, 2}) = i",
                "D",
                "~D",
            ),
            "",
        ),
        drawing_module(
            &dir,
            "Q7Arg",
            &split("D(v) == RandomElement({1, 2}) = v", "D(1)", "~D(1)"),
            "",
        ),
        drawing_module(
            &dir,
            "Q7Instance",
            &split("I == INSTANCE Q7Inner", "I!D", "~I!D"),
            "",
        ),
    ];
    specs.push(drawing_module(
        &dir,
        "Q7Let",
        "Init == x = 0\nNext == LET D == RandomElement({1, 2}) = 1 IN (x = 0 /\\ D /\\ x' = 1) \\/ (x = 0 /\\ ~D /\\ x' = 2)",
        "",
    ));
    for spec in &specs {
        for compat in [false, true] {
            for record in &forged {
                let outcome = validation(spec, compat, &claimed_deadlock(record));
                assert_ne!(outcome, Validation::Valid, "{spec:?} with {record}");
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// Finding the keyed places takes linear time in a chain of `RECURSIVE`
/// operators that each lose their keys in turn: the last is applied inside
/// a set filter, and each of the others only in the body of the next.
#[test]
fn a_long_chain_of_recursive_operators_validates_quickly() {
    use dive_api::trace::Validation;
    let dir = std::env::temp_dir().join(format!("dive-core-random-chain-{}", std::process::id()));
    let length = 1000;
    let names: Vec<String> = (1..=length).map(|k| format!("F{k}(_)")).collect();
    let chain = (2..=length)
        .map(|k| {
            let below = k - 1;
            format!("F{k}(n) == IF n > 5 THEN F{below}(n) ELSE RandomElement({{1, 2}}) = 3\n")
        })
        .collect::<Vec<_>>()
        .concat();
    let body = format!(
        "RECURSIVE {}\nF1(n) == IF n > 5 THEN F1(n - 1) ELSE RandomElement({{1, 2}}) = 3\n{chain}\
         Init == x = 0\nNext == x = 0 /\\ \\E y \\in {{z \\in {{1}} : F{length}(z)}} : x' = 1",
        names.join(", ")
    );
    let spec = drawing_module(&dir, "Chain", &body, "");
    let start = std::time::Instant::now();
    for compat in [false, true] {
        let outcome = validation(&spec, compat, &claimed_deadlock(&serde_json::json!([[2]])));
        assert_eq!(outcome, Validation::Valid);
    }
    assert!(
        start.elapsed() < std::time::Duration::from_secs(30),
        "{:?}",
        start.elapsed()
    );
    std::fs::remove_dir_all(dir).expect("cleanup");
}
