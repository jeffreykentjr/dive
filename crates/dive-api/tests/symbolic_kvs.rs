//! `--strategy symbolic` end to end on the Rust engine: Examples
//! `KeyValueStore` against its TLC goldens, a counterexample the independent
//! validator replays, an exporter refusal, and expression nesting near the
//! depth limit on dive-api's check path.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, ProofKey, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn scratch(name: &str) -> std::io::Result<Directory> {
    let folder =
        std::env::temp_dir().join(format!("dive-symbolic-kvs-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder)?;
    Ok(Directory(folder))
}

/// `MCKVSSafetySmall.cfg` of the pinned Examples corpus.
const SMALL: &str = "CONSTANTS
    Key = {k1, k2}
    Val = {v1, v2}
    TxId = {t1, t2, t3}
    NoVal = NoVal

SPECIFICATION
    Spec

INVARIANTS
    TypeInvariant
    TxLifecycle
";

/// `MCKVSSafetyMedium.cfg` of the pinned Examples corpus.
const MEDIUM: &str = "CONSTANTS
    Key = {k1, k2, k3}
    Val = {v1, v2, v3}
    TxId = {t1, t2}
    NoVal = NoVal

SYMMETRY
    TxIdSymmetric

SPECIFICATION
    Spec

INVARIANTS
    TypeInvariant
    TxLifecycle
";

/// The invariant `check_source.py` adds to MCKVS: it fails at depth 3.
const NO_WRITES: &str = "NoWrites == \\A t \\in tx : written[t] = {}\n";

/// The KVS modules of the dive-api fixtures, with `NoWrites` defined, and
/// `configs` beside them.
fn kvs(name: &str, configs: &[(&str, String)]) -> std::io::Result<Directory> {
    let folder = scratch(name)?;
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/symbolic-kvs");
    std::fs::copy(
        fixtures.join("KeyValueStore.tla"),
        folder.0.join("KeyValueStore.tla"),
    )?;
    let module = std::fs::read_to_string(fixtures.join("MCKVS.tla"))?;
    std::fs::write(
        folder.0.join("MCKVS.tla"),
        module.replacen("====", &format!("{NO_WRITES}===="), 1),
    )?;
    for (config, text) in configs {
        std::fs::write(folder.0.join(config), text)?;
    }
    Ok(folder)
}

/// A request for `module` under `config` in `folder`, with no proof key.
fn request(folder: &Path, module: &str, config: &str) -> CheckRequest {
    let mut request =
        CheckRequest::new(folder.join(module), folder.join(config), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    request
}

/// The outcome and the rows of `request`.
fn run(request: &CheckRequest) -> Result<(Outcome, Vec<Row>), Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| rows.push(row.clone()))?;
    Ok((outcome, rows))
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

/// The verdict and counts of the TLC golden of `config`.
fn golden(config: &str) -> Result<(String, u64, u64, u64), Box<dyn std::error::Error>> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
        "../../conformance/golden/tlc-2026.10.06.014338/examples/specifications/KeyValueStore/{config}.json"
    ));
    let document: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    let result = &document["result"];
    let number = |key: &str| {
        result["counts"][key]
            .as_u64()
            .ok_or_else(|| format!("golden {config} has no {key}"))
    };
    Ok((
        result["verdict"].as_str().unwrap_or_default().to_owned(),
        number("distinct_states")?,
        number("states_generated")?,
        number("depth")?,
    ))
}

/// Symmetric two-transaction histories, with three values plus `NoVal`.
/// The missed-key sets are nested, and the younger of two open transactions
/// cannot have missed a commit. For a fixed missed set, half the local
/// histories write each missed key, as required for `Close` to be enabled.
fn two_transaction_counts(keys: u32) -> (u64, u64) {
    let stores = 4_u64.pow(keys);
    let no_misses = 5_u64.pow(keys);
    // Both open, neither missed a commit. Symmetry identifies the two
    // local histories, so count an unordered multiset of size two.
    let both_no_misses = stores * (no_misses * (no_misses + 1) / 2);
    let writes = 3 * u64::from(keys);
    let mut distinct = stores + both_no_misses;
    let mut generated = 1 + 2 * stores + both_no_misses * (4 + 2 * writes);
    let mut masks = 1;
    for missed in 0..=keys {
        let histories = stores * masks * 8_u64.pow(missed) * 5_u64.pow(keys - missed);
        let closes = histories >> missed;
        distinct += histories;
        generated += histories * (2 + writes) + closes;
        if missed > 0 {
            // Both open with distinct missed sets. The younger one has an
            // empty missed set, so its histories vary without restriction.
            distinct += histories * no_misses;
            generated += no_misses * (histories * (3 + 2 * writes) + closes);
        }
        masks = masks * u64::from(keys - missed) / u64::from(missed + 1);
    }
    (distinct, generated)
}

#[test]
#[ignore = "widened KVS is part of the symbolic slow tier"]
fn widened_kvs_matches_two_transaction_history() -> Checked {
    let configs = [(4, "keys-4.cfg"), (5, "keys-5.cfg"), (7, "keys-7.cfg")];
    let prepared = configs.map(|(keys, cfg)| {
        let names = (1..=keys).map(|n| format!("k{n}")).collect::<Vec<_>>();
        (cfg, MEDIUM.replace("k1, k2, k3", &names.join(", ")))
    });
    let folder = kvs("history", &prepared)?;
    for (keys, cfg) in configs {
        let (outcome, rows) = run(&request(&folder.0, "MCKVS.tla", cfg))?;
        let [row] = rows.as_slice() else {
            return Err(format!("{cfg}: {rows:?}").into());
        };
        assert_eq!(outcome, Outcome::Done(Status::Success), "{cfg}: {row:?}");
        let (distinct, generated) = two_transaction_counts(keys);
        assert_eq!(field(row, "distinct")?, &Json::from(distinct), "{cfg}");
        assert_eq!(field(row, "generated")?, &Json::from(generated), "{cfg}");
    }
    Ok(())
}

#[test]
fn kvs_small_and_medium_have_the_golden_counts() -> Checked {
    let folder = kvs(
        "golden",
        &[
            ("MCKVSSafetySmall.cfg", SMALL.to_owned()),
            ("MCKVSSafetyMedium.cfg", MEDIUM.to_owned()),
        ],
    )?;
    for config in ["MCKVSSafetySmall.cfg", "MCKVSSafetyMedium.cfg"] {
        let (outcome, rows) = run(&request(&folder.0, "MCKVS.tla", config))?;
        assert_eq!(outcome, Outcome::Done(Status::Success), "{rows:?}");
        let [row] = rows.as_slice() else {
            return Err(format!("{config}: {rows:?}").into());
        };
        let (verdict, distinct, generated, depth) = golden(config)?;
        if config == "MCKVSSafetyMedium.cfg" {
            assert_eq!((distinct, generated), two_transaction_counts(3));
        }
        assert_eq!(field(row, "verdict")?, &Json::from(verdict.as_str()));
        assert_eq!(field(row, "distinct")?, &Json::from(distinct));
        assert_eq!(field(row, "generated")?, &Json::from(generated));
        assert_eq!(field(row, "depth")?, &Json::from(depth));
        let keys: Vec<&str> = row.iter().map(|(key, _)| key).collect();
        assert_eq!(
            keys,
            [
                "verdict",
                "distinct",
                "generated",
                "depth",
                "reused",
                "reachable_bdd_nodes",
                "invariants",
                "format",
                "module",
                "config",
                "seconds",
                "profile"
            ]
        );
        assert_eq!(
            field(row, "module")?,
            &Json::from(folder.0.join("MCKVS.tla").display().to_string())
        );
    }
    Ok(())
}

#[test]
fn the_bad_invariant_ends_with_a_validated_trace() -> Checked {
    let bad = format!("{SMALL}\nINVARIANT NoWrites\n");
    let folder = kvs("bad", &[("bad.cfg", bad)])?;

    // In the row.
    let (outcome, rows) = run(&request(&folder.0, "MCKVS.tla", "bad.cfg"))?;
    assert_eq!(outcome, Outcome::Done(Status::Violation));
    let [row] = rows.as_slice() else {
        return Err(format!("{rows:?}").into());
    };
    assert_eq!(field(row, "verdict")?, &Json::from("invariant-violation"));
    assert_eq!(field(row, "depth")?, &Json::from(3_u64));
    assert_eq!(
        field(row, "ending")?,
        &Json::object([
            ("kind", Json::from("invariant")),
            ("name", Json::from("NoWrites"))
        ])
    );
    assert_eq!(field(row, "trace_validated")?, &Json::from(true));
    let trace = field(row, "trace")?.clone();
    let revision = Revision::new(folder.0.join("MCKVS.tla"), folder.0.join("bad.cfg"));
    // A KVS word is a behavior in both profiles.
    for replay in [Replay::Tlc, Replay::Default] {
        assert_eq!(symbolic::validate_trace(&revision, &trace, replay), Ok(()));
    }

    // In the trace file, which holds the same document as Python's
    // `json.dumps` writes it, and the row names it.
    let mut request = request(&folder.0, "MCKVS.tla", "bad.cfg");
    let published = folder.0.join("witness.json");
    request.trace = Some(published.clone());
    let (outcome, rows) = run(&request)?;
    assert_eq!(outcome, Outcome::Done(Status::Violation));
    let [row] = rows.as_slice() else {
        return Err(format!("{rows:?}").into());
    };
    assert!(row.get("trace").is_none());
    assert_eq!(
        field(row, "trace_file")?,
        &Json::from(published.display().to_string())
    );
    let written = std::fs::read_to_string(&published)?;
    assert_eq!(
        written,
        format!("{}\n", dive_symbolic::pyjson::dumps(&trace)?)
    );

    // Without its second state the trace is not a behavior of the model.
    let mut skipped: serde_json::Value = serde_json::from_str(&written)?;
    if let Some(states) = skipped["states"].as_array_mut() {
        states.remove(1);
    }
    let skipped = from_serde(&skipped);
    for replay in [Replay::Tlc, Replay::Default] {
        assert!(symbolic::validate_trace(&revision, &skipped, replay).is_err());
    }
    Ok(())
}

/// `value` as the engine's JSON.
fn from_serde(value: &serde_json::Value) -> Json {
    match value {
        serde_json::Value::Null => Json::Null,
        serde_json::Value::Bool(flag) => Json::Bool(*flag),
        serde_json::Value::Number(number) => number
            .as_u64()
            .map_or_else(|| Json::from(number.to_string()), Json::from),
        serde_json::Value::String(text) => Json::from(text.as_str()),
        serde_json::Value::Array(items) => Json::Array(items.iter().map(from_serde).collect()),
        serde_json::Value::Object(members) => Json::object(
            members
                .iter()
                .map(|(key, value)| (key.clone(), from_serde(value))),
        ),
    }
}

#[test]
fn a_postcondition_config_is_refused_by_the_frontend() -> Checked {
    let view = SMALL.replace("INVARIANTS", "POSTCONDITION store\n\nINVARIANTS");
    let folder = kvs("view", &[("view.cfg", view)])?;
    let (outcome, rows) = run(&request(&folder.0, "MCKVS.tla", "view.cfg"))?;
    assert_eq!(outcome, Outcome::Done(Status::Unsupported));
    let lines: Vec<String> = rows.iter().map(Row::dumps).collect::<Result<_, _>>()?;
    assert_eq!(
        lines,
        [
            r#"{"verdict": "unsupported", "reason": "Dive frontend: symbolic checking admits safety invariants and deadlock only", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
        ]
    );
    Ok(())
}

/// A two-state model whose ASSUME is a chain of `levels` definitions, each
/// `level` around the next: `Q0 == level(Q1)`, ..., `Q<levels> == TRUE`.
fn chain(name: &str, levels: usize, level: &str) -> std::io::Result<Directory> {
    let folder = scratch(name)?;
    let mut module = String::from(
        "---- MODULE Deep ----\nVARIABLE x\nTypeInvariant == x \\in {0, 1}\n\
         Init == x = 0\nNext == x' = IF x = 0 THEN 1 ELSE 0\n",
    );
    let _ = writeln!(module, "Q{levels} == TRUE");
    for index in (0..levels).rev() {
        let _ = writeln!(
            module,
            "Q{index} == {}",
            level.replace("{}", &format!("Q{}", index + 1))
        );
    }
    module.push_str("ASSUME Q0\n====\n");
    std::fs::write(folder.0.join("Deep.tla"), module)?;
    std::fs::write(
        folder.0.join("Deep.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n",
    )?;
    Ok(folder)
}

/// The check path runs the engine on its own large stack: nesting up to the
/// depth limit is evaluated, and nesting past it is refused by the limit,
/// never by the stack of the calling thread. The frame mixes include the
/// heaviest, which a session built off the engine stack refuses on the
/// caller's 1 MiB budget in a debug build. `order_by_path` keeps the
/// refusal off the whole-values fallback.
#[test]
fn nesting_to_the_depth_limit_runs_on_the_engine_stack() -> Checked {
    let limit = dive_symbolic::limits::EVAL_DEPTH_LIMIT;
    let deep = |name: &str, levels: usize, level: &str| {
        let folder = chain(name, levels, level)?;
        let mut request = request(&folder.0, "Deep.tla", "Deep.cfg");
        request.ablation.order_by_path = true;
        let (outcome, rows) = run(&request)?;
        let lines: Vec<String> = rows.iter().map(Row::dumps).collect::<Result<_, _>>()?;
        Ok::<_, Box<dyn std::error::Error>>((outcome, lines))
    };
    // ASSUME and each definition reference take a level; IF takes one more
    // and the EXCEPT mix two more. Each chain is the longest the limit
    // admits.
    for (levels, level) in [
        (limit - 2, "{}"),
        (limit / 2 - 1, "IF TRUE THEN {} ELSE FALSE"),
        (
            limit / 3 - 1,
            "[[w \\in {1} |-> FALSE] EXCEPT ![1] = {}][1]",
        ),
    ] {
        let (outcome, lines) = deep("deep", levels, level)?;
        assert_eq!(
            outcome,
            Outcome::Done(Status::Success),
            "{level}: {lines:?}"
        );
        let (outcome, lines) = deep("deeper", levels + 1, level)?;
        assert_eq!(outcome, Outcome::Done(Status::Unsupported));
        assert_eq!(
            lines,
            [
                r#"{"verdict": "unsupported", "reason": "expression nesting exceeds the depth limit", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
            ],
            "{level}"
        );
    }
    Ok(())
}

/// `--refine-domains` as `refined_search` and `refine_one` treat it: the
/// options it does not combine with are refused before any file is read,
/// and an exporter refusal carries the fields of a refinement pass.
#[test]
fn set_domain_refinement_refuses_before_exporting() -> Checked {
    let view = SMALL.replace("INVARIANTS", "POSTCONDITION store\n\nINVARIANTS");
    let folder = kvs("refined", &[("view.cfg", view)])?;
    let refined = |edit: &dyn Fn(&mut CheckRequest)| {
        let mut request = request(&folder.0, "MCKVS.tla", "view.cfg");
        request.refine_domains = true;
        edit(&mut request);
        run(&request)
    };
    let (outcome, rows) = refined(&|_| {})?;
    assert_eq!(outcome, Outcome::Done(Status::Unsupported));
    let [row] = rows.as_slice() else {
        return Err(format!("{rows:?}").into());
    };
    let keys: Vec<&str> = row.iter().map(|(key, _)| key).collect();
    assert_eq!(
        keys,
        [
            "verdict",
            "reason",
            "module",
            "config",
            "refinement_rounds",
            "learned_members",
            "initial_hint_members",
            "seconds",
            "format",
            "profile"
        ]
    );
    assert_eq!(
        field(row, "format")?,
        &Json::from("dive-symbolic-terminal-report-v1")
    );
    assert_eq!(
        field(row, "reason")?,
        &Json::from("Dive frontend: symbolic checking admits safety invariants and deadlock only")
    );
    assert_eq!(field(row, "refinement_rounds")?, &Json::from(1_u64));
    assert_eq!(field(row, "learned_members")?, &Json::from(0_u64));

    let missing = folder.0.join("missing.json");
    let written = folder.0.join("p.json");
    let edits: [&dyn Fn(&mut CheckRequest); 3] = [
        &|request| request.write_predicate = Some(written.clone()),
        &|request| request.mode = symbolic::Mode::ProveInductive,
        &|request| request.verify_predicate = Some(missing.clone()),
    ];
    for edit in edits {
        let (outcome, rows) = refined(edit)?;
        assert_eq!(outcome, Outcome::Done(Status::Unsupported));
        let lines: Vec<String> = rows.iter().map(Row::dumps).collect::<Result<_, _>>()?;
        assert_eq!(
            lines,
            [
                r#"{"verdict": "unsupported", "reason": "set-domain refinement supports reachability and validated traces", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
            ]
        );
    }
    Ok(())
}

/// A deadline that passes while the exporter refuses is reported as the
/// time limit, as Python's supervisor reports it.
#[test]
fn a_refusal_after_the_deadline_is_the_time_limit() -> Checked {
    let view = SMALL.replace("INVARIANTS", "POSTCONDITION store\n\nINVARIANTS");
    let folder = kvs("deadline", &[("view.cfg", view)])?;
    let mut request = request(&folder.0, "MCKVS.tla", "view.cfg");
    request.budget.time_limit = Some(std::time::Duration::ZERO);
    let (outcome, rows) = run(&request)?;
    assert_eq!(outcome, Outcome::Done(Status::Stopped));
    let lines: Vec<String> = rows.iter().map(Row::dumps).collect::<Result<_, _>>()?;
    assert_eq!(
        lines,
        [
            r#"{"verdict": "stopped", "reason": "time limit", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
        ]
    );
    Ok(())
}
