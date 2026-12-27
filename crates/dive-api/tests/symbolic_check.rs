//! The plumbing of a symbolic check: `check.py`'s command line and rule
//! table through the worker example, and the three replay profiles on Core
//! counterexamples.

#[allow(dead_code, reason = "the example's `main` is not called here")]
#[path = "../examples/symbolic_worker.rs"]
mod worker;

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, Json, Profile, Replay, Revision};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn scratch(name: &str) -> std::io::Result<Directory> {
    let folder =
        std::env::temp_dir().join(format!("dive-symbolic-check-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder)?;
    Ok(Directory(folder))
}

/// Runs the worker on `args` in `folder`: exit status, rows, refusal.
fn worker(folder: &Path, args: &[&str]) -> (u8, String, String) {
    let args: Vec<String> = args
        .iter()
        .map(|arg| {
            if Path::new(arg).extension().is_some_and(|ext| {
                ["tla", "cfg", "json"]
                    .iter()
                    .any(|known| ext.eq_ignore_ascii_case(known))
            }) {
                folder.join(arg).display().to_string()
            } else {
                (*arg).to_owned()
            }
        })
        .collect();
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = worker::run(&args, &mut out, &mut err);
    (
        status,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    )
}

/// Command lines `check.py` refuses, each with the message `python3.11
/// scripts/symbolic/check.py M.tla M.cfg ARGS` gives (exit status 2). Several
/// break more than one rule; the first broken rule in `check.py`'s order
/// wins. Parser errors come before every rule.
const REFUSED: &[(&[&str], &str)] = &[
    (
        &["--workers", "9"],
        "argument --workers: invalid choice: 9 (choose from 1, 2, 3, 4, 5, 6, 7, 8)",
    ),
    (
        &["--workers", "x"],
        "argument --workers: invalid int value: 'x'",
    ),
    (
        &["--path-bound", "x"],
        "argument --path-bound: invalid int value: 'x'",
    ),
    (
        &["--symbolic-path", "--path-bound", "_1"],
        "argument --path-bound: invalid int value: '_1'",
    ),
    (
        &["--k-induction", "1_"],
        "argument --k-induction: invalid int value: '1_'",
    ),
    (
        &["--finite-induction", "--type-invariant", "T"],
        "finite induction accepts only a fresh finite safety question or a portable predicate",
    ),
    (
        &["--time-limit", "abc"],
        "argument --time-limit: invalid positive_seconds value: 'abc'",
    ),
    (
        &["--time-limit", "-1"],
        "argument --time-limit: expected positive finite seconds",
    ),
    (
        &["--max-memory", "99999999999999999999"],
        "argument --max-memory: expected a positive number of MiB",
    ),
    (
        &["--max-memory", "0"],
        "argument --max-memory: expected a positive number of MiB",
    ),
    (
        &["--max-memory", "x"],
        "argument --max-memory: invalid positive_mib value: 'x'",
    ),
    (
        &["--recheck", "N.tla"],
        "argument --recheck: expected 2 arguments",
    ),
    (&["--trace"], "argument --trace: expected one argument"),
    (
        &["--auto-core-args", "{"],
        "argument --auto-core-args: invalid loads value: '{'",
    ),
    (&["--foo"], "unrecognized arguments: --foo"),
    (
        &["--compiled", "--occupancy"],
        "argument --occupancy: not allowed with argument --compiled",
    ),
    (
        &["--property-proof", "", "--occupancy"],
        "argument --occupancy: not allowed with argument --property-proof",
    ),
    (
        &["--finite-induction", "--workers", "2", "--path-bound", "1"],
        "finite induction accepts only a fresh finite safety question or a portable predicate",
    ),
    (
        &["--finite-induction", "--max-orbits", "3"],
        "finite induction accepts only a fresh finite safety question or a portable predicate",
    ),
    (
        &["--symbolic-path"],
        "symbolic-path requires a nonnegative --path-bound",
    ),
    (
        &[
            "--symbolic-path",
            "--path-bound",
            "2",
            "--path-bound",
            "-1",
            "--k-induction",
            "0",
        ],
        "symbolic-path requires a nonnegative --path-bound",
    ),
    (
        &[
            "--symbolic-path",
            "--path-bound",
            "2",
            "--k-induction",
            "0",
            "--refine-domains",
        ],
        "--k-induction must be positive",
    ),
    (
        &[
            "--symbolic-path",
            "--path-bound",
            "2",
            "--recheck",
            "N.tla",
            "N.cfg",
        ],
        "symbolic-path uses one source relation and its configured invariants",
    ),
    (
        &["--write-path-receipt", "r.json", "--max-orbits", "5"],
        "path bounds, k-induction and path receipts require symbolic-path",
    ),
    (
        &[
            "--auto-core-args",
            "[]",
            "--trace",
            "t.json",
            "--prove-inductive",
            "--write-predicate",
            "w.json",
        ],
        "auto selects an exhaustive check of a single original configuration",
    ),
    (
        &["--auto-core-args", "[]", "--max-orbits", "0"],
        "--max-orbits requires occupancy and a positive integer",
    ),
    (
        &[
            "--prove-inductive",
            "--verify-predicate",
            "v.json",
            "--max-orbits",
            "1",
        ],
        "direct induction and portable predicate checking require separate runs",
    ),
    (
        &[
            "--write-predicate",
            "w.json",
            "--verify-predicate",
            "v.json",
        ],
        "checking and repairing a portable predicate requires --property-proof",
    ),
    (
        &[
            "--property-proof",
            "",
            "--write-predicate",
            "w.json",
            "--verify-predicate",
            "v.json",
        ],
        "checking and repairing a portable predicate requires --property-proof",
    ),
    (
        &["--property-proof", "", "--refine-domains"],
        "--property-proof requires a nonempty invariant name",
    ),
    (
        &[
            "--property-proof",
            "P",
            "--single-partition",
            "--recheck",
            "N.tla",
            "N.cfg",
            "--trace",
            "t.json",
        ],
        "property proof chooses its own finite closure and induction checks",
    ),
    (
        &[
            "--property-proof",
            "P",
            "--recheck",
            "N.tla",
            "N.cfg",
            "--verify-predicate",
            "v.json",
            "--workers",
            "2",
        ],
        "a portable property predicate belongs to a single revision",
    ),
    (
        &[
            "--compiled",
            "--max-orbits",
            "5",
            "--recheck",
            "N.tla",
            "N.cfg",
        ],
        "--max-orbits requires occupancy and a positive integer",
    ),
    (
        &["--occupancy", "--max-orbits", "0"],
        "--max-orbits requires occupancy and a positive integer",
    ),
    (
        &["--occupancy", "--order-by-path", "--workers", "3"],
        "occupancy does not accept BDD layout or --recheck options",
    ),
    (
        &["--workers", "2", "--refine-domains"],
        "--workers requires compiled checking",
    ),
    (
        &["--compiled", "--prove-inductive", "--trace", "M.tla"],
        "compiled checking accepts one fresh finite safety check",
    ),
    (
        &["--trace", "M.cfg"],
        "trace, predicate output and checked inputs need separate paths",
    ),
    (
        &["--trace", "t.json", "--write-predicate", "t.json"],
        "trace, predicate output and checked inputs need separate paths",
    ),
    (
        &["--write-predicate", "N.tla", "--recheck", "N.tla", "N.cfg"],
        "trace, predicate output and checked inputs need separate paths",
    ),
    (
        &[
            "--symbolic-path",
            "--path-bound",
            "1",
            "--write-path-receipt",
            "r.json",
            "--verify-path-receipt",
            "r.json",
        ],
        "trace, predicate output and checked inputs need separate paths",
    ),
];

#[test]
fn the_usage_table_is_check_pys() -> Checked {
    let folder = scratch("usage")?;
    for name in ["M.tla", "M.cfg", "N.tla", "N.cfg"] {
        std::fs::write(folder.0.join(name), "")?;
    }
    for (extra, message) in REFUSED {
        let args: Vec<&str> = ["M.tla", "M.cfg"].iter().chain(*extra).copied().collect();
        let (status, rows, refusal) = worker(&folder.0, &args);
        assert_eq!(
            (status, rows.as_str(), refusal.as_str()),
            (
                2,
                "",
                format!("symbolic_worker: error: {message}\n").as_str()
            ),
            "{extra:?}"
        );
    }
    let (status, _, refusal) = worker(&folder.0, &[]);
    assert_eq!(
        (status, refusal.as_str()),
        (
            2,
            "symbolic_worker: error: the following arguments are required: module, config\n"
        )
    );
    Ok(())
}

#[test]
fn an_accepted_command_reaches_the_engine() -> Checked {
    let folder = scratch("accepted")?;
    for name in ["M.tla", "M.cfg"] {
        std::fs::write(folder.0.join(name), "")?;
    }
    // The symbolic strategy exports the (empty) module and refuses it.
    for extra in [
        &["--trace", "t.json"][..],
        &["--exporter", "x", "--dive", "y", "--order-by-path"][..],
    ] {
        let args: Vec<&str> = ["M.tla", "M.cfg"].iter().chain(extra).copied().collect();
        assert_eq!(
            worker(&folder.0, &args),
            (
                2,
                format!(
                    "{{\"verdict\": \"unsupported\", \"reason\": \"Dive frontend: \
                     semantic analysis: {}:1:1: error[DIVE-S0004]: no `---- MODULE` header \
                     found\", \"format\": \"dive-symbolic-terminal-report-v1\", \"profile\": \"dive\"}}\n",
                    folder.0.join("M.tla").display()
                ),
                String::new()
            ),
            "{extra:?}"
        );
    }
    // Every other strategy gets past the command line to its own driver.
    for extra in [
        &["--property-proof", "P"][..],
        &["--occupancy", "--max-orbits", "5"][..],
        &["--compiled", "--workers", "8"][..],
        &["--finite-induction"][..],
        &["--finite-induction", "--type-invariant", ""][..],
        &[
            "--symbolic-path",
            "--path-bound",
            " 1_0 ",
            "--k-induction",
            "+2",
        ][..],
        &["--time-limit", "1e20"][..],
        &["--time-limit", "18446744073709551615"][..],
        &["--symbolic-path", "--path-bound", "0", "--k-induction", "2"][..],
    ] {
        let args: Vec<&str> = ["M.tla", "M.cfg"].iter().chain(extra).copied().collect();
        let (_, rows, refusal) = worker(&folder.0, &args);
        assert_eq!(refusal, "", "{extra:?}");
        // Finite-induction rows lead with their format.
        assert!(
            rows.starts_with("{\"verdict\": ")
                || rows.starts_with("{\"format\": \"dive-finite-induction-report-v1\""),
            "{extra:?}: {rows}"
        );
    }
    let missing = folder.0.join("missing-dive");
    let (status, rows, diagnostic) = worker(
        &folder.0,
        &[
            "M.tla",
            "M.cfg",
            "--auto-core-args",
            "[\"M.tla\"]",
            "--dive",
            &missing.to_string_lossy(),
        ],
    );
    assert_eq!(
        diagnostic,
        format!(
            "dive: auto selected Core (semantic analysis: {}:1:1: error[DIVE-S0004]: \
             no `---- MODULE` header found)\n",
            folder.0.join("M.tla").display()
        )
    );
    assert_eq!(status, 3);
    let row: serde_json::Value = serde_json::from_str(&rows)?;
    assert_eq!(row["verdict"], "error");
    assert!(
        row["reason"]
            .as_str()
            .is_some_and(|reason| reason.starts_with("FileNotFoundError:"))
    );
    Ok(())
}

/// `value` as the engine's JSON.
fn json(value: &serde_json::Value) -> Json {
    match value {
        serde_json::Value::Null => Json::Null,
        serde_json::Value::Bool(flag) => Json::Bool(*flag),
        serde_json::Value::Number(number) => number
            .as_i64()
            .map_or_else(|| Json::Float(number.as_f64().unwrap_or(0.0)), Json::from),
        serde_json::Value::String(text) => Json::Str(text.clone()),
        serde_json::Value::Array(items) => Json::Array(items.iter().map(json).collect()),
        serde_json::Value::Object(members) => Json::object(
            members
                .iter()
                .map(|(key, value)| (key.clone(), json(value))),
        ),
    }
}

/// The counterexample Core reports for `revision`.
fn core_trace(
    revision: &Revision,
    compat_tlc: bool,
    seed: i64,
) -> Result<Json, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: revision.module.clone(),
        config: Some(revision.config.clone()),
        compat_tlc,
        seed: Some(seed),
        fp: Some(0),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    let report = dive_api::check_file(&request)?.to_json();
    let trace = &report["counterexample"]["trace"];
    if trace.is_null() {
        return Err(format!("no counterexample: {}", report["verdict"]).into());
    }
    Ok(json(trace))
}

/// A model that draws its initial value at start-up.
const DRAWN: &str = "---- MODULE Drawn ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = RandomElement(1..50)
Next == x' = x
Small == x < 1
====
";

/// A model whose counterexample reaches 2^31: a behavior with unbounded
/// integers, an overflow under TLC's 32-bit ones.
const WIDE: &str = "---- MODULE Wide ----
EXTENDS Naturals
VARIABLE x
Init == x = 1073741824
Next == x' = x + 1073741824
Small == x < 2147483648
====
";

/// A model that starts at the string "0".
const ZERO: &str = "---- MODULE Zero ----
VARIABLE x
Init == x = \"0\"
Next == x' = x
Small == x /= \"0\"
====
";

/// The same behaviour, read from the run's seed, which `TLCGet` reports
/// as a string: "0" in a run with `-seed 0`.
const SEEDED: &str = "---- MODULE Seeded ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet(\"config\").seed
Next == x' = x
Small == x /= \"0\"
====
";

/// `module` and its configuration in `folder`.
fn model(folder: &Path, name: &str, text: &str) -> std::io::Result<Revision> {
    let module = folder.join(format!("{name}.tla"));
    let config = folder.join(format!("{name}.cfg"));
    std::fs::write(&module, text)?;
    std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT Small\n")?;
    Ok(Revision::new(module, config))
}

#[test]
fn each_route_replays_core_counterexamples_in_its_profile() -> Checked {
    let folder = scratch("profiles")?;
    let drawn = model(&folder.0, "Drawn", DRAWN)?;
    let wide = model(&folder.0, "Wide", WIDE)?;

    // A route of a `--compat=tlc` request: the TLC profile, seed 0,
    // fingerprint 0.
    let tlc = core_trace(&drawn, true, 0)?;
    assert_eq!(
        symbolic::validate_trace(&drawn, &tlc, Replay::of(Profile::Tlc)),
        Ok(())
    );
    // The replay reports that seed to `TLCGet("config")`. Core does not
    // report a violation of a model that reads it, so the trace is Zero's.
    let zero = model(&folder.0, "Zero", ZERO)?;
    let seeded = model(&folder.0, "Seeded", SEEDED)?;
    let from_zero = core_trace(&zero, true, 0)?;
    assert_eq!(
        symbolic::validate_trace(&seeded, &from_zero, Replay::of(Profile::Tlc)),
        Ok(())
    );

    // Auto's Core counterexample: Core's profile and seed, in either profile.
    for profile in [Profile::Tlc, Profile::Default] {
        let seeded = core_trace(&drawn, profile == Profile::Tlc, 7)?;
        assert_eq!(
            symbolic::validate_trace(&drawn, &seeded, Replay::seeded(profile, 7, 0)),
            Ok(())
        );
    }

    // A route of a default-profile request: the default profile, no seed.
    let unbounded = core_trace(&wide, false, 0)?;
    assert_eq!(
        symbolic::validate_trace(&wide, &unbounded, Replay::of(Profile::Default)),
        Ok(())
    );

    // The profile is the route's: TLC's integers cannot replay that word.
    let rejected = symbolic::validate_trace(&wide, &unbounded, Replay::Tlc);
    assert!(rejected.is_err(), "{rejected:?}");

    // Not a trace at all.
    assert!(symbolic::validate_trace(&wide, &Json::Null, Replay::Default).is_err());
    Ok(())
}

#[test]
fn bound_checks_refuse_an_unvalidated_finding_and_respect_pre_cancel() -> Checked {
    let analysis = dive_api::dive_sema::analyze_source(
        "Flag.tla",
        "---- MODULE Flag ----\nVARIABLE on\nTypeInvariant == on \\in {\"no\", \"yes\"}\n\
         Init == on = \"no\"\nNext == on' = IF on = \"no\" THEN \"yes\" ELSE \"no\"\nSafe == on = \"no\"\n====\n",
        &dive_api::dive_sema::Options::default(),
    );
    let input = symbolic::export(
        &analysis,
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\n",
        symbolic::InputFormat::Safety,
        symbolic::Profile::Default,
    )?;
    let mut options = symbolic::CheckOptions::default();
    let (status, row) = symbolic::check_input(&input, &options);
    assert_eq!(status, symbolic::Status::Unsupported);
    assert_eq!(
        row.get("reason").and_then(Json::as_str),
        Some("in-memory counterexample validation requires the original sources")
    );
    assert!(row.get("trace").is_none());

    let mut invalid = input.clone();
    invalid.next = symbolic::ExprId(u32::MAX);
    let (status, row) = symbolic::check_input(&invalid, &options);
    assert_eq!(status, symbolic::Status::Unsupported);
    assert_eq!(
        row.get("reason").and_then(Json::as_str),
        Some("in-memory predicate does not belong to its IR")
    );

    let mut too_deep = input.clone();
    let layout = too_deep
        .ir
        .root_def("TypeInvariant")
        .ok_or("missing layout definition")?;
    let mut value = serde_json::Value::Null;
    for _ in 0..1001 {
        value = serde_json::Value::Array(vec![value]);
    }
    too_deep.overrides.insert(layout, value);
    let (status, row) = symbolic::check_input(&too_deep, &options);
    assert_eq!(status, symbolic::Status::Unsupported);
    assert_eq!(
        row.get("reason").and_then(Json::as_str),
        Some("JSON document nests deeper than 1000 levels")
    );

    options.budget.cancel = Some(std::sync::Arc::new(std::sync::atomic::AtomicBool::new(
        true,
    )));
    let (status, row) = symbolic::check_input(&input, &options);
    assert_eq!(status, symbolic::Status::Stopped);
    assert_eq!(
        row.get("reason").and_then(Json::as_str),
        Some("interrupted")
    );
    Ok(())
}

/// Register reads, writes, random draws and lazy output have distinct
/// requirements. Keep the actual reason available in each search mode.
#[test]
fn a_stateful_check_names_its_dependency() -> Checked {
    use symbolic::{CheckRequest, Outcome, PathReceipt, Status, Strategy};

    let folder = scratch("stateful-check")?;
    let module = folder.0.join("Stateful.tla");
    let config = folder.0.join("Stateful.cfg");
    std::fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let source = r"---- MODULE Stateful ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
TypeInvariant == x \in 0..1
Inv == CONDITION
====
";
    for (condition, reason) in [
        ("TLCSet(0, x)", "TLC!TLCSet (writes TLC's registers)"),
        ("TLCGet(0) = x", "TLC!TLCGet(0) (reads a register)"),
        (
            "TLCGet(x) = x",
            "TLC!TLCGet of a key computed while checking",
        ),
        (
            "RandomElement({x}) = x",
            "TLC!RandomElement (draws from the expanded state's random stream)",
        ),
        (
            r"LET F == [u \in {0} |-> PrintT(u+x)] IN F[0]",
            "side effects inside a function TLC evaluates lazily",
        ),
    ] {
        std::fs::write(&module, source.replace("CONDITION", condition))?;
        let expected = format!("Dive frontend: stateful operator: {reason}");
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            let request = CheckRequest::new(module.clone(), config.clone(), strategy);
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            assert_eq!(
                outcome,
                Outcome::Done(Status::Unsupported),
                "{condition}: {rows:?}"
            );
            let [row] = rows.as_slice() else {
                return Err(format!("{condition}: {rows:?}").into());
            };
            assert_eq!(
                row.get("reason").and_then(Json::as_str),
                Some(expected.as_str()),
                "{condition}: {row:?}"
            );
        }
    }
    Ok(())
}

/// A cfg with a negative integer (D-052): the default profile checks it and
/// replays the violation; the TLC profile refuses it, as TLC rejects it.
#[test]
fn negative_cfg_integers_follow_the_profile() -> Checked {
    let folder = scratch("negative")?;
    let module = folder.0.join("Negative.tla");
    let config = folder.0.join("Negative.cfg");
    std::fs::write(
        &module,
        "---- MODULE Negative ----\nEXTENDS Integers\nCONSTANT N\nVARIABLE x\n\
         Init == x = N\nNext == x' = x\nTypeOK == x \\in {N, 0}\nInv == x >= 0\n====\n",
    )?;
    std::fs::write(
        &config,
        "CONSTANT N = -1\nINIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n",
    )?;
    let mut rows = Vec::new();
    for compat_tlc in [false, true] {
        let mut request = symbolic::CheckRequest::new(
            module.clone(),
            config.clone(),
            symbolic::Strategy::symbolic_path(vec![2], None, symbolic::PathReceipt::default()),
        );
        request.type_invariant = Some("TypeOK".to_owned());
        request.compat_tlc = compat_tlc;
        symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    }
    let answers: Vec<_> = rows
        .iter()
        .map(|row| {
            (
                row.get("verdict").and_then(Json::as_str).map(str::to_owned),
                row.get("reason").and_then(Json::as_str).map(str::to_owned),
            )
        })
        .collect();
    assert_eq!(
        answers,
        [
            (Some("invariant-violation".to_owned()), None),
            (
                Some("unsupported".to_owned()),
                Some(
                    "Dive frontend: invalid configuration: expected `=` or `<-`, found `INIT`"
                        .to_owned()
                )
            ),
        ]
    );
    Ok(())
}

/// Keep the type prefix in the state, the comparison and the replay.
#[test]
fn typed_model_values_compare_within_one_family() -> Checked {
    use symbolic::{CheckRequest, Outcome, PathReceipt, Status, Strategy};

    let folder = scratch("typed-values")?;
    let module = folder.0.join("Typed.tla");
    let config = folder.0.join("Typed.cfg");
    std::fs::write(
        &config,
        "CONSTANTS P = {A_1,A_2} A = A_1 B = B_1 U = other\n\
         INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let source = r"---- MODULE Typed ----
CONSTANTS P, A, B, U
VARIABLE x
TypeInvariant == x \in P
Init == x = A
Next == \E s \in P: x' = s
Inv == CONDITION
====
";
    for (condition, expected) in [
        (r"x # U /\ x \in P", Status::Success),
        (r"x \notin {} /\ x \in (P \cup {U})", Status::Success),
        ("x = A", Status::Violation),
        ("x # B", Status::Unsupported),
        (r"x \notin {1}", Status::Unsupported),
        (r"x \notin [a : {}]", Status::Unsupported),
        (r"x \notin ({} \X {1})", Status::Unsupported),
    ] {
        std::fs::write(&module, source.replace("CONDITION", condition))?;
        for profile in [false, true] {
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
            ] {
                let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
                let mut request = CheckRequest::new(module.clone(), config.clone(), strategy);
                request.compat_tlc = profile;
                let mut rows = Vec::new();
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                let row = rows.pop().ok_or("no row")?;
                assert_eq!(outcome, Outcome::Done(expected), "{condition}: {row:?}");
                if expected == Status::Violation {
                    assert_eq!(row.get("depth"), Some(&Json::from(2_u64)));
                    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                } else if expected == Status::Unsupported {
                    assert_eq!(
                        row.get("reason").and_then(Json::as_str),
                        Some(if profile && condition.contains(r"\X") {
                            "Cartesian product membership of a non-tuple"
                        } else if condition.contains("{}") {
                            "typed model membership without a known element type"
                        } else {
                            "typed model value compared outside its type"
                        }),
                        "{row:?}"
                    );
                } else if !bounded {
                    for (key, value) in [("generated", 5_u64), ("distinct", 2), ("depth", 2)] {
                        assert_eq!(row.get(key), Some(&Json::from(value)), "{row:?}");
                    }
                }
            }
        }
    }
    let hidden = source.replace("CONDITION", "TRUE").replace(
        "Init == x = A",
        r"Init == x = A /\ x \notin (({} \X {1}) \cap {x})",
    );
    std::fs::write(&module, hidden)?;
    let request = CheckRequest::new(module, config, Strategy::Symbolic);
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    assert_eq!(outcome, Outcome::Done(Status::Unsupported), "{rows:?}");
    assert_eq!(
        rows.first()
            .and_then(|row| row.get("reason"))
            .and_then(Json::as_str),
        Some("typed model membership without a known element type"),
        "{rows:?}"
    );
    Ok(())
}

/// The mixed tuple literal in the pinned literal-set-history corpus.
/// Comparing stops on a match, but evaluating the elements does not.
#[test]
fn typed_literal_checks_construction_before_testing_the_prefix() -> Checked {
    use symbolic::{CheckRequest, Outcome, PathReceipt, Status, Strategy};

    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../conformance/corpus/literal-set-history-primary/specifications/TypedHoleUncovered",
    );
    let source = std::fs::read_to_string(dir.join("TypedHoleUncovered.tla"))?;
    let cfg = dir.join("TypedHoleUncovered.cfg");
    let folder = scratch("mixed-model")?;
    let module = folder.0.join("TypedHoleUncovered.tla");
    for (from, to, expected) in [
        ("", "", Status::Success),
        (r"\in", r"\notin", Status::Violation),
        ("<<1>>", r"<<1 \div (x-x)>>", Status::Violation),
        ("<<A_x>>, <<1>>", "<<1>>, <<A_x>>", Status::Unsupported),
    ] {
        std::fs::write(&module, source.replace(from, to))?;
        for profile in [false, true] {
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
            ] {
                let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
                let compiled = matches!(strategy, Strategy::Compiled { .. });
                let mut request = CheckRequest::new(module.clone(), cfg.clone(), strategy);
                request.compat_tlc = profile;
                let mut rows = Vec::new();
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                let row = rows.pop().ok_or("no row")?;
                assert_eq!(outcome, Outcome::Done(expected), "{to}: {row:?}");
                if expected == Status::Success && !bounded {
                    for key in ["generated", "distinct", "depth"] {
                        assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
                    }
                }
                if expected == Status::Violation {
                    assert_eq!(row.get("depth"), Some(&Json::from(2_u64)), "{row:?}");
                    assert_eq!(
                        row.get("trace_validated"),
                        Some(&Json::Bool(true)),
                        "{row:?}"
                    );
                }
                if to.contains("div") {
                    crate::symbolic_golden::evaluation(expected, &row, 76, true);
                    assert_eq!(row.get("tlc_code"), Some(&Json::from(2111_u64)));
                    let reason = if compiled {
                        "compiled search with a partial operator that can fail: division by zero"
                    } else {
                        "division by zero"
                    };
                    assert_eq!(row.get("reason").and_then(Json::as_str), Some(reason));
                } else if expected == Status::Unsupported && bounded {
                    assert_eq!(
                        row.get("reason").and_then(Json::as_str),
                        Some("typed model value compared outside its type"),
                        "{row:?}"
                    );
                }
            }
        }
    }
    Ok(())
}
