//! An `Init` with more initial states than the engine enumerates (#1643).
//!
//! A conjunction of one `v \in S` or `v = e` per variable is built as a
//! predicate over the layout once its product passes the enumeration cap,
//! with the generated count TLC gives it: the product of the set sizes.
//! The symbolic routes then agree with Core on verdict, counts and depth
//! in both profiles. In other shapes the walk of `Init` leaves each choice
//! unexpanded. What it has to list draws on a budget, and the compiled
//! search lists the states its memory limit has room for.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-init-predicate-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// Four counters over `0..19`, a tag `s` and a step counter `k`, with
/// `init` as the initial predicate: 20^4 * 3 = 480,000 initial states for a
/// full product.
fn module(init: &str) -> String {
    format!(
        "---- MODULE Grid ----
EXTENDS Naturals
VARIABLES a, b, c, d, s, k
V == 0..19
Tags == {{\"x\", \"y\", \"z\"}}
TypeOK == /\\ a \\in V /\\ b \\in V /\\ c \\in V /\\ d \\in V
          /\\ s \\in Tags /\\ k \\in 0..2
Counters == a \\in V /\\ b \\in V /\\ c \\in V
Init == {init}
Next == \\/ /\\ k < 2
           /\\ k' = (k + 1) % 3
           /\\ a' = (a + 1) % 20
           /\\ UNCHANGED <<b, c, d, s>>
        \\/ /\\ k = 2
           /\\ s' = \"x\"
           /\\ UNCHANGED <<a, b, c, d, k>>
Late == k < 2 \\/ a # 7 \\/ b # 3
Early == ~(a = 4 /\\ b = 5 /\\ c = 6 /\\ d = 7 /\\ s = \"y\")
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

/// Product shapes over the cap: plain, through definitions and nested
/// conjunctions, with `=` conjuncts, and in another variable order.
const PRODUCTS: &[&str] = &[
    "a \\in V /\\ b \\in V /\\ c \\in V /\\ d \\in V /\\ s \\in Tags /\\ k = 0",
    "/\\ Counters
        /\\ (d \\in 0..19 /\\ s \\in {\"y\", \"z\"})
        /\\ k = 0",
    "k = 0 /\\ s = \"z\" /\\ d \\in V /\\ c \\in V /\\ b \\in V /\\ a \\in V",
    "a \\in V /\\ b \\in V /\\ c \\in V /\\ d \\in 1..10 /\\ s \\in Tags /\\ k \\in {0}",
];

/// Other shapes over the cap. The walk leaves their choices unexpanded.
const OPEN: &[&str] = &[
    "a \\in V /\\ b \\in V /\\ c \\in V /\\ d \\in V /\\ s \\in Tags /\\ k = 0 /\\ a # b",
    "\\E m \\in V : a = m /\\ b \\in V /\\ c \\in V /\\ d \\in V /\\ s \\in Tags /\\ k = 0",
    "a \\in V /\\ b \\in V /\\ c \\in V /\\ d \\in V /\\ (s = \"x\" \\/ s = \"y\") /\\ k = 0",
    "a \\in V /\\ b \\in V /\\ c \\in V /\\ d \\in V /\\ s \\in Tags /\\ k = 0 /\\ a \\in V",
];

fn write(dir: &Path, source: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Grid.tla"), source)?;
    std::fs::write(dir.join("Grid.cfg"), config)
}

fn symbolic(
    dir: &Path,
    strategy: Strategy,
    compat_tlc: bool,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("Grid.tla"), dir.join("Grid.cfg"), strategy);
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    request.compat_tlc = compat_tlc;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's report on the same files, at one worker.
fn core(dir: &Path, compat_tlc: bool) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("Grid.tla"),
        config: Some(dir.join("Grid.cfg")),
        workers: Some(1),
        compat_tlc,
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

#[test]
fn large_product_inits_agree_with_core() -> Checked {
    let dir = folder("products")?;
    for init in PRODUCTS {
        write(&dir.0, &module(init), CONFIG)?;
        for compat_tlc in [false, true] {
            let core = core(&dir.0, compat_tlc)?;
            assert_eq!(core["verdict"], "success", "{init}: {core}");
            let (status, row) = symbolic(&dir.0, Strategy::Symbolic, compat_tlc)?;
            assert_eq!(status, Status::Success, "{init}: {row:?}");
            for key in ["distinct", "generated", "depth"] {
                assert_eq!(
                    field(&row, key)?,
                    &number(&core, key)?,
                    "{init} ({compat_tlc}): {key}"
                );
            }
        }
    }
    Ok(())
}

/// A violation in an initial state and one two steps later, each replayed
/// independently at Core's depth.
#[test]
fn large_product_violations_replay_at_cores_depth() -> Checked {
    let dir = folder("violations")?;
    for invariant in ["Early", "Late"] {
        let config = format!("{CONFIG}INVARIANT {invariant}\n");
        write(&dir.0, &module(PRODUCTS[0]), &config)?;
        for compat_tlc in [false, true] {
            let core = core(&dir.0, compat_tlc)?;
            assert_eq!(core["verdict"], "invariant-violation", "{core}");
            let (status, row) = symbolic(&dir.0, Strategy::Symbolic, compat_tlc)?;
            assert_eq!(status, Status::Violation, "{invariant}: {row:?}");
            assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
            assert_eq!(
                field(&row, "depth")?,
                &number(&core, "depth")?,
                "{invariant}"
            );
            assert_eq!(
                field(&row, "ending")?.get("name"),
                Some(&Json::from(invariant))
            );
        }
    }
    Ok(())
}

/// The bounded-path route reads the same `Init`, also without a layout
/// invariant, and its word replays independently.
#[test]
fn symbolic_paths_start_from_a_large_product_init() -> Checked {
    let dir = folder("paths")?;
    let config = format!("{CONFIG}INVARIANT Late\n");
    write(&dir.0, &module(PRODUCTS[0]), &config)?;
    for type_invariant in [Some("TypeOK"), None] {
        let mut request = CheckRequest::new(
            dir.0.join("Grid.tla"),
            dir.0.join("Grid.cfg"),
            Strategy::symbolic_path(vec![1, 3], None, PathReceipt::default()),
        );
        request.proof_key = ProofKey::None;
        request.type_invariant = type_invariant.map(str::to_owned);
        request.trace = Some(dir.0.join("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
        let row = rows.pop().ok_or("no row")?;
        assert_eq!(row.get("path_depth"), Some(&Json::from(2_i64)), "{row:?}");
        let text = std::fs::read_to_string(dir.0.join("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(dir.0.join("Grid.tla"), dir.0.join("Grid.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Tlc)?;
    }
    Ok(())
}

/// Each strategy's verdict and counts on the model are Core's.
fn agrees_with_core(dir: &Path, strategies: &[Strategy], about: &str) -> Checked {
    let core = core(dir, false)?;
    assert_eq!(core["verdict"], "success", "{about}: {core}");
    for strategy in strategies {
        let (status, row) = symbolic(dir, strategy.clone(), false)?;
        assert_eq!(status, Status::Success, "{about}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            let value = row
                .get(key)
                .or_else(|| row.get("statistics").and_then(|s| s.get(key)));
            assert_eq!(
                value,
                Some(&number(&core, key)?),
                "{about}: {key} in {row:?}"
            );
        }
    }
    Ok(())
}

/// The compiled search lists the initial states, here 480,000.
#[test]
fn compiled_and_auto_agree_with_core() -> Checked {
    let dir = folder("compiled")?;
    write(&dir.0, &module(PRODUCTS[0]), CONFIG)?;
    agrees_with_core(
        &dir.0,
        &[
            Strategy::compiled(1),
            Strategy::compiled(4),
            Strategy::auto(1),
        ],
        "product",
    )
}

#[test]
fn other_large_init_shapes_agree_with_core() -> Checked {
    let dir = folder("open")?;
    for init in OPEN {
        write(&dir.0, &module(init), CONFIG)?;
        agrees_with_core(&dir.0, &[Strategy::Symbolic, Strategy::compiled(1)], init)?;
    }
    Ok(())
}

/// A violation in one of the initial states behind a test that follows the
/// choices.
#[test]
fn a_violation_behind_a_late_test_is_found() -> Checked {
    let dir = folder("late-test")?;
    let config = format!("{CONFIG}INVARIANT Early\n");
    write(&dir.0, &module(OPEN[0]), &config)?;
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = symbolic(&dir.0, strategy, false)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
        assert_eq!(field(&row, "depth")?, &Json::from(1_u64));
    }
    Ok(())
}

/// Values computed from a quantifier's names are listed one by one. Each
/// past the free ones has its cost.
#[test]
fn listed_witnesses_share_the_budget_for_larger_values() -> Checked {
    let dir = folder("listed")?;
    let init = |last: u32| {
        module(&format!(
            r#"\E i, j \in 0..{last} : a = (i + j) % 20 /\ b = 0 /\ c = 0 /\ d = 0 /\ s = "x" /\ k = 0"#
        ))
    };
    let strategies = [Strategy::Symbolic, Strategy::compiled(1)];
    write(&dir.0, &init(349), CONFIG)?;
    agrees_with_core(&dir.0, &strategies, "122,500 witnesses")?;
    write(&dir.0, &init(1999), CONFIG)?;
    for strategy in strategies {
        let (status, row) = symbolic(&dir.0, strategy, false)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        let reason = field(&row, "reason")?.as_str().unwrap_or_default();
        assert!(
            reason.ends_with("and the budget for larger values"),
            "{row:?}"
        );
    }
    Ok(())
}

/// The compiled search counts the initial states before it lists them, and
/// stops at the memory limit, which a larger one may pass.
#[test]
fn more_initial_states_than_memory_holds_stop_compiled() -> Checked {
    let dir = folder("memory")?;
    let source = module(PRODUCTS[0]);
    write(&dir.0, &source, CONFIG)?;
    let mut request = CheckRequest::new(
        dir.0.join("Grid.tla"),
        dir.0.join("Grid.cfg"),
        Strategy::compiled(1),
    );
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    // A quarter of its half holds fewer than 480,000 rows.
    request.budget.max_memory = Some(24 << 20);
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()));
    let said = format!("{outcome:?} {rows:?}");
    assert!(
        said.contains("the compiled search lists the initial states, and 480000 of them"),
        "{said}"
    );
    assert!(!matches!(outcome, Ok(Outcome::Done(Status::Success))));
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

/// An empty Init admits no states even without a constraint. If a second
/// disjunct still binds x, its initial state must be checked.
#[test]
fn empty_init_and_a_surviving_initial_disjunct() -> Checked {
    let dir = folder("empty")?;
    let source = r"---- MODULE Grid ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..2
Init == PRED
Next == UNCHANGED x
Bad == x # 1
====";
    let config = format!("{CONFIG}INVARIANT Bad\n");
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![0, 2], Some(1), PathReceipt::default()),
    ] {
        for init in [r"x = 0 /\ x = 1", r"x \in {}", r"\E i \in {} : x = i"] {
            write(&dir.0, &source.replace("PRED", init), &config)?;
            let (status, row) = symbolic(&dir.0, strategy.clone(), false)?;
            assert_eq!(status, Status::Success, "{init}: {row:?}");
            for key in ["generated", "distinct", "depth"] {
                assert_eq!(row.get(key), Some(&Json::from(0_u64)), "{init}: {row:?}");
            }
        }
        write(
            &dir.0,
            &source.replace("PRED", r"(x=0 /\ x=1) \/ x=1"),
            &config,
        )?;
        let (status, row) = symbolic(&dir.0, strategy.clone(), false)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::from(true)),
            "{row:?}"
        );
        write(
            &dir.0,
            &source.replace("PRED", r"x=1 \div 0 /\ x=1"),
            &config,
        )?;
        let (status, row) = symbolic(&dir.0, strategy, false)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(
            row.get("reason"),
            Some(&Json::from("division by zero")),
            "{row:?}"
        );
    }
    Ok(())
}

/// An empty frontier contributes no layer. A nonempty frontier that the
/// constraint rejects still contributes its one initial layer.
#[test]
fn an_empty_predicate_differs_from_an_excluded_state() -> Checked {
    let dir = folder("excluded")?;
    let source = r"---- MODULE Grid ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..1
Init == PRED
Next == UNCHANGED x
Exclude == x=2
====";
    for (init, expected) in [(r"x=0 /\ x=1", 0_u64), ("x=0", 1)] {
        write(
            &dir.0,
            &source.replace("PRED", init),
            &format!("{CONFIG}CONSTRAINT Exclude\n"),
        )?;
        for ordered in [true, false] {
            let mut request = CheckRequest::new(
                dir.0.join("Grid.tla"),
                dir.0.join("Grid.cfg"),
                Strategy::Symbolic,
            );
            request.proof_key = ProofKey::None;
            request.type_invariant = Some("TypeOK".to_owned());
            request.ablation.order_by_path = ordered;
            request.ablation.single_partition = !ordered;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            assert!(
                matches!(outcome, Outcome::Done(Status::Success)),
                "{outcome:?}: {rows:?}"
            );
            let [row] = rows.as_slice() else {
                return Err(format!("expected one result, got {rows:?}").into());
            };
            for (key, count) in [
                ("distinct", 0),
                ("generated", expected),
                ("depth", expected),
            ] {
                assert_eq!(row.get(key), Some(&Json::from(count)), "{init}: {row:?}");
            }
        }
    }
    Ok(())
}

/// `--refine-domains` counts layers as the plain search does: none for an
/// empty Init, one where the constraint excludes every initial state. The
/// counts are pinned TLC's.
#[test]
fn refined_domains_report_the_depth_of_an_empty_init() -> Checked {
    let dir = folder("refined-empty")?;
    for (init, constraint, generated, distinct, depth) in [
        (r"x \in 0..2 /\ x > 5", "", 0_u64, 0_u64, 0_u64),
        (r"x = 0 /\ x = 1", "CONSTRAINT Exclude\n", 0, 0, 0),
        ("x = 0", "CONSTRAINT Exclude\n", 1, 0, 1),
        ("x = 0", "", 2, 1, 1),
    ] {
        write(
            &dir.0,
            &format!(
                r"---- MODULE Grid ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..2
Init == {init}
Next == x' = x
Exclude == x = 7
===="
            ),
            &format!("{CONFIG}{constraint}"),
        )?;
        let mut request = CheckRequest::new(
            dir.0.join("Grid.tla"),
            dir.0.join("Grid.cfg"),
            Strategy::Symbolic,
        );
        request.proof_key = ProofKey::None;
        request.refine_domains = true;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        assert!(
            matches!(outcome, Outcome::Done(Status::Success)),
            "{init}: {rows:?}"
        );
        let row = rows.last().ok_or("no row")?;
        for (key, expected) in [
            ("generated", generated),
            ("distinct", distinct),
            ("depth", depth),
        ] {
            assert_eq!(
                row.get(key),
                Some(&Json::from(expected)),
                "{init} {constraint}: {row:?}"
            );
        }
    }
    Ok(())
}
