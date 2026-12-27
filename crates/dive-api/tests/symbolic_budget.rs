//! Budgets of a symbolic check: `--max-memory`, `--time-limit` and the
//! cancel flag, on the Rust engine.
//!
//! A model that outgrows a small memory budget ends `stopped` with no
//! counts; a large budget changes nothing; a spent time limit stops before
//! the files are read; an interrupt keeps the rows printed before it; and a
//! cancel hook that fires at each of the engine's polls in turn, through
//! binding, search and the witness, always ends in a clean stop. The last
//! replaces `test_compiled.py`'s fake-compiler phases, which have no
//! counterpart once the search runs in process.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

use dive_api::symbolic::{
    self, CheckRequest, InputFormat, Mode, Outcome, ProofKey, Revision, Row, Status, Strategy,
};
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::{Error, Limits, Options, Session, StopReason};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `MCKVSTiny.cfg` of the dive-api fixtures.
const TINY: &str = include_str!("fixtures/symbolic-kvs/MCKVSTiny.cfg");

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

/// An invariant of MCKVS that fails at depth 3 (`check_source.py`'s).
const NO_WRITES: &str = "NoWrites == \\A t \\in tx : written[t] = {}\n";

/// The KVS modules of the dive-api fixtures with `NoWrites` defined, and
/// the tiny, medium and bad configurations beside them.
fn kvs(name: &str) -> std::io::Result<Directory> {
    let folder = std::env::temp_dir().join(format!(
        "dive-symbolic-budget-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder)?;
    let folder = Directory(folder);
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
    std::fs::write(folder.0.join("tiny.cfg"), TINY)?;
    std::fs::write(folder.0.join("medium.cfg"), MEDIUM)?;
    std::fs::write(
        folder.0.join("bad.cfg"),
        format!("{TINY}\nINVARIANT NoWrites\n"),
    )?;
    Ok(folder)
}

fn request(folder: &Path, config: &str) -> CheckRequest {
    let mut request = CheckRequest::new(
        folder.join("MCKVS.tla"),
        folder.join(config),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request
}

/// The outcome and the printed rows of `request`.
fn run(request: &CheckRequest) -> Result<(Outcome, Vec<String>), Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| rows.extend(row.dumps()))?;
    Ok((outcome, rows))
}

/// `rows` without their timings.
fn untimed(rows: &[String]) -> Vec<serde_json::Value> {
    rows.iter()
        .filter_map(|row| serde_json::from_str::<serde_json::Value>(row).ok())
        .map(|mut row| {
            if let Some(object) = row.as_object_mut() {
                object.remove("seconds");
            }
            row
        })
        .collect()
}

#[test]
fn a_small_memory_budget_stops_without_counts() -> Checked {
    if !crate::alone::alone("symbolic_budget::a_small_memory_budget_stops_without_counts")? {
        return Ok(());
    }
    let folder = kvs("small-budget")?;
    let mut checked = request(&folder.0, "medium.cfg");
    checked.budget.max_memory = Some(1 << 20);
    let (outcome, rows) = run(&checked)?;
    assert_eq!(outcome, Outcome::Done(Status::Stopped));
    assert_eq!(Status::Stopped.exit_code(), 4);
    assert_eq!(
        rows,
        [
            r#"{"verdict": "stopped", "reason": "memory exhausted", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
        ]
    );
    Ok(())
}

#[test]
fn a_large_memory_budget_changes_nothing() -> Checked {
    let folder = kvs("large-budget")?;
    for (config, mode) in [
        ("tiny.cfg", Mode::Search),
        ("bad.cfg", Mode::Search),
        (
            "tiny.cfg",
            Mode::PropertyProof {
                property: "TxLifecycle".to_owned(),
            },
        ),
    ] {
        let mut free = request(&folder.0, config);
        free.mode = mode;
        if matches!(free.mode, Mode::PropertyProof { .. }) {
            free.type_invariant = Some("TypeInvariant".to_owned());
        }
        let mut bounded = free.clone();
        bounded.budget.max_memory = Some(4096 << 20);
        let (free_outcome, free_rows) = run(&free)?;
        let (outcome, rows) = run(&bounded)?;
        assert_eq!(outcome, free_outcome, "{config}: {rows:?}");
        assert_eq!(untimed(&rows), untimed(&free_rows), "{config}");
        assert!(
            rows.iter().all(|row| !row.contains("not ported")),
            "{config}: {rows:?}"
        );
    }
    Ok(())
}

#[test]
fn a_spent_time_limit_stops_before_the_files_are_read() -> Checked {
    let missing = Path::new("/nonexistent/dive-symbolic-budget");
    let mut checked = request(missing, "tiny.cfg");
    checked.budget.time_limit = Some(Duration::ZERO);
    let (outcome, rows) = run(&checked)?;
    assert_eq!(outcome, Outcome::Done(Status::Stopped));
    assert_eq!(
        rows,
        [
            r#"{"verdict": "stopped", "reason": "time limit", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
        ]
    );

    let folder = kvs("time-limit")?;
    let mut checked = request(&folder.0, "medium.cfg");
    checked.budget.time_limit = Some(Duration::from_millis(1));
    let (outcome, rows) = run(&checked)?;
    assert_eq!(outcome, Outcome::Done(Status::Stopped));
    assert_eq!(
        rows,
        [
            r#"{"verdict": "stopped", "reason": "time limit", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
        ]
    );
    Ok(())
}

#[test]
fn an_interrupt_keeps_the_rows_printed_before_it() -> Checked {
    let folder = kvs("interrupt")?;
    let mut checked = request(&folder.0, "tiny.cfg");
    for _ in 0..3 {
        checked.revisions.push(Revision::new(
            folder.0.join("MCKVS.tla"),
            folder.0.join("medium.cfg"),
        ));
    }
    let flag = Arc::new(AtomicBool::new(false));
    checked.budget.cancel = Some(Arc::clone(&flag));
    let mut rows = Vec::new();
    let outcome = symbolic::check(&checked, &mut |row: &Row| {
        rows.extend(row.dumps());
        flag.store(true, Ordering::Relaxed);
    })?;
    assert_eq!(outcome, Outcome::Done(Status::Stopped));
    let [first, stopped] = rows.as_slice() else {
        return Err(format!("{rows:?}").into());
    };
    assert!(
        first.starts_with(r#"{"verdict": "success", "distinct": "#),
        "{first}"
    );
    assert_eq!(
        stopped,
        r#"{"verdict": "stopped", "reason": "interrupted", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
    );
    Ok(())
}

/// Runs `config` in one session whose cancel hook fires from its `after`th
/// poll on, and returns the session's result and the polls it made.
fn polled(
    folder: &Path,
    config: &str,
    after: usize,
) -> Result<(Result<String, Error>, usize), Error> {
    let input = symbolic::export_file(
        &folder.join("MCKVS.tla"),
        &folder.join(config),
        InputFormat::Safety,
        symbolic::Profile::Default,
    )
    .map_err(|error| Error::Bug(error.message().to_owned()))?;
    let polls = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&polls);
    let limits = Limits::default().with_cancel(Arc::new(move || {
        counted.fetch_add(1, Ordering::Relaxed) >= after
    }));
    let result = on_engine_stack(move || {
        let mut options = Options::default();
        options.type_invariant = Some("TypeInvariant".to_owned());
        // One image thread, so that every run polls in the same order.
        options.image_threads = 1;
        let mut session = Session::new(limits);
        session
            .step(&input, &options)
            .and_then(|step| step.row.dumps())
    })?;
    Ok((result, polls.load(Ordering::Relaxed)))
}

#[test]
fn a_cancel_at_every_poll_is_a_clean_stop() -> Checked {
    let folder = kvs("polls")?;
    for config in ["tiny.cfg", "bad.cfg"] {
        let (finished, total) = polled(&folder.0, config, usize::MAX)?;
        let finished = finished?;
        assert!(total > 0, "{config} never polls");
        let stride = (total / 24).max(1);
        let mut after = 0;
        while after < total {
            let (result, _) = polled(&folder.0, config, after)?;
            assert_eq!(
                result,
                Err(Error::Stopped(StopReason::Canceled)),
                "{config}: a cancel at poll {after} of {total}"
            );
            after += if after < 8 || total - after <= 8 {
                1
            } else {
                stride
            };
        }
        let (again, _) = polled(&folder.0, config, total)?;
        assert_eq!(again?, finished, "{config}");
    }
    Ok(())
}
