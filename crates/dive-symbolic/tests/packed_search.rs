//! Packed search and witness.
//!
//! `fixtures/packed-search.json` (a frozen record; its generator was removed with the Python engine)
//! holds what the compiled worker of the Python engine reports for small
//! models: `packed_codegen.py` fills `packed_worker.rs.in`, rustc 1.99.0
//! compiles it with `compiled.py`'s flags, and the binary runs at 1 and 8
//! workers and in witness mode. These tests bind and lower the same models
//! (as `tests/packed_lower.rs` does), run [`search`] and [`witness`] in
//! process and compare the worker's JSON, exit status and error text.
//!
//! The models are `test_compiled.py`'s (Receipts at (1, 8, 33, 4, 0),
//! `WideReceipts` at (1, 4, 17, 4, 0), and their findings), two with layers
//! above 4096 rows so that the 8-worker search runs threads, on 32 and on
//! 64 bits, and a `WideReceipts` whose lane rank of `{"red"}` is removed in
//! both engines: the orbit-rank-missing error of the search and of the
//! witness pass.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use dive_ir::{ExprId, Ir};
use dive_symbolic::bdd::Manager;
use dive_symbolic::input::{Constant, InputFormat, NamedExpr, SymbolicInput, Symmetry};
use dive_symbolic::model::{Bound, Cx};
use dive_symbolic::packed::lower;
use dive_symbolic::packed::program::{INVALID, Program};
use dive_symbolic::packed::rank::RANK_MISSING;
use dive_symbolic::packed::search::{
    BITSET_EXHAUSTED, Counts, Failed, MEMORY_EXHAUSTED, Outcome as Found, Violation, search,
};
use dive_symbolic::packed::witness::{NOT_REPRODUCED, witness};
use dive_symbolic::{Error, Limits, Status};
use serde_json::{Value, json};

type Outcome<T> = Result<T, String>;

const FIXTURE: &str = include_str!("fixtures/packed-search.json");

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error}")
}

// Building the exporter's document from the fixture's model data, as
// tests/packed_lower.rs does.

fn lower_source(source: &str) -> Outcome<Arc<Ir>> {
    let module = source
        .split_whitespace()
        .nth(2)
        .ok_or("a module without a name")?;
    let analysis = dive_sema::analyze_source(
        &format!("{module}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    Ok(Arc::new(
        dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?,
    ))
}

fn body(ir: &Ir, name: &str) -> Outcome<ExprId> {
    ir.root_def(name)
        .map(|def| ir.def(def).body)
        .ok_or_else(|| format!("no {name}"))
}

fn strings(value: &Value) -> Outcome<Vec<String>> {
    value
        .as_array()
        .ok_or("not a list")?
        .iter()
        .map(|item| {
            item.as_str()
                .map(str::to_owned)
                .ok_or_else(|| "not a string".to_owned())
        })
        .collect()
}

/// Every permutation of `0..size`.
fn permutations(size: usize) -> Vec<Vec<usize>> {
    if size == 0 {
        return vec![Vec::new()];
    }
    let mut all = Vec::new();
    for rest in permutations(size - 1) {
        for at in 0..size {
            let mut map = rest.clone();
            map.insert(at, size - 1);
            all.push(map);
        }
    }
    all.sort();
    all
}

/// The document the exporter writes for a fixture model: its module and
/// the configuration the generator wrote from the same data.
fn document(model: &Value) -> Outcome<SymbolicInput> {
    let ir = lower_source(model["module"].as_str().ok_or("no module")?)?;
    let mut constants = Vec::new();
    let mut atoms = Vec::new();
    for (index, constant) in model["constants"]
        .as_array()
        .ok_or("no constants")?
        .iter()
        .enumerate()
    {
        let value = &constant[1];
        let literal = if let Some(name) = value.as_str() {
            json!({ "model": name })
        } else {
            let names = strings(value)?;
            if index == 0 {
                atoms.clone_from(&names);
            }
            json!({ "set": names.iter().map(|name| json!({ "model": name })).collect::<Vec<_>>() })
        };
        constants.push(Constant::Value(literal));
    }
    let named = |key: &str| -> Outcome<Vec<NamedExpr>> {
        strings(&model[key])?
            .into_iter()
            .map(|name| {
                Ok(NamedExpr {
                    expr: body(&ir, &name)?,
                    name,
                })
            })
            .collect()
    };
    let symmetry = model["symmetry"].as_str().map(|_| Symmetry {
        maps: permutations(atoms.len()),
        atoms: atoms.clone(),
    });
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: model["check_deadlock"]
            .as_bool()
            .ok_or("no check_deadlock")?,
        constants,
        action_constraints: Vec::new(),
        constraints: named("constraints")?
            .into_iter()
            .map(|named| named.expr)
            .collect(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: named("invariants")?,
        next: body(&ir, model["next"].as_str().ok_or("no next")?)?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry,
        ir,
    })
}

/// Binds a fixture model: the bound model or the refusal text, or a harness
/// error.
fn bind(manager: &mut Manager, model: &Value) -> Outcome<Result<Bound, String>> {
    let doc = document(model)?;
    let invariant = model["type_invariant"].as_str();
    Ok(lower::bind(manager, &doc, invariant, &Limits::default()).map_err(text))
}

fn lower_bound(manager: &mut Manager, bound: &mut Bound) -> Result<Program, Error> {
    let limits = Limits::default();
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(&ir, manager, &mut bound.model, &*bound.dialect, &limits);
    lower::lower(&mut cx)
}

/// Binds and lowers a fixture model: the program, or the refusal text.
fn program(manager: &mut Manager, model: &Value) -> Outcome<Result<Program, String>> {
    let mut bound = match bind(manager, model)? {
        Ok(bound) => bound,
        Err(reason) => return Ok(Err(reason)),
    };
    Ok(lower_bound(manager, &mut bound).map_err(text))
}

// The fixture.

fn models() -> Outcome<Vec<Value>> {
    let file: Value = serde_json::from_str(FIXTURE).map_err(|e| e.to_string())?;
    assert_eq!(file["toolchain"], "1.99.0");
    Ok(file["models"].as_array().ok_or("no models")?.clone())
}

fn fixture_model(id: &str) -> Outcome<Value> {
    models()?
        .into_iter()
        .find(|model| model["id"] == id)
        .ok_or_else(|| format!("no fixture model {id}"))
}

/// The program of a fixture model, with its `tamper` applied: the rank
/// table entry of that word removed, as the generator removed it
/// from the emitted source.
fn fixture_program(model: &Value) -> Outcome<Program> {
    let id = model["id"].as_str().ok_or("no id")?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let mut program = program(&mut manager, model)?.map_err(|reason| format!("{id}: {reason}"))?;
    if let Some(tamper) = model.get("tamper") {
        let ranks = program
            .ranks
            .as_mut()
            .ok_or("tampered program without ranks")?;
        let table = match tamper["table"].as_str() {
            Some("lane") => &mut ranks.lane,
            Some("fixed") => &mut ranks.fixed,
            _ => return Err(format!("{id}: unknown tamper table")),
        };
        let word = tamper["word"].as_u64().ok_or("no tamper word")?;
        let entry = usize::try_from(word)
            .ok()
            .and_then(|word| table.get_mut(word))
            .ok_or("tamper word outside the table")?;
        assert_eq!(*entry, 1, "{id}: the tampered entry has rank 1");
        *entry = INVALID;
    }
    Ok(program)
}

/// The worker's text for an error: compiled.py's `RuntimeError` of its
/// standard error without `Error: `.
fn runtime_error(run: &Value) -> Outcome<String> {
    let stderr = run["stderr"].as_str().ok_or("no stderr")?;
    let message = stderr
        .strip_prefix("Error: ")
        .ok_or("stderr without Error:")?;
    Ok(format!("RuntimeError: {message}"))
}

fn arg(run: &Value, index: usize) -> Outcome<u64> {
    run["args"][index]
        .as_str()
        .and_then(|text| text.parse().ok())
        .ok_or_else(|| format!("argument {index} of {run}"))
}

fn as_json(found: &Found) -> Outcome<Value> {
    let text = found.row().dumps().map_err(text)?;
    serde_json::from_str(&text).map_err(|e| e.to_string())
}

#[test]
fn searches_report_what_the_compiled_worker_reports() -> Outcome<()> {
    let models = models()?;
    assert_eq!(models.len(), 18);
    for model in &models {
        let id = model["id"].as_str().ok_or("no id")?;
        let program = fixture_program(model)?;
        for run in model["search"].as_array().ok_or("no search")? {
            let workers = u8::try_from(arg(run, 0)?).map_err(|e| e.to_string())?;
            let found = search(&program, workers, &Limits::default());
            match (run["status"].as_u64(), found) {
                (Some(0 | 5), Ok(found)) => {
                    assert_eq!(as_json(&found)?, run["stdout"], "{id} at {workers}");
                    assert_eq!(
                        matches!(found, Found::Success(_)),
                        run["status"] == 0,
                        "{id} at {workers}"
                    );
                }
                (Some(6), Err(error)) => {
                    assert_eq!(error.status(), Status::Error, "{id}");
                    assert_eq!(error.to_string(), runtime_error(run)?, "{id} at {workers}");
                }
                (status, found) => {
                    return Err(format!(
                        "{id} at {workers}: worker {status:?}, Rust {found:?}"
                    ));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn witnesses_are_the_compiled_workers_rows() -> Outcome<()> {
    let mut checked = 0;
    for model in &models()? {
        let id = model["id"].as_str().ok_or("no id")?;
        let program = fixture_program(model)?;
        for run in model["witness"].as_array().ok_or("no witness")? {
            let depth = usize::try_from(arg(run, 1)?).map_err(|e| e.to_string())?;
            let property = usize::try_from(arg(run, 2)?).map_err(|e| e.to_string())?;
            let rows = witness(&program, depth, property, &Limits::default());
            match (run["status"].as_u64(), rows) {
                (Some(0), Ok(rows)) => assert_eq!(json!(rows), run["stdout"]["rows"], "{id}"),
                (Some(6 | 7), Err(error)) => {
                    assert_eq!(error.status(), Status::Error, "{id}");
                    assert_eq!(error.to_string(), runtime_error(run)?, "{id}");
                }
                (status, rows) => {
                    return Err(format!("{id} witness: worker {status:?}, Rust {rows:?}"));
                }
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 9);
    Ok(())
}

#[test]
fn receipts_counts_match_test_compiled_at_one_and_eight_workers() -> Outcome<()> {
    for (id, counts) in [("receipts", (1, 8, 33, 4)), ("wide", (1, 4, 17, 4))] {
        let program = fixture_program(&fixture_model(id)?)?;
        for workers in [1, 8] {
            let Found::Success(found) =
                search(&program, workers, &Limits::default()).map_err(text)?
            else {
                return Err(format!("{id}: no success"));
            };
            let Counts {
                initial_generated,
                distinct,
                generated,
                depth,
                ..
            } = found;
            assert_eq!(
                (initial_generated, distinct, generated, depth),
                counts,
                "{id}"
            );
        }
    }
    Ok(())
}

/// Multiply every run of identical witnesses in a fixture.
fn repeated(id: &str, factor: u64) -> Outcome<lower::WeightedProgram> {
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut bound = bind(&mut manager, &fixture_model(id)?)??;
    for (_, count) in bound.model.effects.iter_mut() {
        *count *= factor;
    }
    assert!(lower_bound(&mut manager, &mut bound).is_err());
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(
        &ir,
        &mut manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
    );
    lower::lower_weighted(&mut cx).map_err(text)
}

#[test]
fn weighted_waves_count_witnesses_across_threads_and_honor_stops() -> Outcome<()> {
    let program = repeated("receipts-15", 513)?;
    let limits = Limits::default();
    let canceled = Limits::default().with_cancel(Arc::new(|| true));
    for workers in [1, 4] {
        let counts = program
            .search_within(workers, u64::MAX, &limits)
            .map_err(text)?;
        assert_eq!(
            counts,
            Found::Success(Counts {
                generated: 1 + 524_288 * 513,
                initial_generated: 1,
                distinct: 32_768,
                depth: 16,
                workers_used: u64::from(workers)
            })
        );
        assert_eq!(
            program.search_within(workers, u64::MAX, &canceled),
            Err(Error::Stopped(dive_symbolic::StopReason::Canceled))
        );
    }
    // A possible number of rows, but artificially high per-action weights.
    let huge = repeated("receipts", u64::MAX / 8)?;
    let overflow = huge
        .search_within(1, u64::MAX, &limits)
        .err()
        .ok_or("wrapped")?;
    assert_eq!(overflow.status(), Status::Stopped);
    assert_eq!(
        overflow.to_string(),
        "compiled generated count exceeds 64 bits"
    );
    Ok(())
}

#[test]
fn weights_preserve_initial_and_competing_findings_and_the_first_path() -> Outcome<()> {
    let limits = Limits::default();
    for id in [
        "wide-never",
        "wide-two",
        "wide-mixed",
        "receipts-deadend",
        "wide-nextbad",
    ] {
        let original = fixture_program(&fixture_model(id)?)?;
        let weighted = repeated(id, 513)?;
        let finding = weighted.search_within(1, u64::MAX, &limits).map_err(text)?;
        assert_eq!(
            finding,
            search(&original, 1, &limits).map_err(text)?,
            "{id}"
        );
        if let Found::Finding {
            invariant:
                Some(Violation {
                    depth,
                    failed: Failed::One(index),
                }),
            ..
        } = finding
        {
            let depth = usize::try_from(depth).map_err(|e| e.to_string())?;
            assert_eq!(
                witness(weighted.replay_program(), depth, index, &limits).map_err(text)?,
                witness(&original, depth, index, &limits).map_err(text)?,
                "{id}"
            );
        }
    }
    Ok(())
}

#[test]
fn threaded_layers_give_the_serial_counts_and_the_same_witness() -> Outcome<()> {
    for (id, partial) in [
        ("receipts-15", "receipts-15-partial"),
        ("fixed-13", "fixed-13-partial"),
    ] {
        let program = fixture_program(&fixture_model(id)?)?;
        let one = search(&program, 1, &Limits::default()).map_err(text)?;
        let eight = search(&program, 8, &Limits::default()).map_err(text)?;
        let (Found::Success(one), Found::Success(eight)) = (one, eight) else {
            return Err(format!("{id}: no success"));
        };
        assert_eq!((one.workers_used, eight.workers_used), (1, 8), "{id}");
        assert_eq!(
            Counts {
                workers_used: 1,
                ..eight
            },
            one,
            "{id}"
        );

        let program = fixture_program(&fixture_model(partial)?)?;
        let mut paths = Vec::new();
        for workers in [1, 8] {
            let Found::Finding {
                invariant: Some(Violation { depth, failed }),
                deadlock: None,
            } = search(&program, workers, &Limits::default()).map_err(text)?
            else {
                return Err(format!("{partial}: no violation"));
            };
            let property = failed.index().ok_or("several invariants")?;
            let depth = usize::try_from(depth).map_err(|e| e.to_string())?;
            paths.push(witness(&program, depth, property, &Limits::default()).map_err(text)?);
        }
        assert_eq!(paths[0], paths[1], "{partial}");
    }
    Ok(())
}

#[test]
fn a_state_without_an_orbit_rank_is_the_workers_error() -> Outcome<()> {
    let program = fixture_program(&fixture_model("wide-rank-missing")?)?;
    for workers in [1, 8] {
        let error = search(&program, workers, &Limits::default())
            .err()
            .ok_or("searched")?;
        assert_eq!(error, Error::Bug(format!("RuntimeError: {RANK_MISSING}")));
    }
    let error = witness(&program, 3, 1, &Limits::default())
        .err()
        .ok_or("witnessed")?;
    assert_eq!(error.to_string(), format!("RuntimeError: {RANK_MISSING}"));
    assert_eq!(
        RANK_MISSING,
        "compiled orbit rank is missing for a state satisfying all invariants"
    );
    Ok(())
}

#[test]
fn a_witness_the_layer_does_not_hold_is_the_workers_error() -> Outcome<()> {
    let program = fixture_program(&fixture_model("wide")?)?;
    for (depth, property) in [(2, 0), (0, 1), (9, 1)] {
        let error = witness(&program, depth, property, &Limits::default())
            .err()
            .ok_or("witnessed")?;
        assert_eq!(
            error.to_string(),
            "RuntimeError: compiled witness search did not reproduce its finding layer"
        );
        assert_eq!(error.to_string(), format!("RuntimeError: {NOT_REPRODUCED}"));
    }
    Ok(())
}

#[test]
fn findings_of_two_invariants_on_one_layer_name_none() -> Outcome<()> {
    let program = fixture_program(&fixture_model("wide-two")?)?;
    for workers in [1, 8] {
        assert_eq!(
            search(&program, workers, &Limits::default()).map_err(text)?,
            Found::Finding {
                invariant: Some(Violation {
                    depth: 2,
                    failed: Failed::Several
                }),
                deadlock: None,
            }
        );
    }
    Ok(())
}

#[test]
fn a_bitset_the_machine_cannot_hold_stops() -> Outcome<()> {
    let mut program = fixture_program(&fixture_model("receipts")?)?;
    program.membership_bits = u64::MAX;
    let error = search(&program, 1, &Limits::default())
        .err()
        .ok_or("searched")?;
    assert_eq!(error.status(), Status::Stopped);
    assert_eq!(error.to_string(), BITSET_EXHAUSTED);
    assert_eq!(
        BITSET_EXHAUSTED,
        "compiled state bitset exceeds available memory"
    );
    let error = witness(&program, 2, 1, &Limits::default())
        .err()
        .ok_or("witnessed")?;
    assert_eq!(error.to_string(), MEMORY_EXHAUSTED);
    Ok(())
}

#[test]
fn cancellation_is_polled_on_every_thread() -> Outcome<()> {
    // Fires on the first poll after the bitset, and after a few chunks.
    for after in [0, 1, 5, 20] {
        for (id, workers) in [("receipts-15", 1), ("receipts-15", 8), ("fixed-13", 8)] {
            let program = fixture_program(&fixture_model(id)?)?;
            let polls = Arc::new(AtomicUsize::new(0));
            let counter = Arc::clone(&polls);
            let limits = Limits::default().with_cancel(Arc::new(move || {
                counter.fetch_add(1, Ordering::Relaxed) >= after
            }));
            let error = search(&program, workers, &limits)
                .err()
                .ok_or_else(|| format!("{id}: not canceled after {after} polls"))?;
            assert_eq!(error.status(), Status::Stopped, "{id}");
            assert_eq!(error.to_string(), "interrupted", "{id}");
        }
    }
    let program = fixture_program(&fixture_model("receipts-15-partial")?)?;
    let limits = Limits::default().with_cancel(Arc::new(|| true));
    let error = witness(&program, 16, 1, &limits).err().ok_or("witnessed")?;
    assert_eq!(error.to_string(), "interrupted");
    Ok(())
}

#[test]
fn worker_counts_outside_one_to_eight_are_clamped() -> Outcome<()> {
    let program = fixture_program(&fixture_model("receipts-15")?)?;
    let Found::Success(none) = search(&program, 0, &Limits::default()).map_err(text)? else {
        return Err("no success".to_owned());
    };
    let Found::Success(many) = search(&program, 200, &Limits::default()).map_err(text)? else {
        return Err("no success".to_owned());
    };
    assert_eq!((none.workers_used, many.workers_used), (1, 8));
    Ok(())
}

#[test]
fn a_search_shares_its_depth_and_admitted_states() -> Outcome<()> {
    let program = Program {
        bits: Vec::new(),
        word: 64,
        fixed: 0,
        roles: 0,
        lane: 0,
        check_deadlock: false,
        constraint: None,
        escape: Vec::new(),
        initial_generated: 2,
        initials: vec![0, 1],
        actions: Vec::new(),
        properties: Vec::new(),
        ranks: None,
        membership_bits: 1,
        decision_nodes: 0,
    };
    let progress = dive_symbolic::search::Progress::default();
    let limits = Limits::default().with_search_progress(progress.clone());
    search(&program, 1, &limits).map_err(text)?;
    let sample = progress.latest().ok_or("no sample")?;
    for (key, value) in [("depth", 1), ("admitted_states", 2)] {
        assert_eq!(
            sample.get(key).and_then(dive_symbolic::Json::as_int),
            Some(&value.into()),
            "{key}"
        );
    }
    assert!(sample.get("nodes").is_none());
    Ok(())
}
