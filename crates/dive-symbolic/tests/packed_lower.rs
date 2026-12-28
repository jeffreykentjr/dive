//! The packed program: lowering and admission.
//!
//! `fixtures/packed.json` (a frozen record; its generator was removed with the Python engine) holds what the
//! Python generator `packed_codegen.py` lowers small models to: the packed
//! bit order, `Rust(model).metadata`, and every substitution of the worker
//! template (`INITIALS`, the rank tables, `MEMBERSHIP_BITS`, the generated
//! `EXPAND` and `PROPERTIES` source), or the refusal. These tests bind the
//! same modules, lower them with [`packed::lower`], render the program as
//! the generator would and compare every field.
//!
//! The generator refused state constraints and more than 8,192 decision nodes;
//! the port lowers both, the second up to [`lower::NODE_LIMIT`].
//!
//! Three refusals cannot be reached through a document the bind accepts;
//! they are checked on a bound model with its lanes or invariants altered.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::bdd::{Bit, Manager};
use dive_symbolic::input::{Constant, InputFormat, NamedExpr, SymbolicInput, Symmetry};
use dive_symbolic::model::{Bound, Cx};
use dive_symbolic::packed::lower;
use dive_symbolic::packed::program::{Dag, Edge, INVALID, Program};
use dive_symbolic::packed::rank;
use dive_symbolic::{Error, Limits};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

type Outcome<T> = Result<T, String>;

const FIXTURE: &str = include_str!("fixtures/packed.json");

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error}")
}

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

// The generator's text, rendered from the program.

fn edge(edge: Edge) -> String {
    match edge {
        Edge::Const(value) => value.to_string(),
        Edge::Node { index, negated } => {
            format!("{}bdd_{index}", if negated { "!" } else { "" })
        }
    }
}

/// The generator's `let` line of each node of `range`.
fn lines(dag: &Dag, range: std::ops::Range<usize>) -> Vec<String> {
    let start = range.start;
    dag.nodes[range]
        .iter()
        .zip(start..)
        .map(|(node, index)| {
            let mask = 1_u64 << node.position;
            let (low, high) = (edge(node.low), edge(node.high));
            let expression = if (low.as_str(), high.as_str()) == ("false", "true") {
                format!("row & {mask:#x} != 0")
            } else {
                format!("if row & {mask:#x} != 0 {{ {high} }} else {{ {low} }}")
            };
            format!("let bdd_{index} = {expression};")
        })
        .collect()
}

fn expand(program: &Program) -> String {
    let word = program.word;
    program
        .actions
        .iter()
        .map(|action| {
            let before = lines(&action.dag, 0..action.guard_nodes);
            let after = lines(&action.dag, action.guard_nodes..action.dag.nodes.len());
            let mut terms = vec![format!("row & {:#x}", action.keep)];
            if action.set != 0 {
                terms.push(format!("{:#x}", action.set));
            }
            for (shift, mask) in &action.copies {
                terms.push(format!("(row & {mask:#x}).rotate_left({shift})"));
            }
            for (index, function) in &action.compute {
                terms.push(format!("((({}) as u{word}) << {index})", edge(*function)));
            }
            let mut body = after;
            body.push(format!("emit({});", terms.join(" | ")));
            format!(
                "{{\n            {}\n            if {} {{\n                {}\n            }}\n        }}",
                before.join("\n            "),
                edge(action.guard),
                body.join("\n                ")
            )
        })
        .collect::<Vec<_>>()
        .join("\n        ")
}

fn properties(program: &Program) -> String {
    program
        .properties
        .iter()
        .map(|property| {
            let lines = lines(&property.dag, 0..property.dag.nodes.len());
            let block = format!("{{ {} {} }}", lines.join(" "), edge(property.holds));
            format!("if !({block}) {{ return Some({}); }}", property.index)
        })
        .collect::<Vec<_>>()
        .join("\n    ")
}

fn table(entries: &[u16]) -> Value {
    let valid: Vec<Value> = entries
        .iter()
        .enumerate()
        .filter(|(_, rank)| **rank != INVALID)
        .map(|(word, rank)| json!([word, rank]))
        .collect();
    json!({ "size": entries.len(), "valid": valid })
}

/// A text as the fixture keeps it: whole, or its digest when long.
fn kept(text: String) -> Value {
    if text.len() > 4096 {
        let digest = Sha256::digest(text.as_bytes());
        let mut hex = String::new();
        for byte in digest {
            let _ = write!(hex, "{byte:02x}");
        }
        json!({ "sha256": hex, "length": text.len() })
    } else {
        Value::String(text)
    }
}

/// Every substitution of the worker template, as the fixture holds it.
fn values(program: &Program) -> Value {
    let ranks = program.ranks.as_ref();
    let join = |words: &[u64]| {
        words
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    };
    json!({
        "WIDTH": program.width().to_string(),
        "WORD": format!("u{}", program.word),
        "RANKED": program.ranked().to_string(),
        "FIXED": program.fixed.to_string(),
        "ROLES": program.roles.to_string(),
        "LANE": program.lane.to_string(),
        "CHECK_DEADLOCK": program.check_deadlock.to_string(),
        "INITIAL_GENERATED": program.initial_generated.to_string(),
        "INITIALS": kept(join(&program.initials)),
        "MEMBERSHIP_BITS": program.membership_bits.to_string(),
        "FIXED_SPACE": ranks.map_or(0, |ranks| ranks.fixed_space).to_string(),
        "LANE_RANGE": ranks.map_or(0, |ranks| ranks.lane_range).to_string(),
        "FIXED_RANKS": ranks.map_or(Value::Null, |ranks| table(&ranks.fixed)),
        "LANE_RANKS": ranks.map_or(Value::Null, |ranks| table(&ranks.lane)),
        "EXPAND": kept(expand(program)),
        "PROPERTIES": kept(properties(program)),
    })
}

fn metadata(program: &Program) -> Value {
    Value::Object(
        program
            .metadata()
            .into_iter()
            .map(|(key, value)| (key.to_owned(), json!(value)))
            .collect(),
    )
}

fn models() -> Outcome<Vec<Value>> {
    let file: Value = serde_json::from_str(FIXTURE).map_err(|e| e.to_string())?;
    Ok(file["models"].as_array().ok_or("no models")?.clone())
}

#[test]
fn weighted_lowering_still_checks_distinct_actions_before_nodes() -> Outcome<()> {
    let limits = Limits::default();
    let models = models()?;
    for id in ["refuse-many-513", "refuse-actions-before-nodes"] {
        let model = models.iter().find(|m| m["id"] == id).ok_or(id)?;
        let mut manager = Manager::new(&limits).map_err(text)?;
        let mut bound = bind(&mut manager, model)??;
        let ir = Arc::clone(&bound.model.doc.ir);
        let mut cx = Cx::new(
            &ir,
            &mut manager,
            &mut bound.model,
            &*bound.dialect,
            &limits,
        );
        let error = lower::lower_weighted(&mut cx).err().ok_or(id)?;
        assert_eq!(error.to_string(), model["refusal"], "{id}");
    }
    Ok(())
}

#[test]
fn only_checked_search_admits_the_unique_empty_vector() -> Outcome<()> {
    use dive_symbolic::packed::{checked::CheckedProgram, search};
    let model = fixture_model("refuse-no-bits")?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut bound = bind(&mut manager, &model)??;
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(
        &ir,
        &mut manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
    );
    let refusal = lower::lower_weighted(&mut cx)
        .err()
        .ok_or("weighted generator")?;
    assert_eq!(refusal.to_string(), model["refusal"]);
    let checked = CheckedProgram::lower(&mut cx).map_err(text)?;
    assert_eq!(checked.bits(), []);
    assert_eq!(checked.membership_bits(), 1);
    assert_eq!(checked.bitset_bytes(), 8);
    for workers in [1, 4] {
        let search::Outcome::Success(counts) =
            checked.search_within(workers, 1, &limits).map_err(text)?
        else {
            return Err("unexpected failure on the empty set".into());
        };
        assert_eq!((counts.generated, counts.distinct, counts.depth), (2, 1, 1));
    }
    // No assumptions about symmetry with an empty lane.
    cx.model.roles = vec![Vec::new()];
    let refused = CheckedProgram::lower(&mut cx).err().ok_or("empty role")?;
    assert_eq!(refused.to_string(), model["refusal"]);
    Ok(())
}

#[test]
fn every_model_lowers_as_the_python_generator_does() -> Outcome<()> {
    let models = models()?;
    assert_eq!(models.len(), 25);
    for model in &models {
        let id = model["id"].as_str().ok_or("no id")?;
        let mut manager = Manager::new(&Limits::default()).map_err(text)?;
        match (program(&mut manager, model)?, model.get("refusal")) {
            // The port lowers the constraints the generator refused.
            (lowered, Some(expected)) if *expected == "state constraints in compiled checking" => {
                assert!(lowered?.constraint.is_some(), "{id}: constraint");
            }
            // And the wide layouts without symmetry, by their rows.
            (Ok(program), Some(expected))
                if *expected == "wide compiled states require proved index symmetry" =>
            {
                assert_eq!(program.membership_bits, 0, "{id}: rows");
            }
            // And programs past the generator's node limit.
            (Ok(program), Some(expected))
                if *expected == "generated decision DAG exceeds 8192 nodes" =>
            {
                assert!(
                    (8193..=lower::NODE_LIMIT).contains(&program.decision_nodes),
                    "{id}: {} nodes",
                    program.decision_nodes
                );
            }
            (Err(reason), Some(expected)) => assert_eq!(reason, *expected, "{id}"),
            (Ok(program), None) => {
                let bits: Vec<String> = program
                    .bits
                    .iter()
                    .map(|bit| format!("b{}", bit.0))
                    .collect();
                assert_eq!(json!(bits), model["bits"], "{id}: bits");
                assert_eq!(metadata(&program), model["metadata"], "{id}: metadata");
                let rust = values(&program);
                for (key, expected) in model["values"].as_object().ok_or("no values")? {
                    assert_eq!(rust[key], *expected, "{id}: {key}");
                }
            }
            (Err(reason), None) => return Err(format!("{id}: refused with {reason}")),
            (Ok(_), Some(expected)) => {
                return Err(format!("{id}: lowered; Python refuses {expected}"));
            }
        }
    }
    Ok(())
}

fn fixture_model(id: &str) -> Outcome<Value> {
    models()?
        .into_iter()
        .find(|model| model["id"] == id)
        .ok_or_else(|| format!("no model {id}"))
}

/// Binds a fixture model, alters it, and lowers it.
fn altered(
    id: &str,
    alter: impl FnOnce(&mut Manager, &mut Bound) -> Outcome<()>,
) -> Outcome<String> {
    let model = fixture_model(id)?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let mut bound = bind(&mut manager, &model)??;
    alter(&mut manager, &mut bound)?;
    match lower_bound(&mut manager, &mut bound) {
        Ok(_) => Err(format!("{id}: lowered")),
        Err(error) => Ok(text(error)),
    }
}

#[test]
fn lanes_the_bind_never_produces_are_refused() -> Outcome<()> {
    // Seven lanes of five bits out of the 36.
    let reason = altered("wide", |_, bound| {
        bound.model.roles = (0..7)
            .map(|lane| (lane * 5..lane * 5 + 5).map(Bit).collect())
            .collect();
        Ok(())
    })?;
    assert_eq!(reason, "too many symmetry lanes");
    let reason = altered("wide", |_, bound| {
        bound.model.roles = vec![vec![Bit(0), Bit(1)], vec![Bit(2)]];
        Ok(())
    })?;
    assert_eq!(reason, "unequal compiled symmetry lanes");
    Ok(())
}

#[test]
fn an_invariant_only_one_lane_satisfies_has_asymmetric_ranks() -> Outcome<()> {
    let reason = altered("wide", |manager, bound| {
        let first = *bound.model.roles[0].first().ok_or("an empty lane")?;
        let clear = manager.current(first).map_err(text)?;
        let clear = manager.not(&clear).map_err(text)?;
        bound.model.properties = vec![("Lopsided".to_owned(), clear)];
        Ok(())
    })?;
    assert_eq!(reason, "asymmetric projected compiled ranks");
    Ok(())
}

/// The successors of the initial rows, depth by depth, with canonical rows
/// for membership: the reachable orbit count, without the search's
/// strict-smaller rule or its threads.
fn reachable(program: &Program) -> Outcome<(usize, u64, usize)> {
    let mut seen = std::collections::BTreeSet::new();
    let mut generated = program.initial_generated;
    let mut layer = Vec::new();
    for &row in &program.initials {
        let (key, _) = rank::identity(program, row).ok_or("an initial row without a rank")?;
        if seen.insert(key) {
            layer.push(key);
        }
    }
    let mut depth = 0;
    while !layer.is_empty() {
        depth += 1;
        let mut next = Vec::new();
        for &row in &layer {
            let mut failed = None;
            program.successors(row, |successor| {
                generated += 1;
                match rank::identity(program, successor) {
                    Some((key, _)) => {
                        if seen.insert(key) {
                            next.push(key);
                        }
                    }
                    None => failed = Some(successor),
                }
            });
            if let Some(row) = failed {
                return Err(format!("{row:#x} has no rank"));
            }
        }
        layer = next;
    }
    Ok((seen.len(), generated, depth))
}

#[test]
fn the_programs_reach_what_core_reaches() -> Outcome<()> {
    // test_compiled.py's counts: (distinct, generated, depth).
    for (id, counts) in [("receipts", (8, 33, 4)), ("wide", (4, 17, 4))] {
        let model = fixture_model(id)?;
        let mut manager = Manager::new(&Limits::default()).map_err(text)?;
        let program = program(&mut manager, &model)??;
        assert_eq!(reachable(&program)?, counts, "{id}");
        assert_eq!(program.failed_property(0), None, "{id}");
    }
    // Every rank of a 64-bit program is inside its membership bitset.
    let model = fixture_model("wide-mixed")?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let program = program(&mut manager, &model)??;
    for &row in &program.initials {
        let (_, index) = rank::identity(&program, row).ok_or("no rank")?;
        assert!(index < program.membership_bits);
    }
    Ok(())
}

#[test]
fn colexicographic_weights_are_binomials() -> Outcome<()> {
    let table = rank::colex(3, 5).map_err(text)?;
    for (index, weights) in table.iter().enumerate() {
        for (lane, &weight) in weights.iter().enumerate() {
            let expected =
                rank::binomial((lane + index) as u128, (index + 1) as u128).ok_or("overflow")?;
            assert_eq!(u128::from(weight), expected);
        }
    }
    assert_eq!(rank::binomial(3, 4), Some(0));
    // C(n, 6) = n (n - 1) ... (n - 5) / 720, past 64 bits.
    let n = 32_773_u128;
    let falling: u128 = (0..6).map(|i| n - i).product();
    assert_eq!(rank::binomial(n, 6), Some(falling / 720));
    Ok(())
}

/// Numeric order of sorted rows is colexicographic order on their
/// little-endian lanes, with the fixed fields breaking ties.
#[test]
fn every_small_sorted_row_has_its_exact_membership_index() -> Outcome<()> {
    let model = fixture_model("receipts")?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let mut layout = program(&mut manager, &model)??;
    layout.fixed = 1;
    layout.lane = 2;
    for n in 2..=6 {
        layout.roles = n;
        let end = 1_u64 << (1 + 2 * n);
        let canonical = |row: u64| {
            let mut lanes: Vec<u64> = (0..n).map(|i| (row >> (1 + i * 2)) & 3).collect();
            lanes.sort_unstable();
            let index = lanes.iter().rev().fold(0, |a, &lane| 4 * a + lane);
            (2 * index + (row & 1), !lanes.contains(&2))
        };
        let valid: Vec<u64> = (0..end)
            .filter(|&row| canonical(row) == (row, true))
            .collect();
        layout.ranks = None;
        for row in 0..end {
            let (key, _) = canonical(row);
            assert_eq!(rank::identity(&layout, row), Some((key, key)));
        }
        layout.ranks = Some(rank::ranks(1, 2, n, &[0, 1], &[0, 1, 3]).map_err(text)?);
        for row in 0..end {
            let (key, _) = canonical(row);
            let expected = valid.binary_search(&key).ok().map(|i| (key, i as u64));
            assert_eq!(rank::identity(&layout, row), expected);
        }
    }
    layout.roles = 7;
    assert_eq!(rank::identity(&layout, 0), None);
    Ok(())
}
