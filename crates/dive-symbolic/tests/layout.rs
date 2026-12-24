//! Layout inference and the static variable order.
//!
//! The differential ladder compares the layout stages with the Python
//! engine on the corpus (`fixtures/probe-corpus/K3.toml`).
//! These tests pin what the ladder cannot reach: the table order of a
//! permuted model (none), index-symmetry lanes, the compiled program's
//! 63-bit limit, and every refusal of the ported range, including those that
//! ask for value permutation, which the ladder sees only as a retry.
//!
//! The expected layouts are the Python engine's own output: `SourceModel` of
//! `scripts/symbolic/engine.py` on the same module, stopped after
//! `allocate`, printing for each field `[path reprs, bit names, choice
//! reprs, group]` with `json.dumps`, then `roles`.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::allocate::{self, Plan, TableOrder};
use dive_symbolic::bdd::{Bit, Manager};
use dive_symbolic::dialect::{self, Base};
use dive_symbolic::input::{InputFormat, NamedExpr, SymbolicInput};
use dive_symbolic::model::{Cx, Model};
use dive_symbolic::probe::Silent;
use dive_symbolic::pyjson::{self, Json};
use dive_symbolic::pyrepr::{self, Key};
use dive_symbolic::value::Value;
use dive_symbolic::{Error, Limits, layout, ops};
use serde_json::json;

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

fn lower(source: &str) -> Outcome<Arc<Ir>> {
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

/// A document of `source` whose configured invariants are the definitions
/// `invariants`, in that order.
fn document(source: &str, invariants: &[&str]) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
    let mut named = Vec::new();
    for name in invariants {
        named.push(NamedExpr {
            name: (*name).to_owned(),
            expr: body(&ir, name)?,
        });
    }
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: named,
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    })
}

/// What one bind of the layout reads.
struct Setup<'a> {
    source: &'a str,
    /// The configured invariants.
    invariants: &'a [&'a str],
    /// The value of each declared constant, in declaration order, in the
    /// document's value form.
    constants: &'a [serde_json::Value],
    /// The permuted model values.
    atoms: &'a [&'a str],
}

/// The plan of a search with these choices.
fn plan(table_order: Option<TableOrder>, order_by_path: bool, state_bit_limit: u32) -> Plan {
    Plan {
        order_by_path,
        table_order,
        state_bit_limit,
    }
}

/// Reads the layout named `invariant` and allocates it: the bind's
/// `layout.types` and `layout.leaves` steps. The inner result is the bind's.
fn bind(
    setup: &Setup<'_>,
    invariant: Option<&str>,
    plan: Plan,
) -> Outcome<Result<(Model, Manager), Error>> {
    let doc = document(setup.source, setup.invariants)?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut probe = Silent;
    let atoms: Vec<String> = setup.atoms.iter().map(|&atom| atom.to_owned()).collect();
    let result = {
        let mut cx = Cx::new(
            &doc.ir,
            &mut manager,
            &mut model,
            &Base,
            &limits,
            &mut probe,
        );
        (|| {
            for constant in setup.constants {
                let value = ops::literal(&mut cx, constant)?;
                cx.model.constants.push(Some(value));
            }
            let types = dialect::layout_types(&mut cx, invariant)?;
            cx.model.types = types.clone();
            allocate::allocate(&mut cx, &types, &atoms, &plan)
        })()
    };
    Ok(result.map(|()| (model, manager)))
}

fn name(bit: Bit) -> String {
    format!("b{}", bit.0)
}

/// The layout as the Python driver prints it.
fn dump(model: &Model) -> Outcome<Vec<String>> {
    let mut lines = Vec::new();
    for (path, leaf) in model.layout.iter() {
        let reprs = |keys: &[Key]| -> Outcome<Json> {
            let texts: Result<Vec<String>, Error> = keys.iter().map(pyrepr::repr).collect();
            Ok(Json::from(texts.map_err(text)?))
        };
        let first = leaf.bits.first().ok_or("a field without bits")?;
        let group = model
            .groups
            .get(first.0 as usize)
            .copied()
            .ok_or("a bit without a group")?;
        let choices = match &leaf.choices {
            Some(choices) => reprs(choices)?,
            None => Json::Null,
        };
        let line = Json::Array(vec![
            reprs(path)?,
            Json::from(leaf.bits.iter().copied().map(name).collect::<Vec<_>>()),
            choices,
            Json::from(group),
        ]);
        lines.push(pyjson::dumps(&line).map_err(text)?);
    }
    let roles: Vec<Json> = model
        .roles
        .iter()
        .map(|lane| Json::from(lane.iter().copied().map(name).collect::<Vec<_>>()))
        .collect();
    lines.push(format!(
        "roles {}",
        pyjson::dumps(&Json::Array(roles)).map_err(text)?
    ));
    Ok(lines)
}

fn layout_of(setup: &Setup<'_>, invariant: &str, plan: Plan) -> Outcome<Vec<String>> {
    let (model, _) = bind(setup, Some(invariant), plan)?.map_err(text)?;
    dump(&model)
}

fn expected(lines: &str) -> Vec<String> {
    lines
        .trim()
        .lines()
        .map(|line| line.trim().to_owned())
        .collect()
}

fn refusal(setup: &Setup<'_>, invariant: Option<&str>, plan: Plan) -> Outcome<Error> {
    match bind(setup, invariant, plan)? {
        Err(error) => Ok(error),
        Ok((model, _)) => Err(format!("expected a refusal, bound {:?}", model.layout)),
    }
}

fn models(names: &[&str]) -> serde_json::Value {
    let members: Vec<serde_json::Value> = names.iter().map(|name| json!({"model": name})).collect();
    json!({ "set": members })
}

const TABLES: &str = r#"---- MODULE Tables ----
CONSTANTS Txs, Keys
VARIABLES snap, written, live, open
TypeInvariant == /\ snap \in [Txs -> [Keys -> {0, 1}]]
                 /\ written \in [Txs -> SUBSET Keys]
                 /\ live \in [Keys -> {"a", "b", "c"}]
                 /\ open \subseteq Txs
Init == /\ snap = [t \in Txs |-> [k \in Keys |-> 0]]
        /\ written = [t \in Txs |-> {}]
        /\ live = [k \in Keys |-> "a"]
        /\ open = {}
Next == UNCHANGED <<snap, written, live, open>>
====
"#;

fn tables<'a>(constants: &'a [serde_json::Value], atoms: &'a [&'a str]) -> Setup<'a> {
    Setup {
        source: TABLES,
        invariants: &["TypeInvariant"],
        constants,
        atoms,
    }
}

fn tables_constants() -> [serde_json::Value; 2] {
    [models(&["t1", "t2", "t3"]), models(&["k1", "k2"])]
}

#[test]
fn the_search_order_keeps_each_inner_index_together() -> Outcome<()> {
    let constants = tables_constants();
    let layout = layout_of(
        &tables(&constants, &[]),
        "TypeInvariant",
        plan(Some(TableOrder::Inner), false, 512),
    )?;
    assert_eq!(
        layout,
        expected(
            r#"
            [["'open'", "'t1'"], ["b0"], null, -1]
            [["'open'", "'t2'"], ["b1"], null, -1]
            [["'open'", "'t3'"], ["b2"], null, -1]
            [["'live'", "'k1'"], ["b3", "b4"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 0]
            [["'snap'", "'t1'", "'k1'"], ["b5"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t1'", "'k1'"], ["b6"], null, 0]
            [["'snap'", "'t2'", "'k1'"], ["b7"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t2'", "'k1'"], ["b8"], null, 0]
            [["'snap'", "'t3'", "'k1'"], ["b9"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t3'", "'k1'"], ["b10"], null, 0]
            [["'live'", "'k2'"], ["b11", "b12"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 1]
            [["'snap'", "'t1'", "'k2'"], ["b13"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t1'", "'k2'"], ["b14"], null, 1]
            [["'snap'", "'t2'", "'k2'"], ["b15"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t2'", "'k2'"], ["b16"], null, 1]
            [["'snap'", "'t3'", "'k2'"], ["b17"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t3'", "'k2'"], ["b18"], null, 1]
            roles []
            "#
        )
    );
    Ok(())
}

#[test]
fn the_induction_order_keeps_each_owner_together() -> Outcome<()> {
    let constants = tables_constants();
    let layout = layout_of(
        &tables(&constants, &[]),
        "TypeInvariant",
        plan(Some(TableOrder::Outer), false, 2048),
    )?;
    assert_eq!(
        layout,
        expected(
            r#"
            [["'live'", "'k1'"], ["b0", "b1"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 0]
            [["'live'", "'k2'"], ["b2", "b3"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 1]
            [["'open'", "'t1'"], ["b4"], null, -1]
            [["'snap'", "'t1'", "'k1'"], ["b5"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t1'", "'k1'"], ["b6"], null, 0]
            [["'snap'", "'t1'", "'k2'"], ["b7"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t1'", "'k2'"], ["b8"], null, 1]
            [["'open'", "'t2'"], ["b9"], null, -1]
            [["'snap'", "'t2'", "'k1'"], ["b10"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t2'", "'k1'"], ["b11"], null, 0]
            [["'snap'", "'t2'", "'k2'"], ["b12"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t2'", "'k2'"], ["b13"], null, 1]
            [["'open'", "'t3'"], ["b14"], null, -1]
            [["'snap'", "'t3'", "'k1'"], ["b15"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t3'", "'k1'"], ["b16"], null, 0]
            [["'snap'", "'t3'", "'k2'"], ["b17"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t3'", "'k2'"], ["b18"], null, 1]
            roles []
            "#
        )
    );
    Ok(())
}

/// A permuted model binds without a table order: tables are not interleaved.
#[test]
fn without_a_table_order_tables_stay_apart() -> Outcome<()> {
    let constants = tables_constants();
    let layout = layout_of(
        &tables(&constants, &[]),
        "TypeInvariant",
        plan(None, false, 512),
    )?;
    assert_eq!(
        layout,
        expected(
            r#"
            [["'open'", "'t1'"], ["b0"], null, -1]
            [["'open'", "'t2'"], ["b1"], null, -1]
            [["'open'", "'t3'"], ["b2"], null, -1]
            [["'snap'", "'t1'", "'k1'"], ["b3"], ["('int', 0)", "('int', 1)"], 0]
            [["'snap'", "'t2'", "'k1'"], ["b4"], ["('int', 0)", "('int', 1)"], 0]
            [["'snap'", "'t3'", "'k1'"], ["b5"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t1'", "'k1'"], ["b6"], null, 0]
            [["'written'", "'t2'", "'k1'"], ["b7"], null, 0]
            [["'written'", "'t3'", "'k1'"], ["b8"], null, 0]
            [["'live'", "'k1'"], ["b9", "b10"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 0]
            [["'snap'", "'t1'", "'k2'"], ["b11"], ["('int', 0)", "('int', 1)"], 1]
            [["'snap'", "'t2'", "'k2'"], ["b12"], ["('int', 0)", "('int', 1)"], 1]
            [["'snap'", "'t3'", "'k2'"], ["b13"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t1'", "'k2'"], ["b14"], null, 1]
            [["'written'", "'t2'", "'k2'"], ["b15"], null, 1]
            [["'written'", "'t3'", "'k2'"], ["b16"], null, 1]
            [["'live'", "'k2'"], ["b17", "b18"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 1]
            roles []
            "#
        )
    );
    Ok(())
}

#[test]
fn order_by_path_allocates_each_variable_whole() -> Outcome<()> {
    let constants = tables_constants();
    let layout = layout_of(
        &tables(&constants, &[]),
        "TypeInvariant",
        plan(Some(TableOrder::Inner), true, 512),
    )?;
    assert_eq!(
        layout,
        expected(
            r#"
            [["'snap'", "'t1'", "'k1'"], ["b0"], ["('int', 0)", "('int', 1)"], 0]
            [["'snap'", "'t1'", "'k2'"], ["b1"], ["('int', 0)", "('int', 1)"], 1]
            [["'snap'", "'t2'", "'k1'"], ["b2"], ["('int', 0)", "('int', 1)"], 0]
            [["'snap'", "'t2'", "'k2'"], ["b3"], ["('int', 0)", "('int', 1)"], 1]
            [["'snap'", "'t3'", "'k1'"], ["b4"], ["('int', 0)", "('int', 1)"], 0]
            [["'snap'", "'t3'", "'k2'"], ["b5"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t1'", "'k1'"], ["b6"], null, 0]
            [["'written'", "'t1'", "'k2'"], ["b7"], null, 1]
            [["'written'", "'t2'", "'k1'"], ["b8"], null, 0]
            [["'written'", "'t2'", "'k2'"], ["b9"], null, 1]
            [["'written'", "'t3'", "'k1'"], ["b10"], null, 0]
            [["'written'", "'t3'", "'k2'"], ["b11"], null, 1]
            [["'live'", "'k1'"], ["b12", "b13"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 0]
            [["'live'", "'k2'"], ["b14", "b15"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 1]
            [["'open'", "'t1'"], ["b16"], null, -1]
            [["'open'", "'t2'"], ["b17"], null, -1]
            [["'open'", "'t3'"], ["b18"], null, -1]
            roles []
            "#
        )
    );
    Ok(())
}

/// Index symmetry: each permuted value's fields form a lane, in one slot
/// order for every lane. A domain may hold more than the permuted values.
#[test]
fn permuted_values_get_lanes_in_a_common_slot_order() -> Outcome<()> {
    let constants = tables_constants();
    let layout = layout_of(
        &tables(&constants, &["k2", "k1"]),
        "TypeInvariant",
        plan(Some(TableOrder::Inner), false, 512),
    )?;
    assert_eq!(
        layout.last().map(String::as_str),
        Some(
            r#"roles [["b3", "b4", "b5", "b6", "b7", "b8", "b9", "b10"], ["b11", "b12", "b13", "b14", "b15", "b16", "b17", "b18"]]"#
        )
    );
    assert_eq!(
        layout.get(9).map(String::as_str),
        Some(
            r#"[["'live'", "'k1'"], ["b9", "b10"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 0]"#
        )
    );

    let layout = layout_of(
        &tables(&constants, &["t1", "t2"]),
        "TypeInvariant",
        plan(Some(TableOrder::Inner), false, 512),
    )?;
    assert_eq!(
        layout,
        expected(
            r#"
            [["'open'", "'t3'"], ["b0"], null, -1]
            [["'open'", "'t1'"], ["b1"], null, -1]
            [["'open'", "'t2'"], ["b2"], null, -1]
            [["'snap'", "'t3'", "'k1'"], ["b3"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t3'", "'k1'"], ["b4"], null, 0]
            [["'live'", "'k1'"], ["b5", "b6"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 0]
            [["'snap'", "'t1'", "'k1'"], ["b7"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t1'", "'k1'"], ["b8"], null, 0]
            [["'snap'", "'t2'", "'k1'"], ["b9"], ["('int', 0)", "('int', 1)"], 0]
            [["'written'", "'t2'", "'k1'"], ["b10"], null, 0]
            [["'snap'", "'t3'", "'k2'"], ["b11"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t3'", "'k2'"], ["b12"], null, 1]
            [["'live'", "'k2'"], ["b13", "b14"], ["('string', 'a')", "('string', 'b')", "('string', 'c')", "('padding', 3)"], 1]
            [["'snap'", "'t1'", "'k2'"], ["b15"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t1'", "'k2'"], ["b16"], null, 1]
            [["'snap'", "'t2'", "'k2'"], ["b17"], ["('int', 0)", "('int', 1)"], 1]
            [["'written'", "'t2'", "'k2'"], ["b18"], null, 1]
            roles [["b1", "b7", "b8", "b15", "b16"], ["b2", "b9", "b10", "b17", "b18"]]
            "#
        )
    );
    Ok(())
}

/// The current-state values are built over the bits, in the layout
/// invariant's order: a scalar's alternatives (padding included) by code, a
/// set's members by bit, a function by index.
#[test]
fn the_state_reads_the_allocated_bits() -> Outcome<()> {
    let constants = tables_constants();
    let (model, mut manager) = bind(
        &tables(&constants, &[]),
        Some("TypeInvariant"),
        plan(Some(TableOrder::Inner), false, 512),
    )?
    .map_err(text)?;
    let names: Vec<&str> = model
        .state
        .keys()
        .map(|var| model.names[var.index()].as_str())
        .collect();
    assert_eq!(names, ["snap", "written", "live", "open"]);
    assert_eq!(model.width, 19);
    let open = model.state.values().nth(3).ok_or("no open")?;
    let Value::Members(open) = open else {
        return Err(format!("open is not a set: {open:?}"));
    };
    for (index, (key, member)) in open.items.iter().enumerate() {
        assert_eq!(*key, Key::Model(format!("t{}", index + 1)));
        let bit = Bit(u32::try_from(index).map_err(|error| error.to_string())?);
        assert_eq!(*member, manager.current(bit).map_err(text)?);
    }
    let live = model.state.values().nth(2).ok_or("no live")?;
    let Value::Function(live) = live else {
        return Err(format!("live is not a function: {live:?}"));
    };
    let Some(Value::Atom(first)) = live.0.get(&Key::Model("k1".to_owned())) else {
        return Err("live[k1] is not a scalar".to_owned());
    };
    let bits = [
        manager.current(Bit(3)).map_err(text)?,
        manager.current(Bit(4)).map_err(text)?,
    ];
    let keys: Vec<&Key> = first.0.keys().collect();
    assert_eq!(
        keys,
        [
            &Key::Str("a".to_owned()),
            &Key::Str("b".to_owned()),
            &Key::Str("c".to_owned()),
            &Key::Padding(3)
        ]
    );
    for (code, when) in first.0.values().enumerate() {
        let code = u64::try_from(code).map_err(|error| error.to_string())?;
        assert_eq!(*when, manager.encoding(&bits, code).map_err(text)?);
    }
    Ok(())
}

const LANES: &str = r"---- MODULE Lanes ----
CONSTANTS Procs, p1
VARIABLES x, y
Lanes == x \in [Procs -> {0, 1, 2}] /\ y \subseteq Procs
Pairs == x \in [Procs -> [Procs -> {0, 1}]] /\ y \subseteq Procs
Scalar == x \in Procs /\ y \subseteq Procs
Partial == x \in [{p1} -> {0}] /\ y \subseteq Procs
Init == x = 0 /\ y = {}
Next == UNCHANGED <<x, y>>
====
";

fn lanes<'a>(constants: &'a [serde_json::Value], atoms: &'a [&'a str]) -> Setup<'a> {
    Setup {
        source: LANES,
        invariants: &["Lanes", "Pairs", "Scalar", "Partial"],
        constants,
        atoms,
    }
}

#[test]
fn lanes_without_a_table_order() -> Outcome<()> {
    let constants = [models(&["p1", "p2", "p3"]), json!({"model": "p1"})];
    let layout = layout_of(
        &lanes(&constants, &["p1", "p2", "p3"]),
        "Lanes",
        plan(None, false, 512),
    )?;
    assert_eq!(
        layout,
        expected(
            r#"
            [["'x'", "'p1'"], ["b0", "b1"], ["('int', 0)", "('int', 1)", "('int', 2)", "('padding', 3)"], 0]
            [["'y'", "'p1'"], ["b2"], null, 0]
            [["'x'", "'p2'"], ["b3", "b4"], ["('int', 0)", "('int', 1)", "('int', 2)", "('padding', 3)"], 1]
            [["'y'", "'p2'"], ["b5"], null, 1]
            [["'x'", "'p3'"], ["b6", "b7"], ["('int', 0)", "('int', 1)", "('int', 2)", "('padding', 3)"], 2]
            [["'y'", "'p3'"], ["b8"], null, 2]
            roles [["b0", "b1", "b2"], ["b3", "b4", "b5"], ["b6", "b7", "b8"]]
            "#
        )
    );
    let layout = layout_of(
        &lanes(&constants, &[]),
        "Scalar",
        plan(Some(TableOrder::Inner), false, 512),
    )?;
    assert_eq!(
        layout,
        expected(
            r#"
            [["'x'"], ["b0", "b1"], ["'p1'", "'p2'", "'p3'", "('padding', 3)"], -1]
            [["'y'", "'p1'"], ["b2"], null, 0]
            [["'y'", "'p2'"], ["b3"], null, 1]
            [["'y'", "'p3'"], ["b4"], null, 2]
            roles []
            "#
        )
    );
    let layout = layout_of(
        &lanes(&constants, &[]),
        "Partial",
        plan(Some(TableOrder::Inner), false, 512),
    )?;
    assert_eq!(
        layout.first().map(String::as_str),
        Some(r#"[["'x'", "'p1'"], ["b0"], ["('int', 0)", "('padding', 1)"], 0]"#)
    );
    Ok(())
}

/// Layouts that swapping simple indices cannot permute: the bind asks for
/// value-permutation symmetry.
#[test]
fn layouts_index_symmetry_cannot_permute_ask_for_value_permutation() -> Outcome<()> {
    let constants = [models(&["p1", "p2", "p3"]), json!({"model": "p1"})];
    let setup = lanes(&constants, &["p1", "p2", "p3"]);
    let search = plan(None, false, 512);
    for (invariant, reason) in [
        ("Pairs", "multiple permuted indices in one path"),
        ("Scalar", "permuted atoms in a scalar field"),
        ("Partial", "asymmetric finite index domain"),
    ] {
        assert_eq!(
            refusal(&setup, Some(invariant), search)?,
            Error::NeedsValuePermutation(reason.to_owned()),
            "{invariant}"
        );
    }
    Ok(())
}

const REFUSED: &str = r"---- MODULE M ----
CONSTANTS Procs, Three
VARIABLES x, y
Bounds == y \in {0}
Wide == y \in [Procs -> [Procs -> SUBSET {}]]
Unnamed == x \in {0, 1} /\ y \in {0, 1}
Equality == x \in {0, 1} /\ y = 0
Disjunction == x \in {0, 1} \/ y \in {0, 1}
Constant == x \in {0, 1} /\ Three \in {3} /\ y \in {0, 1}
Primed == x \in {0, 1} /\ y' \in {0, 1}
Duplicate == x \in {0, 1} /\ Bounds /\ y \in {0}
Incomplete == x \in {0, 1}
Empty == x \in {} /\ y \in {0}
ScalarBound == x \in {0, 1} /\ y \in Three
ScalarDomain == x \in [Three -> {0, 1}] /\ y \in {0}
StateRead == y \in {x} /\ x \in {0, 1}
Replaced == x \in {0, 1} /\ Bounds
Fields == x \in {0} /\ Wide
Bits == x \in [Procs -> {0, 1}] /\ y \subseteq Procs
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x, y>>
====
";

const REFUSED_INVARIANTS: &[&str] = &[
    "Unnamed",
    "Unnamed",
    "Equality",
    "Disjunction",
    "Constant",
    "Primed",
    "Duplicate",
    "Incomplete",
    "Empty",
    "ScalarBound",
    "ScalarDomain",
    "StateRead",
    "Replaced",
    "Fields",
    "Bits",
];

fn refused(constants: &[serde_json::Value]) -> Setup<'_> {
    Setup {
        source: REFUSED,
        invariants: REFUSED_INVARIANTS,
        constants,
        atoms: &[],
    }
}

fn reason(error: Error) -> Outcome<String> {
    match error {
        Error::Refusal(reason) => Ok(reason),
        other => Err(format!("expected a refusal: {other:?}")),
    }
}

/// Every refusal of `layout_expression`, `infer_types` and
/// `complete_layout`, with Python's text.
#[test]
fn layout_inference_refusals() -> Outcome<()> {
    let constants = [models(&["p1", "p2"]), json!(3)];
    let setup = refused(&constants);
    let search = plan(Some(TableOrder::Inner), false, 512);
    for (invariant, expected) in [
        (
            "TypeInvariant",
            "expected a configured finite layout invariant named TypeInvariant",
        ),
        (
            "Unnamed",
            "expected a configured finite layout invariant named Unnamed",
        ),
        ("Equality", "expected a finite type declaration"),
        ("Disjunction", "expected a finite type declaration"),
        ("Constant", "expected a state variable in layout"),
        ("Primed", "expected a state variable in layout"),
        ("Duplicate", "duplicate type declaration y"),
        (
            "Incomplete",
            "need one finite bound for every state variable",
        ),
        // A bound may read only variables bounded before it (#1638).
        ("StateRead", "unbound state read in Init or layout: x"),
    ] {
        assert_eq!(
            reason(refusal(&setup, Some(invariant), search)?)?,
            expected,
            "{invariant}"
        );
    }
    // Without a name and without TypeInvariant, the first invariant whose
    // bounds read is the layout (#1820); here none does.
    let unreadable = Setup {
        invariants: &["Equality", "Disjunction", "Constant", "Incomplete"],
        ..refused(&constants)
    };
    assert_eq!(
        reason(refusal(&unreadable, None, search)?)?,
        "expected a configured finite layout invariant named TypeInvariant"
    );
    Ok(())
}

/// A layout definition the configuration replaces by a value refuses
/// through the operator call.
#[test]
fn a_replaced_layout_definition_is_refused() -> Outcome<()> {
    let doc = document(REFUSED, REFUSED_INVARIANTS)?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut probe = Silent;
    let mut cx = Cx::new(
        &doc.ir,
        &mut manager,
        &mut model,
        &Base,
        &limits,
        &mut probe,
    );
    let bounds = doc.ir.root_def("Bounds").ok_or("no Bounds")?;
    let truth = cx.manager.constant(true);
    cx.model.overrides.insert(bounds, Value::Bool(truth));
    let role = layout::layout_expression(&mut cx, "Replaced").map_err(text)?;
    assert_eq!(
        reason(layout::infer_types(&mut cx, role).err().ok_or("bound")?)?,
        "operator or layout body replaced by a value"
    );
    Ok(())
}

/// Every refusal of `allocate` outside value permutation, with Python's
/// text, at each bit limit the engine uses: 63 for a compiled program, 512
/// for a search and 2048 for direct induction.
#[test]
fn allocation_refusals() -> Outcome<()> {
    let constants = [models(&["p1", "p2"]), json!(3)];
    let setup = refused(&constants);
    let search = plan(Some(TableOrder::Inner), false, 512);
    for (invariant, expected) in [
        ("Empty", "empty scalar domain"),
        ("ScalarBound", "nonconstant domain"),
        ("ScalarDomain", "nonconstant domain"),
    ] {
        assert_eq!(
            reason(refusal(&setup, Some(invariant), search)?)?,
            expected,
            "{invariant}"
        );
    }
    // `Bits` takes one bit per process and one per member: 4 bits.
    for limit in [4, 63, 512, 2048] {
        assert!(
            bind(
                &setup,
                Some("Bits"),
                plan(Some(TableOrder::Inner), false, limit)
            )?
            .is_ok()
        );
    }
    assert_eq!(
        reason(refusal(
            &setup,
            Some("Bits"),
            plan(Some(TableOrder::Inner), false, 3)
        )?)?,
        "finite layout exceeds 3 state bits at y (4 bits so far)"
    );

    let ids: Vec<String> = (0..2049).map(|index| format!("p{index}")).collect();
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    let constants = [models(&ids), json!(3)];
    let setup = refused(&constants);
    for (limit, bits) in [(63, 64), (512, 513), (2048, 2049)] {
        assert_eq!(
            reason(refusal(
                &setup,
                Some("Bits"),
                plan(Some(TableOrder::Outer), false, limit)
            )?)?,
            format!("finite layout exceeds {limit} state bits at x ({bits} bits so far)"),
        );
    }
    let ids = &ids[..2048];
    let constants = [models(ids), json!(3)];
    let setup = Setup {
        source: "---- MODULE M ----\nCONSTANTS Procs, Three\nVARIABLES x, y\n\
                 Bits == x \\subseteq Procs /\\ y \\in {0}\n\
                 Init == x = {} /\\ y = 0\nNext == UNCHANGED <<x, y>>\n====\n",
        invariants: &["Bits"],
        constants: &constants,
        atoms: &[],
    };
    // 2048 members and one bit of y.
    assert_eq!(
        reason(refusal(
            &setup,
            Some("Bits"),
            plan(Some(TableOrder::Outer), false, 2048)
        )?)?,
        "finite layout exceeds 2048 state bits at y (2049 bits so far)"
    );

    // 1 + 128 + 128 * 128 fields, none of which takes a bit.
    let ids: Vec<String> = (0..128).map(|index| format!("v{index}")).collect();
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    let constants = [models(&ids), json!(3)];
    assert_eq!(
        reason(refusal(&refused(&constants), Some("Fields"), search)?)?,
        "finite layout exceeds 16384 fields"
    );
    Ok(())
}
