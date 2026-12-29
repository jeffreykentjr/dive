//! Value-permutation symmetry: the configured group, the renaming of
//! values, the permuted model's proofs, its orbit counts and its replay
//! fixture.
//!
//! The differential ladder compares the permuted bind and search with the
//! Python engine on `corpus/E4.toml`. These tests pin every refusal of
//! `finite_group` and `PermutedModel` by its text, including those no
//! exported document reaches (the exporter verifies the group, and a
//! layout built from closed domains is closed), the orbit counts, the
//! `same_encoding_and_admission` hook, and the replay fixture against
//! `export_replay.py` (`fixtures/permuted-bodies.json`, a frozen record; its
//! generator was removed with the Python engine).

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::bdd::{Bit, Manager};
use dive_symbolic::bind::{self, Request};
use dive_symbolic::dialect::{self, Base};
use dive_symbolic::input::{Constant, InputFormat, NamedExpr, SymbolicInput, Symmetry};
use dive_symbolic::model::{Bound, Cx};
use dive_symbolic::ordered::OrderedMap;
use dive_symbolic::pyjson::{self, Style};
use dive_symbolic::pyrepr::Key;
use dive_symbolic::symmetry::group::{self, finite_group, rename_value};
use dive_symbolic::symmetry::permuted::{self, Permuted};
use dive_symbolic::{Error, Limits, fixture, search};
use serde_json::json;

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

const BODIES: &str = include_str!("fixtures/permuted-bodies.json");

const PACKET: &str = r"---- MODULE PacketRoles ----
EXTENDS TLC
CONSTANTS Senders, Receivers, Preferred
VARIABLES last, messages
Packets == [sender : Senders, receiver : Receivers]
TypeInvariant == last \in Packets /\ messages \subseteq Packets
Init == INIT
Next == \E s \in SENDERS, r \in Receivers :
          /\ last' = [sender |-> s, receiver |-> r]
          /\ messages' = messages \cup {last}
Empty == messages = {}
OnlyPreferred == last.sender = Preferred
====
";

const INIT: &str = r"/\ last \in Packets /\ messages = {}";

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

fn model(name: &str) -> serde_json::Value {
    json!({ "model": name })
}

fn models(names: &[&str]) -> serde_json::Value {
    json!({ "set": names.iter().map(|name| model(name)).collect::<Vec<_>>() })
}

fn symmetry(atoms: &[&str], maps: &[&[usize]]) -> Symmetry {
    Symmetry {
        atoms: atoms.iter().map(|&atom| atom.to_owned()).collect(),
        maps: maps.iter().map(|map| map.to_vec()).collect(),
    }
}

/// `Permutations(Senders) \cup Permutations(Receivers)`, as the exporter
/// writes it: not the full group of the four values.
fn both() -> Symmetry {
    symmetry(
        &["p", "q", "a", "b"],
        &[&[1, 0, 2, 3], &[0, 1, 3, 2], &[1, 0, 3, 2]],
    )
}

/// `Permutations(Senders)`: a full group, refused for the record domains.
fn one() -> Symmetry {
    symmetry(&["p", "q"], &[&[1, 0]])
}

/// A `PacketRoles` document: `init` and `senders` replace the placeholders.
fn packet(
    init: &str,
    senders: &str,
    invariants: &[&str],
    symmetry: Option<Symmetry>,
) -> Outcome<SymbolicInput> {
    let source = PACKET.replace("INIT", init).replace("SENDERS", senders);
    let ir = lower(&source)?;
    let invariants = invariants
        .iter()
        .map(|name| {
            Ok(NamedExpr {
                name: (*name).to_owned(),
                expr: body(&ir, name)?,
            })
        })
        .collect::<Outcome<Vec<_>>>()?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: vec![
            Constant::Value(models(&["p", "q"])),
            Constant::Value(models(&["a", "b"])),
            Constant::Value(model("p")),
        ],
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants,
        next: body(&ir, "Next")?,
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

fn bind_doc(
    manager: &mut Manager,
    doc: &SymbolicInput,
    order_by_path: bool,
    single_partition: bool,
) -> Result<Bound, Error> {
    let request = Request {
        input: doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path,
        single_partition,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    bind::step(manager, &request, &Limits::default())
}

fn refusal<T>(result: Result<T, Error>) -> Outcome<String> {
    match result {
        Err(Error::Refusal(reason)) => Ok(reason),
        Err(other) => Err(format!("expected a refusal, got {other:?}")),
        Ok(_) => Err("expected a refusal, got a result".to_owned()),
    }
}

/// The search row of a bound model, as JSON.
fn check(manager: &mut Manager, bound: &mut Bound) -> Outcome<serde_json::Value> {
    let limits = Limits::default();
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(&ir, manager, &mut bound.model, &*bound.dialect, &limits);
    let (row, _) = search::step(&mut cx).map_err(text)?;
    serde_json::from_str(&row.dumps().map_err(text)?).map_err(|e| e.to_string())
}

fn permutations(bound: &Bound) -> Outcome<&permuted::Permutations> {
    bound
        .dialect
        .as_any()
        .downcast_ref::<Permuted>()
        .map(Permuted::permutations)
        .ok_or_else(|| format!("bound as {}", bound.dialect.kind()))
}

/// Every order of `0..size`.
fn arrangements(size: usize) -> Vec<Vec<usize>> {
    let Some(last) = size.checked_sub(1) else {
        return vec![Vec::new()];
    };
    let mut all = Vec::new();
    for shorter in arrangements(last) {
        for at in 0..=last {
            let mut longer = shorter.clone();
            longer.insert(at, last);
            all.push(longer);
        }
    }
    all
}

/// Four and three interchangeable values make 144 permutations of seven.
#[test]
fn a_group_is_limited_by_its_permutations() -> Outcome<()> {
    let maps = arrangements(4)
        .iter()
        .flat_map(|four| {
            arrangements(3).into_iter().map(|three| {
                let shifted = three.into_iter().map(|at| at + 4);
                four.iter().copied().chain(shifted).collect()
            })
        })
        .collect();
    let atoms = ["a", "b", "c", "d", "e", "f", "g"]
        .map(str::to_owned)
        .into();
    let group = finite_group(&Symmetry { atoms, maps }).map_err(text)?;
    assert_eq!(group.permutations.len(), 144);
    Ok(())
}

#[test]
fn finite_group_refusals_in_order() -> Outcome<()> {
    let cases: [(Symmetry, &str); 7] = [
        (
            symmetry(&["p"], &[]),
            "expected two or more distinct symmetry atoms",
        ),
        (
            Symmetry {
                atoms: ["a", "b", "c", "d", "e", "f", "g"]
                    .map(str::to_owned)
                    .into(),
                maps: arrangements(7),
            },
            "symmetry group exceeds 720 permutations",
        ),
        (
            symmetry(&["p", "p"], &[&[1, 0]]),
            "expected two or more distinct symmetry atoms",
        ),
        (
            symmetry(&["p", "q"], &[&[1, 1]]),
            "invalid finite permutation",
        ),
        (
            symmetry(&["p", "q"], &[&[1, 0, 2]]),
            "invalid finite permutation",
        ),
        // Two disjoint transpositions without their product.
        (
            symmetry(&["p", "q", "a", "b"], &[&[1, 0, 2, 3], &[0, 1, 3, 2]]),
            "configured permutations do not form a group",
        ),
        // A 3-cycle without its square.
        (
            symmetry(&["p", "q", "r"], &[&[1, 2, 0]]),
            "configured permutations do not form a group",
        ),
    ];
    for (declaration, expected) in cases {
        assert_eq!(
            refusal(finite_group(&declaration))?,
            expected,
            "{declaration:?}"
        );
    }
    Ok(())
}

#[test]
fn finite_group_lists_every_element_and_least_generators() -> Outcome<()> {
    let group = finite_group(&both()).map_err(text)?;
    assert_eq!(
        group.permutations,
        [
            vec![0, 1, 2, 3],
            vec![0, 1, 3, 2],
            vec![1, 0, 2, 3],
            vec![1, 0, 3, 2]
        ]
    );
    assert_eq!(group.generators, [vec![0, 1, 3, 2], vec![1, 0, 2, 3]]);
    // The full group of three values: two generators, the identity listed
    // or not.
    let full = finite_group(&symmetry(
        &["x", "y", "z"],
        &[
            &[0, 1, 2],
            &[0, 2, 1],
            &[1, 0, 2],
            &[1, 2, 0],
            &[2, 0, 1],
            &[2, 1, 0],
        ],
    ))
    .map_err(text)?;
    assert_eq!(full.permutations.len(), 6);
    assert_eq!(full.generators, [vec![0, 2, 1], vec![1, 0, 2]]);
    assert_eq!(group::inverse(&[1, 2, 0]), Some(vec![2, 0, 1]));
    assert_eq!(group::inverse(&[1, 1]), None);
    let mapping = full.mapping(&[1, 2, 0]);
    assert_eq!(mapping.get(&"x".to_owned()).map(String::as_str), Some("y"));
    assert_eq!(mapping.get(&"z".to_owned()).map(String::as_str), Some("x"));
    Ok(())
}

#[test]
fn rename_value_moves_model_values_only() -> Result<(), dive_symbolic::Error> {
    let mapping: OrderedMap<String, String> =
        [("p".to_owned(), "q".to_owned())].into_iter().collect();
    let p = Key::Model("p".to_owned());
    let q = Key::Model("q".to_owned());
    assert_eq!(rename_value(&p, &mapping)?, q);
    assert_eq!(rename_value(&q, &mapping)?, q);
    let record = Key::Record(vec![
        ("p".to_owned(), p.clone()),
        (
            "inner".to_owned(),
            Key::Record(vec![("x".to_owned(), p.clone())]),
        ),
    ]);
    assert_eq!(
        rename_value(&record, &mapping)?,
        Key::Record(vec![
            ("p".to_owned(), q.clone()),
            (
                "inner".to_owned(),
                Key::Record(vec![("x".to_owned(), q.clone())])
            ),
        ])
    );
    // A tuple's components are renamed, also inside a record.
    let tuple = Key::Tuple(vec![p.clone(), Key::Int(1)]);
    assert_eq!(
        rename_value(&Key::Record(vec![("t".to_owned(), tuple)]), &mapping)?,
        Key::Record(vec![(
            "t".to_owned(),
            Key::Tuple(vec![q.clone(), Key::Int(1)])
        )])
    );
    // A set's members are renamed and sorted again.
    assert_eq!(
        rename_value(&Key::Subset(vec![p.clone(), Key::Int(1)]), &mapping)?,
        Key::Subset(vec![q.clone(), Key::Int(1)])
    );
    // Strings, integers, Booleans and padding stay fixed, as in the Python
    // engine.
    for fixed in [
        Key::Str("p".to_owned()),
        Key::Int(1),
        Key::Bool(true),
        Key::Padding(3),
    ] {
        assert_eq!(rename_value(&fixed, &mapping)?, fixed);
    }
    Ok(())
}

#[test]
fn record_domains_bind_permuted_with_orbit_counts() -> Outcome<()> {
    // (symmetry, order_by_path, single_partition, distinct, generated, depth)
    let cases = [
        (both(), false, false, 16, 68, 5),
        (both(), true, false, 16, 68, 5),
        (both(), false, true, 16, 68, 5),
        (one(), false, false, 32, 132, 5),
    ];
    for (declaration, order_by_path, single_partition, distinct, generated, depth) in cases {
        let doc = packet(INIT, "Senders", &["TypeInvariant"], Some(declaration))?;
        let mut manager = Manager::new(&Limits::default()).map_err(text)?;
        let mut bound =
            bind_doc(&mut manager, &doc, order_by_path, single_partition).map_err(text)?;
        assert_eq!(bound.dialect.kind(), "permuted");
        assert!(bound.model.symmetry);
        assert!(bound.model.doc.symmetry.is_some());
        // The identity renames nothing; every other element renames bits.
        let sizes: Vec<usize> = permutations(&bound)?
            .values()
            .map(OrderedMap::len)
            .collect();
        assert_eq!(sizes.first(), Some(&0));
        assert!(sizes.iter().skip(1).all(|&size| size > 0));
        let row = check(&mut manager, &mut bound)?;
        assert_eq!(row["verdict"], "success");
        assert_eq!(
            (&row["distinct"], &row["generated"], &row["depth"]),
            (&json!(distinct), &json!(generated), &json!(depth)),
            "{order_by_path} {single_partition}"
        );
    }
    Ok(())
}

#[test]
fn permuted_counterexample() -> Outcome<()> {
    let doc = packet(INIT, "Senders", &["TypeInvariant", "Empty"], Some(both()))?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let mut bound = bind_doc(&mut manager, &doc, false, false).map_err(text)?;
    let row = check(&mut manager, &mut bound)?;
    assert_eq!(row["verdict"], "invariant-violation");
    assert_eq!(row["depth"], 2);
    assert_eq!(row["ending"]["name"], "Empty");
    Ok(())
}

#[test]
fn asymmetric_models_are_refused_in_order() -> Outcome<()> {
    let preferred = r"/\ last \in Packets /\ last.sender = Preferred /\ messages = {}";
    let cases = [
        (
            INIT,
            "Senders",
            &["TypeInvariant", "OnlyPreferred"][..],
            "asymmetric Init, constraint or invariant",
        ),
        (
            preferred,
            "Senders",
            &["TypeInvariant"][..],
            "asymmetric Init, constraint or invariant",
        ),
        (
            INIT,
            "{Preferred}",
            &["TypeInvariant"][..],
            "asymmetric action witnesses",
        ),
    ];
    for (init, senders, invariants, expected) in cases {
        let doc = packet(init, senders, invariants, Some(both()))?;
        let mut manager = Manager::new(&Limits::default()).map_err(text)?;
        assert_eq!(
            refusal(bind_doc(&mut manager, &doc, false, false))?,
            expected
        );
    }
    // A domain the group does not map onto itself.
    let source = r"---- MODULE Asymmetric ----
EXTENDS TLC
CONSTANTS Full, Partial
VARIABLE f
TypeInvariant == f \in [Partial -> SUBSET {}]
Init == f = [k \in Partial |-> {}]
Next == UNCHANGED f
====
";
    let ir = lower(source)?;
    let doc = SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: vec![
            Constant::Value(models(&["a", "b"])),
            Constant::Value(models(&["a"])),
        ],
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: vec![NamedExpr {
            name: "TypeInvariant".to_owned(),
            expr: body(&ir, "TypeInvariant")?,
        }],
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: Some(symmetry(&["a", "b"], &[&[1, 0]])),
        ir,
    };
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    assert_eq!(
        refusal(bind_doc(&mut manager, &doc, false, false))?,
        "asymmetric finite index domain or scalar alphabet"
    );
    // A group the exporter would not write: the source model asks for value
    // permutation and the permuted model refuses the group.
    let doc = packet(
        INIT,
        "Senders",
        &["TypeInvariant"],
        Some(symmetry(
            &["p", "q", "a", "b"],
            &[&[1, 0, 2, 3], &[0, 1, 3, 2]],
        )),
    )?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    assert_eq!(
        refusal(bind_doc(&mut manager, &doc, false, false))?,
        "configured permutations do not form a group"
    );
    Ok(())
}

/// A bound `PacketRoles` model under `Both` with a context for `body`.
fn with_bound<T>(body: impl FnOnce(&mut Cx<'_>, &Bound) -> Outcome<T>) -> Outcome<T> {
    let doc = packet(INIT, "Senders", &["TypeInvariant"], Some(both()))?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut bound = bind_doc(&mut manager, &doc, false, false).map_err(text)?;
    let reference = bind_doc(&mut manager, &doc, false, false).map_err(text)?;
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(
        &ir,
        &mut manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
    );
    body(&mut cx, &reference)
}

fn swap_senders() -> OrderedMap<String, String> {
    [
        ("p".to_owned(), "q".to_owned()),
        ("q".to_owned(), "p".to_owned()),
    ]
    .into_iter()
    .collect()
}

#[test]
fn bit_permutation_refuses_a_layout_the_renaming_does_not_close() -> Outcome<()> {
    with_bound(|cx, _| {
        let mapping = swap_senders();
        let layout = cx.model.layout.clone();
        let renamed = permuted::bit_permutation(cx, &mapping).map_err(text)?;
        assert!(!renamed.is_empty());
        // `last` is one scalar field over the four packets, and `messages`
        // one membership bit per packet.
        let scalar = layout
            .iter()
            .find(|(_, leaf)| leaf.choices.is_some())
            .map(|(path, _)| path.clone())
            .ok_or("no scalar field")?;
        // A membership bit whose image comes after it in the layout.
        let image_of = |path: &Vec<Key>| {
            let mut image = vec![path[0].clone()];
            for key in &path[1..] {
                image.push(rename_value(key, &mapping)?);
            }
            Ok::<_, dive_symbolic::Error>(image)
        };
        let (member, image) = layout
            .iter()
            .filter(|(path, leaf)| leaf.choices.is_none() && path.len() > 1)
            .filter_map(|(path, _)| Some((path.clone(), image_of(path).ok()?)))
            .find(|(path, image)| layout.position(image) > layout.position(path))
            .ok_or("no membership field")?;
        assert_ne!(image, member);

        // The image of a membership bit is missing.
        cx.model.layout = layout.clone();
        cx.model.layout.remove(&image);
        assert_eq!(
            refusal(permuted::bit_permutation(cx, &mapping))?,
            "finite coordinate domain is not closed under symmetry"
        );
        // The image has another width.
        cx.model.layout = layout.clone();
        if let Some(leaf) = cx.model.layout.get_mut(&image) {
            leaf.bits.push(Bit(0));
        }
        assert_eq!(
            refusal(permuted::bit_permutation(cx, &mapping))?,
            "unequal permuted scalar widths"
        );
        // A membership bit's image is a scalar.
        cx.model.layout = layout.clone();
        if let Some(leaf) = cx.model.layout.get_mut(&image) {
            leaf.choices = Some(vec![Key::Bool(false), Key::Bool(true)]);
        }
        assert_eq!(
            refusal(permuted::bit_permutation(cx, &mapping))?,
            "unequal permuted field types"
        );
        // A scalar alphabet that is not closed: one packet replaced.
        cx.model.layout = layout.clone();
        if let Some(leaf) = cx.model.layout.get_mut(&scalar)
            && let Some(choices) = &mut leaf.choices
            && let Some(first) = choices.first_mut()
        {
            *first = Key::Str("elsewhere".to_owned());
        }
        assert_eq!(
            refusal(permuted::bit_permutation(cx, &mapping))?,
            "finite scalar alphabet is not closed under symmetry"
        );
        cx.model.layout = layout;
        Ok(())
    })
}

#[test]
fn counts_refuse_a_set_the_group_does_not_close() -> Outcome<()> {
    with_bound(|cx, _| {
        // One state: the identity fixes it, the swaps of senders or of
        // receivers move it, so the Burnside sums are not multiples of 4.
        let point: Vec<(Bit, bool)> = cx.model.variables().map(|bit| (bit, false)).collect();
        let state = cx.manager.cube(&point).map_err(text)?;
        let initial_generated = cx.model.initial_generated.clone();
        assert_eq!(
            refusal(dialect::counts(cx, &state, true, &initial_generated))?,
            "incomplete symmetry orbits"
        );
        // Without symmetry the base counts apply.
        let counts = dialect::counts(cx, &state, false, &initial_generated).map_err(text)?;
        assert_eq!(counts.distinct, 1u8.into());
        Ok(())
    })
}

#[test]
fn same_encoding_needs_the_same_group() -> Outcome<()> {
    with_bound(|cx, reference| {
        // Another model kind is never the same encoding.
        let base = Bound {
            model: reference.model.clone(),
            dialect: Box::new(Base),
        };
        assert!(!dialect::same_encoding_and_admission(cx, &base).map_err(text)?);
        // Another group is not either.
        let other = Bound {
            model: reference.model.clone(),
            dialect: Box::new(Permuted::default()),
        };
        assert!(!dialect::same_encoding_and_admission(cx, &other).map_err(text)?);
        // The same group defers to the base body (multi-revision recheck).
        assert!(dialect::same_encoding_and_admission(cx, reference).map_err(text)?);
        Ok(())
    })
}

#[test]
fn replay_fixtures_equal_export_replay() -> Outcome<()> {
    let file: serde_json::Value = serde_json::from_str(BODIES).map_err(|e| e.to_string())?;
    let entries = file["models"].as_array().ok_or("no models")?;
    assert_eq!(entries.len(), 2);
    for entry in entries {
        let id = entry["id"].as_str().ok_or("no id")?;
        let declaration = match id {
            "packet-both" => both(),
            "packet-one-order-by-path" => one(),
            other => return Err(format!("no configuration for {other}")),
        };
        let flags: Vec<&str> = entry["flags"]
            .as_array()
            .ok_or("no flags")?
            .iter()
            .filter_map(serde_json::Value::as_str)
            .collect();
        let doc = packet(INIT, "Senders", &["TypeInvariant"], Some(declaration))?;
        let limits = Limits::default();
        let mut manager = Manager::new(&limits).map_err(text)?;
        let mut bound = bind_doc(
            &mut manager,
            &doc,
            flags.contains(&"--order-by-path"),
            flags.contains(&"--single-partition"),
        )
        .map_err(text)?;
        assert_eq!(bound.dialect.kind(), "permuted", "{id}");
        let ir = Arc::clone(&bound.model.doc.ir);
        let mut cx = Cx::new(
            &ir,
            &mut manager,
            &mut bound.model,
            &*bound.dialect,
            &limits,
        );
        let exported = fixture::export(&mut cx).map_err(text)?;
        let rust: serde_json::Value =
            serde_json::from_str(&pyjson::dumps_with(&exported, Style::COMPACT).map_err(text)?)
                .map_err(|e| e.to_string())?;
        assert_eq!(rust, entry["body"], "{id}");
        let keys: Vec<&String> = rust.as_object().ok_or("no object")?.keys().collect();
        let expected: Vec<&String> = entry["body"].as_object().ok_or("no body")?.keys().collect();
        assert_eq!(keys, expected, "{id}");
    }
    Ok(())
}

/// A set field wider than refinement keeps whole, over two symmetric senders.
const WIDE_MAIL: &str = r"---- MODULE WideMail ----
EXTENDS Naturals
CONSTANTS Senders
VARIABLE mail
TypeInvariant == mail \subseteq [key : 0..199, from : Senders]
Init == mail = {[key |-> 0, from |-> s] : s \in Senders}
Next == UNCHANGED mail
====
";

fn bind_learned(
    manager: &mut Manager,
    doc: &SymbolicInput,
    learned: &[dive_symbolic::error::Coord],
) -> Result<Bound, Error> {
    let request = Request {
        input: doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path: false,
        single_partition: false,
        learned: Some(learned),
        direct_induction: false,
        defer_escapes: false,
    };
    bind::step(manager, &request, &Limits::default())
}

/// Under value-permutation symmetry a learned member brings its images:
/// one member of Init's orbit narrows the field to the whole orbit.
#[test]
fn refinement_binds_every_image_of_a_learned_member() -> Outcome<()> {
    let ir = lower(WIDE_MAIL)?;
    let doc = SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: false,
        constants: vec![Constant::Value(models(&["p", "q"]))],
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: vec![NamedExpr {
            name: "TypeInvariant".to_owned(),
            expr: body(&ir, "TypeInvariant")?,
        }],
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: Some(one()),
        ir,
    };
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let grown = match bind_learned(&mut manager, &doc, &[]) {
        Err(Error::Grow(grown)) => grown,
        Err(other) => return Err(format!("expected growth, got {other:?}")),
        Ok(_) => return Err("expected growth, got a bound model".to_owned()),
    };
    assert_eq!(grown.len(), 2, "{grown:?}");
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let mut bound = bind_learned(&mut manager, &doc, &grown[..1]).map_err(text)?;
    let row = check(&mut manager, &mut bound)?;
    assert_eq!(row["verdict"], json!("success"), "{row}");
    assert_eq!(row["distinct"], json!(1), "{row}");
    Ok(())
}

/// A symmetric leader whose counter leaves `0..2` from a reached state.
const LEADER: &str = r"---- MODULE Leader ----
EXTENDS Naturals
CONSTANTS Procs, First
VARIABLES leader, n
TypeInvariant == leader \in Procs /\ n \in 0..2
Init == leader \in Procs /\ n = 0
Next == \E p \in Procs : leader' = p /\ n' = STEP
====
";

fn leader(step: &str, symmetry: Option<Symmetry>) -> Outcome<SymbolicInput> {
    let ir = lower(&LEADER.replace("STEP", step))?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: false,
        constants: vec![
            Constant::Value(models(&["p", "q"])),
            Constant::Value(models(&["p"])),
        ],
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: vec![NamedExpr {
            name: "TypeInvariant".to_owned(),
            expr: body(&ir, "TypeInvariant")?,
        }],
        next: body(&ir, "Next")?,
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

fn bind_deferring(manager: &mut Manager, doc: &SymbolicInput) -> Result<Bound, Error> {
    let request = Request {
        input: doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: true,
    };
    bind::step(manager, &request, &Limits::default())
}

/// The permuted route defers an escape as the bind without symmetry does,
/// and refuses one that the symmetry does not preserve.
#[test]
fn value_permutation_defers_a_symmetric_escape() -> Outcome<()> {
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let bound = bind_deferring(&mut manager, &leader("(n + 1) % 3", Some(one()))?).map_err(text)?;
    permutations(&bound)?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    for group in [None, Some(one())] {
        let deferred = bind_deferring(&mut manager, &leader("n + 1", group)?).map_err(text)?;
        assert!(
            deferred.model.has_invalid(&manager),
            "the escape is deferred"
        );
    }
    let step = "IF leader \\in First THEN n + 1 ELSE n";
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let reason = refusal(bind_deferring(&mut manager, &leader(step, Some(one()))?))?;
    assert_eq!(reason, "asymmetric assignment outside finite layout");
    Ok(())
}

#[test]
fn direct_permuted_binding_rejects_action_constraints() -> Outcome<()> {
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut doc = packet(INIT, "Senders", &["TypeInvariant"], Some(both()))?;
    doc.action_constraints.push(body(&doc.ir, "Empty")?);
    let request = Request {
        input: &doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    let standard = refusal(bind::step(&mut manager, &request, &limits))?;
    let direct = refusal(permuted::bind(&mut manager, &request, &limits))?;
    assert!(standard.contains("ACTION_CONSTRAINT"));
    assert_eq!(direct, standard);
    Ok(())
}
