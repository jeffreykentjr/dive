//! The Dialect audit (slices K8a and K8b).
//!
//! The Python engine specialized `SourceModel` by subclassing. [`OVERRIDES`]
//! is the frozen list of every member a subclass of `SourceModel` overrode
//! (methods and class attributes, constructors aside) and says where each one
//! lives in Rust: a hook of `dive_symbolic::dialect::Dialect`, or the
//! whole-values model, which is not a dialect. The tests check that every
//! hook exists in the trait with its dispatcher, that every hook serves an
//! override, and that every hook is asked on the base path outside
//! `dialect.rs`.
//!
//! `replay_tiny_binds_to_the_python_fixture` binds `ReplayTiny` through the
//! whole pipeline and compares its replay fixture with
//! `scripts/symbolic/fixtures/replay-tiny.json`, the full-fragment control
//! of slice K8b.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use dive_ir::ExprId;
use dive_symbolic::bdd::Manager;
use dive_symbolic::bind::{self, Request};
use dive_symbolic::input::{Constant, InputFormat, NamedExpr, SymbolicInput, Symmetry};
use dive_symbolic::model::Cx;
use dive_symbolic::pyjson::{self, Style};
use dive_symbolic::{Error, Limits, fixture};
use serde_json::json;

/// Where an overridden Python member lives in Rust.
#[derive(Clone, Copy, Debug)]
enum Home {
    /// A hook of the `Dialect` trait, and the free function of `dialect.rs`
    /// that asks it before the base body (`None` when the base path asks
    /// `cx.dialect` itself: the flags, and `eval`, whose dispatcher is
    /// `eval::eval`).
    Hook {
        hook: &'static str,
        dispatcher: Option<&'static str>,
    },
    /// The whole-values model. `FiniteValueModel` never runs
    /// `SourceModel.__init__`: it has its own manager and evaluator, and
    /// Rust ports it as `whole::Model`. The file is where the member's body
    /// goes.
    Whole(&'static str),
}

const fn hook(hook: &'static str) -> Home {
    Home::Hook {
        hook,
        dispatcher: Some(hook),
    }
}

const fn direct(hook: &'static str) -> Home {
    Home::Hook {
        hook,
        dispatcher: None,
    }
}

/// Every member a subclass of `SourceModel` overrides, by class.
const OVERRIDES: &[(&str, &str, Home)] = &[
    // test_fragment.py's instrumented models.
    // orbit_proof.py
    (
        "FiniteProof",
        "literal",
        Home::Hook {
            hook: "admits_unbound_constants",
            dispatcher: Some("constant"),
        },
    ),
    ("FiniteProof", "eval", direct("eval")),
    ("FiniteProof", "same", hook("same")),
    ("FiniteProof", "pair_exclusion", direct("pair_exclusion")),
    ("FiniteProof", "record_initial", hook("record_initial")),
    // finite_values.py
    ("FiniteValueModel", "node", Home::Whole("src/whole/eval.rs")),
    (
        "FiniteValueModel",
        "branches",
        Home::Whole("src/whole/branches.rs"),
    ),
    (
        "FiniteValueModel",
        "decode",
        Home::Whole("src/whole/search.rs"),
    ),
    (
        "FiniteValueModel",
        "check",
        Home::Whole("src/whole/search.rs"),
    ),
    // check_named_induction.py
    ("InductionModel", "layout_escape", hook("layout_escape")),
    ("InductionModel", "eval", direct("eval")),
    ("InductionModel", "branches", hook("branches")),
    // bounded_path.py
    ("PathModel", "layout_escape", hook("layout_escape")),
    ("PathModel", "layout_types", hook("layout_types")),
    (
        "PathModel",
        "structural_sequences",
        direct("structural_sequences"),
    ),
    // engine.py
    (
        "PermutedModel",
        "defers_partials",
        direct("defers_partials"),
    ),
    ("PermutedModel", "counts", hook("counts")),
    (
        "PermutedModel",
        "same_encoding_and_admission",
        hook("same_encoding_and_admission"),
    ),
    // property_proof.py
    (
        "PropertyModel",
        "cluster_record_fields",
        direct("cluster_record_fields"),
    ),
    ("PropertyModel", "layout_types", hook("layout_types")),
    ("PropertyModel", "layout_escape", hook("layout_escape")),
    (
        "PropertyModel",
        "layout_expression",
        hook("layout_expression"),
    ),
    ("PropertyModel", "complete_layout", hook("complete_layout")),
    ("PropertyModel", "cache_mark", direct("cache_mark")),
    ("PropertyModel", "cache_rewind", direct("cache_rewind")),
    ("PropertyModel", "eval", direct("eval")),
    ("PropertyModel", "static_set", hook("static_set")),
    ("PropertyModel", "member_domain", hook("member_domain")),
    ("PropertyModel", "initial_choices", hook("initial_choices")),
    ("PropertyModel", "bindings", hook("bindings")),
    ("PropertyModel", "boolean", hook("boolean")),
    ("PropertyModel", "encode", hook("encode")),
    ("PropertyModel", "decode", hook("decode")),
    ("PropertyModel", "witness", hook("witness")),
    ("PropertyModel", "build_initial", hook("build_initial")),
    ("PropertyModel", "branches", hook("branches")),
];

/// The hooks that are not overrides: the model kind, the downcast, and two
/// with no Python counterpart: where an error came from, and whether a large
/// product `Init` may be built as a predicate
/// (`fixtures/declared/K4.toml` `large-product-init`).
const NOT_OVERRIDES: &[&str] = &["kind", "as_any", "left_by", "initial_predicate"];

fn crate_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
}

fn identifier(text: &str) -> &str {
    let end = text
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .unwrap_or(text.len());
    &text[..end]
}

fn table() -> BTreeSet<(String, String)> {
    OVERRIDES
        .iter()
        .map(|&(class, member, _)| (class.to_owned(), member.to_owned()))
        .collect()
}

/// The text of `pub trait Dialect { ... }`.
fn trait_body(dialect: &str) -> Result<&str, String> {
    let start = dialect
        .find("pub trait Dialect {")
        .ok_or("no `pub trait Dialect` in dialect.rs")?;
    let end = dialect[start..]
        .find("\n}\n")
        .ok_or("unterminated `pub trait Dialect`")?;
    Ok(&dialect[start..start + end])
}

/// The hooks the trait declares, by name.
fn trait_hooks(dialect: &str) -> Result<BTreeSet<String>, String> {
    Ok(trait_body(dialect)?
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("fn "))
        .map(|rest| identifier(rest).to_owned())
        .collect())
}

/// Every Rust source of the crate except `dialect.rs`, concatenated.
fn engine_sources(dir: &Path, out: &mut String) -> Result<(), String> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|error| format!("{}: {error}", dir.display()))?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            engine_sources(&path, out)?;
        } else if path.extension().is_some_and(|ext| ext == "rs")
            && !path.ends_with("src/dialect.rs")
        {
            out.push_str(&read(&path)?);
            out.push('\n');
        }
    }
    Ok(())
}

#[test]
fn the_table_lists_each_override_once() {
    assert_eq!(
        table().len(),
        OVERRIDES.len(),
        "OVERRIDES lists a (class, member) twice"
    );
}

#[test]
fn every_hook_is_declared_and_dispatched() -> Result<(), String> {
    let dialect = read(&crate_dir().join("src/dialect.rs"))?;
    let hooks = trait_hooks(&dialect)?;
    let mut errors = Vec::new();
    for &(class, member, home) in OVERRIDES {
        match home {
            Home::Hook { hook, dispatcher } => {
                if !hooks.contains(hook) {
                    errors.push(format!("{class}.{member}: no hook `{hook}` in Dialect"));
                }
                if let Some(function) = dispatcher {
                    let asks = format!("dialect.{hook}(");
                    let declared = dialect.contains(&format!("\npub fn {function}("));
                    if !declared || !dialect.contains(&asks) {
                        errors.push(format!(
                            "{class}.{member}: dialect.rs has no `pub fn {function}` asking `{asks}`"
                        ));
                    }
                }
            }
            Home::Whole(file) => {
                if !crate_dir().join(file).is_file() {
                    errors.push(format!("{class}.{member}: no file {file}"));
                }
            }
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

#[test]
fn every_hook_serves_an_override() -> Result<(), String> {
    let dialect = read(&crate_dir().join("src/dialect.rs"))?;
    let used: BTreeSet<&str> = OVERRIDES
        .iter()
        .filter_map(|&(_, _, home)| match home {
            Home::Hook { hook, .. } => Some(hook),
            Home::Whole(_) => None,
        })
        .chain(NOT_OVERRIDES.iter().copied())
        .collect();
    let orphans: Vec<String> = trait_hooks(&dialect)?
        .into_iter()
        .filter(|hook| !used.contains(hook.as_str()))
        .collect();
    if orphans.is_empty() {
        Ok(())
    } else {
        Err(format!("hooks no Python override needs: {orphans:?}"))
    }
}

#[test]
fn every_hook_has_a_base_path_call_site() -> Result<(), String> {
    let mut sources = String::new();
    engine_sources(&crate_dir().join("src"), &mut sources)?;
    let mut errors = Vec::new();
    let mut checked = BTreeSet::new();
    for &(_, _, home) in OVERRIDES {
        let Home::Hook { hook, dispatcher } = home else {
            continue;
        };
        if !checked.insert(hook) {
            continue;
        }
        let called = sources.contains(&format!("dialect.{hook}("))
            || dispatcher
                .is_some_and(|function| sources.contains(&format!("dialect::{function}(")));
        if !called {
            errors.push(format!("hook `{hook}` has no call site outside dialect.rs"));
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

/// `ReplayTiny`, the full fragment in one model: a function-valued and a
/// set-valued variable, index symmetry, a `Cardinality` constraint and a
/// parameterized action.
const REPLAY_TINY: &str = include_str!("../../../scripts/symbolic/fixtures/ReplayTiny.tla");

/// `export_replay.py`'s fixture of `ReplayTiny`.
const REPLAY_TINY_FIXTURE: &str =
    include_str!("../../../scripts/symbolic/fixtures/replay-tiny.json");

/// `ReplayTiny.cfg` as the exporter reads it.
fn replay_tiny() -> Result<SymbolicInput, String> {
    let analysis = dive_sema::analyze_source(
        "ReplayTiny.tla",
        REPLAY_TINY,
        &dive_sema::Options::default(),
    );
    let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
    let body = |name: &str| -> Result<ExprId, String> {
        ir.root_def(name)
            .map(|def| ir.def(def).body)
            .ok_or_else(|| format!("no {name}"))
    };
    let procs = ["p1", "p2", "p3"];
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: false,
        constants: vec![Constant::Value(json!({
            "set": procs.iter().map(|name| json!({ "model": name })).collect::<Vec<_>>()
        }))],
        action_constraints: Vec::new(),
        constraints: vec![body("Bound")?],
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body("Init")?,
        invariants: vec![NamedExpr {
            name: "TypeInvariant".to_owned(),
            expr: body("TypeInvariant")?,
        }],
        next: body("Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: Some(Symmetry {
            atoms: procs.iter().map(|&name| name.to_owned()).collect(),
            maps: vec![
                vec![0, 2, 1],
                vec![1, 0, 2],
                vec![1, 2, 0],
                vec![2, 0, 1],
                vec![2, 1, 0],
            ],
        }),
        ir,
    })
}

#[test]
fn replay_tiny_binds_to_the_python_fixture() -> Result<(), String> {
    let text = |error: Error| format!("{error:?}");
    let doc = replay_tiny()?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let request = Request {
        input: &doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    let mut bound = bind::step(&mut manager, &request, &limits).map_err(text)?;
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(
        &ir,
        &mut manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
    );
    let exported = fixture::export(&mut cx).map_err(text)?;
    let rust = pyjson::dumps_with(&exported, Style::COMPACT).map_err(text)?;
    // The fixture without what is not the bind's: the header (`format`,
    // `model`, `engine` with the Python package and timings, `schedule`)
    // before `levels`, and the search's `expected` before `nodes`. Compared
    // as text, so the key order and the number formatting count too.
    let python = REPLAY_TINY_FIXTURE.trim_end();
    let levels = python
        .find("\"levels\":")
        .ok_or("replay-tiny.json has no levels")?;
    let expected = python
        .find(",\"expected\":")
        .ok_or("replay-tiny.json has no expected")?;
    let nodes = python[expected..]
        .find(",\"nodes\":")
        .map(|at| expected + at)
        .ok_or("replay-tiny.json has no nodes after expected")?;
    let body = format!("{{{}{}", &python[levels..expected], &python[nodes..]);
    if rust == body {
        Ok(())
    } else {
        Err(format!(
            "the Rust fixture differs:\n{rust}\nexpected:\n{body}"
        ))
    }
}
