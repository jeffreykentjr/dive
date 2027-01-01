//! Actions that are `LET` operators applied with constant arguments (#1757).
//!
//! TLC's `getActions` splits `LET Step(d) == ... IN Step(1) \/ Step(2)` into
//! one action per application, each evaluated in the operator's frame inside
//! the frames around it. Core runs such a role with those frames, so its body
//! reads the bound variables, `LET` values and other `LET` operators around
//! it. A role handed to the compiler without its frames is still refused by
//! name.
#![allow(clippy::expect_used, reason = "small pinned source controls")]

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::Arc;

use dive_api::{CheckRequest, ExitConvention, check_file};
use dive_core::{Handoff, Opts, Role, Semantics, Store};
use dive_value::Ctx;

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/let-operator-roles/specifications")
        .join(name)
        .join(format!("{name}.tla"))
}

fn check(name: &str, tlc: bool) -> serde_json::Value {
    let file = fixture(name);
    let request = CheckRequest {
        file: file.clone(),
        config: Some(file.with_extension("cfg")),
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        compat_tlc: tlc,
        ..CheckRequest::default()
    };
    check_file(&request)
        .expect("check")
        .to_json_with_exit_convention(ExitConvention::Tlc)
}

#[test]
fn split_let_operators_are_checked_in_their_frames() {
    for tlc in [false, true] {
        // The counts are the TLC golden's.
        let report = check("LetOperatorRoles", tlc);
        assert_eq!(report["verdict"], "success", "{tlc}: {report}");
        assert_eq!(report["statistics"]["distinct"], 20, "{tlc}: {report}");
        assert_eq!(report["statistics"]["generated"], 65, "{tlc}: {report}");
        assert_eq!(report["statistics"]["depth"], 6, "{tlc}: {report}");
        let report = check("LetOperatorRolesBad", tlc);
        assert_eq!(report["verdict"], "invariant-violation", "{tlc}: {report}");
        assert_eq!(report["property"], "Inv", "{tlc}: {report}");
        assert_eq!(report["statistics"]["distinct"], 6, "{tlc}: {report}");
        assert_eq!(report["statistics"]["generated"], 13, "{tlc}: {report}");
        assert_eq!(report["statistics"]["depth"], 3, "{tlc}: {report}");
    }
}

/// The one shape still refused: a role whose definition is a `LET` operator
/// but which carries none of the frames around it. Splitting always supplies
/// them; only a caller building a [`Role`] by hand can omit them.
#[test]
fn a_nested_role_without_its_frames_is_refused_by_name() {
    let source = std::fs::read_to_string(fixture("LetOperatorRoles")).expect("pinned source");
    let analysis = dive_sema::analyze_source(
        "LetOperatorRoles.tla",
        &source,
        &dive_sema::Options::default(),
    );
    assert!(analysis.accepted(), "{analysis:?}");
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let step = ir
        .defs()
        .iter()
        .position(|def| def.name == "Step")
        .map(|index| dive_ir::DefId(u32::try_from(index).expect("small IR")))
        .expect("the LET operator Step");
    assert_ne!(ir.def(step).depth, 0, "Step is nested");
    let init = ir.root_def("Init").expect("Init");
    let handoff = Handoff {
        ir: &ir,
        ctx: Ctx::dive(),
        action_composition: true,
        constants: vec![None; ir.consts().len()],
        redirects: HashMap::new(),
        std_redirects: HashMap::new(),
        precomputed: HashMap::new(),
        overrides: HashSet::new(),
        deferred: std::collections::BTreeSet::new(),
        unevaluated: std::collections::BTreeSet::new(),
        startup_evaluator: None,
        constant_parts: None,
        startup_control: None,
        java_time: None,
        assumptions: Vec::new(),
        init: vec![Role {
            name: "Init".into(),
            expr: ir.def(init).body,
            def: init,
            slots: Vec::new(),
            outer: Vec::new(),
            substs: Vec::new(),
        }],
        next: vec![Role {
            name: "Step".into(),
            expr: ir.def(step).body,
            def: step,
            slots: vec![(dive_ir::Slot(0), dive_value::Value::Int(1))],
            outer: Vec::new(),
            substs: Vec::new(),
        }],
        invariants: Vec::new(),
        constraints: Vec::new(),
        action_constraints: Vec::new(),
        implied_inits: Vec::new(),
        implied_actions: Vec::new(),
        check_deadlock: false,
        symmetry: Vec::new(),
        view: None,
    };
    let store = Arc::new(Store::with_semantics(true, Semantics::default()));
    let error = dive_core::compile(&handoff, store, Opts::default())
        .map(|_| ())
        .expect_err("a frameless nested role is refused");
    assert_eq!(error.message(), "a role inside a LET or LAMBDA (M0 core)");
}
