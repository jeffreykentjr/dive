//! Forward scheduling must preserve closure counts, depth and shortest witnesses.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::ExprId;
use dive_symbolic::probe::Silent;
use dive_symbolic::{InputFormat, Json, Limits, NamedExpr, Options, Session, SymbolicInput};

type Checked<T> = Result<T, Box<dyn std::error::Error>>;

const SOURCE: &str = r"---- MODULE Scheduled ----
EXTENDS Integers
VARIABLES x, marks
TypeInvariant == /\ x \in 0..31 /\ marks \subseteq 0..4
Init == /\ x = 0 /\ marks = {}
Next == \/ \E i \in 0..4 :
              /\ x # 31
              /\ x' = (x + 1) % 32
              /\ marks' = marks \cup {i}
        \/ UNCHANGED <<x, marks>>
Keep == x < 21
Safe == x < 15
====
";

fn input(checked: bool) -> Checked<SymbolicInput> {
    let analysis =
        dive_sema::analyze_source("Scheduled.tla", SOURCE, &dive_sema::Options::default());
    let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
    let body = |name: &str| -> Checked<ExprId> {
        Ok(ir
            .def(ir.root_def(name).ok_or_else(|| format!("no {name}"))?)
            .body)
    };
    let names = if checked {
        &["TypeInvariant", "Safe"][..]
    } else {
        &["TypeInvariant"][..]
    };
    let invariants = names
        .iter()
        .map(|&name| {
            Ok(NamedExpr {
                name: name.to_owned(),
                expr: body(name)?,
            })
        })
        .collect::<Checked<Vec<_>>>()?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: vec![body("Keep")?],
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body("Init")?,
        invariants,
        next: body("Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    })
}

#[test]
fn the_constrained_closure_has_the_same_counts_and_depth() -> Checked<()> {
    let input = input(false)?;
    let mut options = Options::default();
    let baseline = Session::new(Limits::default()).step(&input, &options, &mut Silent)?;
    assert_eq!(baseline.row.get("verdict"), Some(&Json::from("success")));
    assert_eq!(baseline.row.get("depth"), Some(&Json::from(21_u64)));
    assert!(baseline.finding.is_none());

    for threads in [1, 4] {
        options.image_threads = threads;
        options.adaptive_layers = true;
        let limits = Limits::default().with_node_budget(4_096);
        let got = Session::new(limits).step(&input, &options, &mut Silent)?;
        assert_eq!(got.row, baseline.row);
        assert!(got.finding.is_none());
    }
    Ok(())
}

#[test]
fn one_shot_and_retained_search_agree_on_the_shortest_witness() -> Checked<()> {
    let input = input(true)?;
    let mut options = Options::default();
    let baseline = Session::new(Limits::default()).step(&input, &options, &mut Silent)?;
    assert_eq!(baseline.row.get("depth"), Some(&Json::from(16_u64)));
    let trace = baseline.finding.ok_or("expected a baseline finding")?.trace;

    for threads in [1, 4] {
        options.image_threads = threads;
        options.adaptive_layers = true;
        let limits = Limits::default().with_node_budget(4_096);
        let got = Session::new(limits).step(&input, &options, &mut Silent)?;
        assert_eq!(got.row, baseline.row);
        assert_eq!(got.finding.ok_or("expected a finding")?.trace, trace);
    }
    Ok(())
}
