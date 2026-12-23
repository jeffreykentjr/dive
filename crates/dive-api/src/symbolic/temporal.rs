//! Temporal plans for the symbolic engine (spike): Core's planner and tableau,
//! exported as plain data over the exported specification.

use std::sync::Arc;

use dive_eval::{Evaluator, Scope, SlotView};
use dive_ir::{Ir, LocalRef, Slot};
use dive_liveness::formula::{self, AtomKind};
use dive_liveness::plan::AtomTest;
use dive_symbolic::temporal as out;

use super::{ExportError, rejected, unsupported};

fn slots(ev: &Evaluator, ir: &Ir, scope: &Scope) -> Result<Vec<(u32, out::Binding)>, ExportError> {
    let mut found = Vec::new();
    let frame = ir.def(scope.def()).frame.len();
    for i in 0..frame {
        let i = u32::try_from(i).map_err(|e| super::internal(e.to_string()))?;
        let binding = match ev.scope_slot(
            scope,
            LocalRef {
                up: 0,
                slot: Slot(i),
            },
        ) {
            SlotView::Unset => continue,
            SlotView::Value(v) => out::Binding::Value(
                dive_trace::value_json::to_json(&v, ev.options().ctx).map_err(unsupported)?,
            ),
            SlotView::Lazy(expr, inner) => out::Binding::Lazy(expr, slots(ev, ir, &inner)?),
            other => return Err(unsupported(format!("temporal atom scope {other:?}"))),
        };
        found.push((i, binding));
    }
    Ok(found)
}

fn condition((nodes, root): &(Vec<formula::Node>, usize)) -> Result<out::Cond, ExportError> {
    let nodes = nodes
        .iter()
        .map(|node| {
            Ok(match node {
                formula::Node::Bool(b) => out::Node::Bool(*b),
                formula::Node::Atom(a) => out::Node::Atom(a.index),
                formula::Node::Not(c) => out::Node::Not(*c),
                formula::Node::And(cs) => out::Node::And(cs.clone()),
                formula::Node::Or(cs) => out::Node::Or(cs.clone()),
                _ => return Err(super::internal("temporal operator in a condition")),
            })
        })
        .collect::<Result<_, ExportError>>()?;
    Ok(out::Cond { nodes, root: *root })
}

fn conditions(
    list: &[(Vec<formula::Node>, usize)],
) -> Result<Vec<out::Cond>, ExportError> {
    list.iter().map(condition).collect()
}

/// The plans of the configured temporal properties, bound over `ir`.
pub(super) fn plan(
    ir: &Arc<Ir>,
    cfg: &dive_config::ModelConfig,
    binding: &dive_model::BindOptions,
    orbits: bool,
) -> Result<Vec<out::Property>, ExportError> {
    if orbits || cfg.properties.is_empty() {
        return Ok(Vec::new());
    }
    let m = dive_model::bind_reachable(ir.clone(), cfg, binding)
        .map_err(|e| rejected(format!("{e:?}")))?;
    let limits = formula::Limits::default();
    let mut found = Vec::new();
    for property in m.property_claims() {
        let started = std::time::Instant::now();
        let note = |what: &str| {
            dive_symbolic::temporal::spike_note(&format!("T+{:.1}s plan {what}", started.elapsed().as_secs_f64()));
        };
        note(&property.name);
        let plan = dive_liveness::plan::lower_violation(&m, &property.pred, limits)
            .map_err(|e| unsupported(e.to_string()))?;
        note("lowered");
        let split = formula::split(&plan.formula, limits).map_err(|e| unsupported(e.to_string()))?;
        note("split");
        let atoms = plan
            .atoms
            .iter()
            .map(|atom| {
                Ok(out::Atom {
                    action: atom.kind == AtomKind::Action,
                    test: match atom.test {
                        AtomTest::Predicate => out::Test::Predicate,
                        AtomTest::Enabled { sub } => out::Test::Enabled(sub),
                        AtomTest::NegatedEnabled { action } => out::Test::NegatedEnabled(action),
                        AtomTest::Nonstuttering { sub } => out::Test::Nonstuttering(sub),
                    },
                    expr: atom.pred.expr,
                    slots: slots(&m.evaluator, &m.ir, &atom.pred.scope)?,
                })
            })
            .collect::<Result<Vec<_>, ExportError>>()?;
        let components = split
            .components
            .iter()
            .map(|c| {
                Ok(out::Component {
                    nodes: c
                        .tableau
                        .nodes
                        .iter()
                        .map(|n| out::TableauNode {
                            literals: n
                                .literals
                                .iter()
                                .map(|l| (l.atom.index, l.positive))
                                .collect(),
                            successors: n.successors.clone(),
                            fulfilled: n.fulfilled.clone(),
                        })
                        .collect(),
                    roots: c.tableau.roots.clone(),
                    promises: c.tableau.promise_count,
                    alternatives: c
                        .alternatives
                        .iter()
                        .map(|a| {
                            Ok(out::Alternative {
                                always: conditions(&a.always)?,
                                recurring: conditions(&a.recurring)?,
                            })
                        })
                        .collect::<Result<_, ExportError>>()?,
                })
            })
            .collect::<Result<_, ExportError>>()?;
        let pairs = split
            .pairs
            .iter()
            .map(|(p, q)| Ok((condition(p)?, condition(q)?)))
            .collect::<Result<_, ExportError>>()?;
        dive_symbolic::temporal::spike_note(&format!(
            "temporal plan {}: {} atoms, {} pairs",
            property.name,
            plan.atoms.len(),
            split.pairs.len()
        ));
        found.push(out::Property {
            name: property.name.clone(),
            atoms,
            components,
            pairs,
        });
    }
    Ok(found)
}
