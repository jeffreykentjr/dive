//! Temporal plans for the symbolic engine: Core's planner and tableau,
//! exported as plain data over the exported specification. The same binder
//! reads that specification again, so the planner's expressions are the
//! engine's.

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

fn conditions(list: &[(Vec<formula::Node>, usize)]) -> Result<Vec<out::Cond>, ExportError> {
    list.iter().map(condition).collect()
}

/// Initial, invariant and step conjuncts of a refinement claim are
/// checked by the safety search, including steps a constraint excludes.
/// Check every remaining conjunct under its configured property name.
fn claims<'a>(
    model: &'a dive_model::Model,
    original: &dive_model::Model,
) -> Result<Vec<(&'a String, &'a dive_model::Pred)>, ExportError> {
    let names = model.implied_temporal_action_names();
    if original.implied_inits.is_empty() {
        return Ok(model
            .property_claims()
            .iter()
            .filter(|p| names.contains(&p.name))
            .map(|p| (&p.name, &p.pred))
            .collect());
    }
    if names != original.implied_temporal_action_names()
        || names.len() != model.implied_temporals.len()
        || model
            .implied_temporals
            .iter()
            .any(|p| super::reaches_substitution(&model.ir, p.pred.expr))
    {
        return Err(unsupported("unsupported temporal refinement substitution"));
    }
    Ok(names
        .iter()
        .zip(model.implied_temporals.iter().map(|p| &p.pred))
        .collect())
}

/// The plans of the configured temporal properties, bound over `ir`.
pub(super) fn plan(
    ir: &Arc<Ir>,
    cfg: &dive_config::ModelConfig,
    binding: &dive_model::BindOptions,
    original: &dive_model::Model,
) -> Result<Vec<out::Property>, ExportError> {
    let m = dive_model::bind_reachable(ir.clone(), cfg, binding)
        .map_err(|e| rejected(format!("{e:?}")))?;
    let limits = formula::Limits::default();
    let mut found = Vec::new();
    for (name, pred) in claims(&m, original)? {
        let plan = dive_liveness::plan::lower_violation(&m, pred, limits)
            .map_err(|e| unsupported(e.to_string()))?;
        let split =
            formula::split(&plan.formula, limits).map_err(|e| unsupported(e.to_string()))?;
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
        found.push(out::Property {
            name: name.clone(),
            atoms,
            components,
            pairs,
        });
    }
    Ok(found)
}
