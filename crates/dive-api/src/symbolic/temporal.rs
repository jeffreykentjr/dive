//! Temporal plans for the symbolic engine: Core's planner and tableau,
//! exported as plain data over the exported specification. A refinement
//! claim with an initial predicate is split by the original binder. Its
//! temporal atoms follow the same substitutions as the safety predicates.

use std::collections::HashSet;
use std::sync::Arc;

use dive_eval::{Evaluator, Scope, SlotView};
use dive_ir::{Arg, DefId, Expr, ExprId, Ir, LocalRef, OpRef, Slot};
use dive_liveness::analyze;
use dive_liveness::formula::{self, AtomKind};
use dive_liveness::plan::{AtomTest, PredicateAtom};
use dive_symbolic::temporal as out;

use super::unknowns::Merged;
use super::{ExportError, unsupported};

/// The instance each planned expression was found under, where the scope it
/// is evaluated in names exactly one.
type Instances = std::collections::HashMap<ExprId, Option<ExprId>>;

/// Records the instance `scope` evaluates `expr` under. An expression found
/// under two different ones has no single form.
fn under(ev: &Evaluator, scope: &Scope, expr: ExprId, found: &mut Instances) {
    if scope.has_substitutions() {
        let instance = ev.scope_instance(scope);
        found
            .entry(expr)
            .and_modify(|known| {
                if *known != instance {
                    *known = None;
                }
            })
            .or_insert(instance);
    }
}

fn slots(
    ev: &Evaluator,
    ir: &Ir,
    scope: &Scope,
    instances: &mut Instances,
) -> Result<Vec<(u32, out::Binding)>, ExportError> {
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
            SlotView::Lazy(expr, inner) => {
                under(ev, &inner, expr, instances);
                out::Binding::Lazy(expr, slots(ev, ir, &inner, instances)?)
            }
            _ => {
                return Err(unsupported(
                    "a temporal property inside an operator with an operator argument",
                ));
            }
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

/// The symbolic export adds shared expression nodes for instance
/// substitutions. Keep that graph out of the source evaluator. Lower a
/// mixed claim on the original model and specialize its atoms together
/// with the initial and step predicates checked by the safety search.
#[derive(Default)]
pub(super) struct Mixed {
    plans: Vec<out::Property>,
    pub(super) roots: Vec<ExprId>,
    /// Whether the claims cannot be planned over the exported specification.
    required: bool,
    /// Why the claims were not planned over the source model.
    refusal: Option<ExportError>,
}

fn visit_slots(
    bindings: &mut [(u32, out::Binding)],
    visit: &mut impl FnMut(&mut ExprId) -> Result<(), ExportError>,
) -> Result<(), ExportError> {
    for (_, binding) in bindings {
        if let out::Binding::Lazy(expr, inner) = binding {
            visit(expr)?;
            visit_slots(inner, visit)?;
        }
    }
    Ok(())
}

fn expressions(
    property: &mut out::Property,
    mut visit: impl FnMut(&mut ExprId) -> Result<(), ExportError>,
) -> Result<(), ExportError> {
    for atom in &mut property.atoms {
        visit(&mut atom.expr)?;
        match &mut atom.test {
            out::Test::Enabled(Some(expr))
            | out::Test::NegatedEnabled(expr)
            | out::Test::Nonstuttering(expr) => visit(expr)?,
            out::Test::Predicate | out::Test::Enabled(None) => {}
        }
        visit_slots(&mut atom.slots, &mut visit)?;
    }
    Ok(())
}

// A configured definition redirect can also make the exported IR share a
// body between two definitions. Plan direct temporal claims before that
// rewrite, using the source evaluator that already knows the redirects.
// Leave instance specialization on its established route.
fn redirected(m: &dive_model::Model) -> bool {
    // The source body alone does not reveal an instance introduced by
    // a replacement. Check each resolved target, including constant
    // operators used by a redirected definition.
    let mut changed = false;
    let instance = |d| super::reaches_substitution(m, &m.ir, m.ir.def(d).body);
    for id in (0..m.ir.defs().len()).filter_map(|i| u32::try_from(i).ok().map(dive_ir::DefId)) {
        let target = m.evaluator.redirected(id);
        if target != id {
            if instance(target) {
                return false;
            }
            changed = true;
        }
    }
    if !changed {
        return false;
    }
    for &decl in m.ir.consts() {
        if let Some(id) = m.ir.decl(decl).constant
            && let Some(dive_eval::ConstBinding::Def(d)) = m.evaluator.constant_binding(id)
            && instance(m.evaluator.redirected(d))
        {
            return false;
        }
    }
    !m.temporals
        .iter()
        .chain(&m.implied_temporals)
        .chain(&m.configured_properties)
        .any(|p| super::reaches_substitution(m, &m.ir, p.pred.expr))
}

/// What evaluating `root` reaches: whether `found` accepts one of its nodes.
pub(super) fn reaches(ir: &Ir, root: ExprId, found: impl Fn(&Expr) -> bool) -> bool {
    let mut seen = HashSet::new();
    let mut exprs = vec![root];
    while let Some(e) = exprs.pop() {
        if seen.insert(e) {
            let node = ir.expr(e);
            if found(node) {
                return true;
            }
            successors(ir, node, &mut |e| exprs.push(e));
        }
    }
    false
}

/// The children of `node` and the bodies of the definitions it uses.
pub(super) fn successors(ir: &Ir, node: &Expr, visit: &mut dyn FnMut(ExprId)) {
    let mut body = |d: DefId| {
        let def = ir.def(d);
        if def.std.is_none() {
            visit(def.body);
        }
    };
    match node {
        Expr::Def(d) => body(*d),
        Expr::Let { defs, .. } => defs.iter().copied().for_each(&mut body),
        _ => {}
    }
    for reference in node.op_refs() {
        if let OpRef::Def(d) = reference {
            body(*d);
        }
    }
    node.for_each_child(visit);
}

/// Whether a predicate the search evaluates, or a temporal claim, reads an
/// instance substitution. The exported specification writes each one out and
/// shares what does not change, so the source evaluator cannot bind it.
fn instanced(m: &dive_model::Model) -> bool {
    let named = [
        &m.invariants,
        &m.implied_actions,
        &m.temporals,
        &m.implied_temporals,
    ];
    named
        .into_iter()
        .flatten()
        .map(|p| p.pred.expr)
        .chain(m.init.iter().map(|p| p.pred.expr))
        .chain(m.next.iter().map(|p| p.expr))
        .any(|e| super::reaches_substitution(m, &m.ir, e))
}

/// Whether evaluating `root` reads a substituted declaration that no
/// instance `root` itself enters binds: its value depends on the instance
/// `root` was found under.
fn reads_enclosing_instance(m: &dive_model::Model, root: ExprId) -> bool {
    let ir = &m.ir;
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![(root, std::collections::BTreeSet::new())];
    while let Some((e, bound)) = pending.pop() {
        let node = ir.expr(e);
        let mut defs = Vec::new();
        match node {
            Expr::SubstRef { decl, .. } if !bound.contains(decl) => return true,
            Expr::Def(d) => defs.push(*d),
            Expr::Let { defs: local, .. } => defs.extend(local.iter().copied()),
            Expr::Subst { bindings, body } => {
                let mut inner = bound.clone();
                for binding in bindings {
                    inner.insert(binding.decl);
                    match &binding.value {
                        Arg::Expr { expr, .. } => pending.push((*expr, bound.clone())),
                        Arg::Op {
                            op: OpRef::Subst(decl),
                            ..
                        } if !bound.contains(decl) => return true,
                        Arg::Op {
                            op: OpRef::Def(d), ..
                        } => defs.push(*d),
                        Arg::Op { .. } => {}
                    }
                }
                pending.push((*body, inner));
            }
            _ => {}
        }
        if !matches!(node, Expr::Subst { .. }) {
            for r in node.op_refs() {
                match r {
                    OpRef::Subst(decl) if !bound.contains(decl) => return true,
                    OpRef::Def(d) => defs.push(*d),
                    _ => {}
                }
            }
            node.for_each_child(|child| pending.push((child, bound.clone())));
        }
        for d in defs {
            let def = ir.def(d);
            if def.std.is_none()
                && !(def.params.is_empty() && m.evaluator.is_value_override(d))
                && seen.insert((d, bound.clone()))
            {
                pending.push((def.body, bound.clone()));
            }
        }
    }
    false
}

pub(super) fn mixed(m: &dive_model::Model, ir: &mut Ir) -> Result<Mixed, ExportError> {
    if m.implied_temporals.is_empty() {
        return Ok(Mixed::default());
    }
    // The exported specification has the instances written out, and does not
    // tell which of its questions about enabledness that changed.
    let merged = super::unknowns::merged(m);
    let required = !m.implied_inits.is_empty()
        || redirected(m)
        || !merged.asked.is_empty()
        || !merged.captured.is_empty();
    if !required && !instanced(m) {
        return Ok(Mixed::default());
    }
    let mut next = ir.clone();
    match source_plans(m, &merged, &mut next) {
        Ok(mut mixed) => {
            *ir = next;
            mixed.required = required;
            Ok(mixed)
        }
        Err(error) if required => Err(error),
        // The exported specification may still be one the binder accepts.
        Err(error) => Ok(Mixed::refused(error)),
    }
}

/// The plans of the temporal claims over the source model, with each atom
/// found under an instance wrapped in that instance's substitution in `ir`.
fn source_plans(m: &dive_model::Model, merged: &Merged, ir: &mut Ir) -> Result<Mixed, ExportError> {
    let mut mixed = Mixed::default();
    let names = m.implied_temporal_action_names();
    if names.len() != m.implied_temporals.len() {
        return Err(super::internal("temporal refinement origins"));
    }
    // The planner includes the behavior's fairness atoms in each claim.
    // Never interpret them under an instance of the property instead.
    if m.temporals
        .iter()
        .any(|a| reads_enclosing_instance(m, a.pred.expr))
    {
        return Err(unsupported("temporal refinement under instance fairness"));
    }
    let claims = names
        .iter()
        .zip(m.implied_temporals.iter().map(|p| &p.pred));
    // The plans write each variable of an instance as what it is bound to.
    let mut instances = Instances::new();
    mixed.plans = lower(m, claims, merged, &mut instances)?;
    for (property, role) in mixed.plans.iter_mut().zip(&m.implied_temporals) {
        let mut wrappers = std::collections::HashMap::<ExprId, ExprId>::new();
        expressions(property, |expr| {
            if let Some(written) = wrappers.get(expr) {
                *expr = *written;
            } else if reads_enclosing_instance(m, *expr) {
                let instance = instances
                    .get(expr)
                    .copied()
                    .flatten()
                    .unwrap_or(role.pred.location);
                let (next, wrapped) = ir
                    .with_substitution(instance, *expr)
                    .ok_or_else(|| unsupported("unsupported temporal refinement substitution"))?;
                *ir = next;
                wrappers.insert(*expr, wrapped);
                *expr = wrapped;
            }
            mixed.roots.push(*expr);
            Ok(())
        })?;
    }
    Ok(mixed)
}

impl Mixed {
    fn refused(refusal: ExportError) -> Self {
        Self {
            refusal: Some(refusal),
            ..Self::default()
        }
    }

    pub(super) fn finish(
        mut self,
        m: &dive_model::Model,
        exported: &super::Exported,
        cfg: &dive_config::ModelConfig,
        binding: &dive_model::BindOptions,
        cancel: super::admission::Cancel<'_>,
    ) -> Result<Vec<out::Property>, ExportError> {
        if m.implied_temporals.is_empty() {
            return Ok(Vec::new());
        }
        if self.plans.is_empty() {
            // The source evaluator may not bind the exported specification,
            // whose expressions are shared. The refusal is then the source's.
            return plan(&exported.ir, cfg, binding, cancel).map_err(|error| match self.refusal {
                Some(refusal) if dive_eval::validate_ir(&exported.ir).is_err() => refusal,
                _ => error,
            });
        }
        let written = self.plans.iter_mut().try_for_each(|property| {
            expressions(property, |expr| {
                *expr = exported.written.get(expr).copied().unwrap_or(*expr);
                if super::reaches_substitution(m, &exported.ir, *expr) {
                    return Err(unsupported("unsupported temporal refinement substitution"));
                }
                Ok(())
            })
        });
        match written {
            Ok(()) => Ok(self.plans),
            Err(error) if self.required => Err(error),
            Err(_) => plan(&exported.ir, cfg, binding, cancel),
        }
    }
}

/// The plans of the configured temporal properties, bound over `ir`.
fn plan(
    ir: &Arc<Ir>,
    cfg: &dive_config::ModelConfig,
    binding: &dive_model::BindOptions,
    cancel: super::admission::Cancel<'_>,
) -> Result<Vec<out::Property>, ExportError> {
    let m = super::admission::bind_reachable(ir.clone(), cfg, binding, cancel)?;
    let names = m.implied_temporal_action_names();
    let claims = m
        .property_claims()
        .iter()
        .filter(|property| names.contains(&property.name))
        .map(|property| (&property.name, &property.pred));
    lower(&m, claims, &Merged::default(), &mut Instances::new())
}

/// TLC reads such a name by the instance's own variables (D-027).
const CAPTURED: &str = "ENABLED, WF or SF that reads the next state through an argument or LET name, inside an instance that renames a variable, under --compat=tlc";

/// What `atom` asks, and of which expression. The planner keeps a written
/// `<<A>>_v`, as in `[]<><<A>>_v`, whole. It asks what `WF` and `SF` ask of a
/// step: whether it is an `A` step that changes `v`.
fn asked(ir: &Ir, atom: &PredicateAtom) -> (out::Test, ExprId) {
    let expr = atom.pred.expr;
    let test = match atom.test {
        AtomTest::Predicate => {
            if let Expr::StepAngle { action, sub } = ir.expr(expr) {
                return (out::Test::Nonstuttering(*sub), *action);
            }
            out::Test::Predicate
        }
        AtomTest::Enabled { sub } => out::Test::Enabled(sub),
        AtomTest::NegatedEnabled { action } => out::Test::NegatedEnabled(action),
        AtomTest::Nonstuttering { sub } => out::Test::Nonstuttering(sub),
    };
    (test, expr)
}

fn lower<'a>(
    m: &dive_model::Model,
    claims: impl IntoIterator<Item = (&'a String, &'a dive_model::Pred)>,
    merged: &Merged,
    instances: &mut Instances,
) -> Result<Vec<out::Property>, ExportError> {
    let limits = formula::Limits::default();
    let mut found = Vec::new();
    for (name, pred) in claims {
        let plan = dive_liveness::plan::lower_violation(m, pred, limits)
            .map_err(|e| unsupported(e.to_string()))?;
        let split =
            formula::split(&plan.formula, limits).map_err(|e| unsupported(e.to_string()))?;
        let atoms = plan
            .atoms
            .iter()
            .map(|atom| {
                let (test, mut expr) = asked(&m.ir, atom);
                let scope = &atom.pred.scope;
                under(&m.evaluator, scope, expr, instances);
                match test {
                    out::Test::Enabled(Some(e))
                    | out::Test::NegatedEnabled(e)
                    | out::Test::Nonstuttering(e) => under(&m.evaluator, scope, e, instances),
                    out::Test::Predicate | out::Test::Enabled(None) => {}
                }
                let mut slots = slots(&m.evaluator, &m.ir, scope, instances)?;
                let exact = |e: &mut ExprId| {
                    if Merged::reached(&m.ir, *e, &merged.captured) {
                        return Err(unsupported(CAPTURED));
                    }
                    if Merged::reached(&m.ir, *e, &merged.asked) {
                        return Err(unsupported(out::MERGED));
                    }
                    Ok(())
                };
                if matches!(test, out::Test::Enabled(_)) && merged.joined.contains(&expr) {
                    return Err(unsupported(out::MERGED));
                }
                exact(&mut expr)?;
                visit_slots(&mut slots, &mut { exact })?;
                Ok(out::Atom {
                    merged: matches!(test, out::Test::Enabled(_)) && merged.actions.contains(&expr),
                    action: atom.kind == AtomKind::Action,
                    test,
                    expr,
                    slots,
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
            // Core's rule for the properties a finite prefix refutes, and
            // TLC's exit status for them (D-055).
            refuted: if analyze::every_behavior_violates(m, &plan, limits) {
                out::Refuted::Always
            } else if m.temporals.is_empty() {
                out::Refuted::At(completing(&split))
            } else {
                out::Refuted::Never
            },
        });
    }
    Ok(found)
}

/// The nodes of each component at which a finite path completes the
/// violation, whatever follows it.
fn completing(split: &formula::Decomposed) -> Vec<Vec<usize>> {
    split
        .components
        .iter()
        .map(|component| {
            let unconditional = split.pairs.is_empty()
                && component
                    .alternatives
                    .iter()
                    .any(|a| a.always.is_empty() && a.recurring.is_empty());
            (0..component.tableau.nodes.len())
                .filter(|&node| {
                    unconditional && analyze::completes_violation(&component.tableau, node)
                })
                .collect()
        })
        .collect()
}
