//! Temporal plans for the symbolic engine: Core's planner and tableau,
//! exported as plain data over the exported specification. A refinement
//! claim with an initial predicate is split by the original binder. Its
//! temporal atoms follow the same substitutions as the safety predicates.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use dive_eval::{Evaluator, Scope, SlotView};
use dive_ir::{Arg, DeclId, DefId, Expr, ExprId, Ir, LocalRef, OpRef, Slot};
use dive_liveness::analyze;
use dive_liveness::formula::{self, AtomKind};
use dive_liveness::plan::{AtomTest, PredicateAtom};
use dive_symbolic::temporal as out;

use super::unknowns::Merged;
use super::{ExportError, unsupported};

/// The instances an expression is evaluated under, the outermost first.
type Around = Vec<ExprId>;

/// Where an expression of an atom is evaluated.
#[derive(Clone, PartialEq, Eq)]
enum Place {
    /// Outside every instance.
    Root,
    /// Under these instances, nested, the outermost first.
    Instance(Around),
    /// Under others each time. The expression has no single form.
    Several,
}

/// The place of each expression one atom is evaluated from.
type Places = HashMap<ExprId, Place>;

/// Records where `scope` evaluates `expr`.
fn under(ev: &Evaluator, scope: &Scope, expr: ExprId, found: &mut Places) {
    let place = if scope.has_substitutions() {
        ev.scope_instances(scope)
            .map_or(Place::Several, Place::Instance)
    } else {
        Place::Root
    };
    found
        .entry(expr)
        .and_modify(|known| {
            if *known != place {
                *known = Place::Several;
            }
        })
        .or_insert(place);
}

fn slots(
    ev: &Evaluator,
    ir: &Ir,
    scope: &Scope,
    places: &mut Places,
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
                under(ev, &inner, expr, places);
                out::Binding::Lazy(expr, slots(ev, ir, &inner, places)?)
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

/// Visits the expressions `atom` is evaluated from.
fn parts(
    atom: &mut out::Atom,
    visit: &mut impl FnMut(&mut ExprId) -> Result<(), ExportError>,
) -> Result<(), ExportError> {
    visit(&mut atom.expr)?;
    match &mut atom.test {
        out::Test::Enabled(Some(expr))
        | out::Test::NegatedEnabled(expr)
        | out::Test::Nonstuttering(expr)
        | out::Test::Mapped(expr) => visit(expr)?,
        out::Test::Predicate | out::Test::Enabled(None) => {}
    }
    visit_slots(&mut atom.slots, visit)
}

/// As [`parts`], with the values of the instance's own variables.
fn expressions(
    atom: &mut out::Atom,
    visit: &mut impl FnMut(&mut ExprId) -> Result<(), ExportError>,
) -> Result<(), ExportError> {
    parts(atom, visit)?;
    atom.own
        .iter_mut()
        .try_for_each(|own| visit(&mut own.value))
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

pub(super) fn mixed(
    m: &dive_model::Model,
    specification: Option<&str>,
    ir: &mut Ir,
) -> Result<Mixed, ExportError> {
    if m.implied_temporals.is_empty() {
        return Ok(Mixed::default());
    }
    // The exported specification has the instances written out, and does not
    // tell which of its questions about enabledness that changed.
    let merged = super::unknowns::merged(m, specification);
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
    // The planner includes the behavior's fairness atoms in each claim. TLC
    // reads their `ENABLED` by the names of the variables (D-027).
    let assumed = m
        .temporals
        .iter()
        .any(|a| reads_enclosing_instance(m, a.pred.expr));
    let tlc = m.evaluator.options().is_tlc();
    if assumed && tlc {
        return Err(unsupported("temporal refinement under instance fairness"));
    }
    let claims = names
        .iter()
        .zip(m.implied_temporals.iter().map(|p| &p.pred));
    // The plans write each variable of an instance as what it is bound to.
    let mut places = Vec::new();
    mixed.plans = lower(m, claims, merged, &mut places)?;
    let mut places = places.into_iter();
    let mut writer = Writer {
        m,
        ir,
        written: HashMap::new(),
        own: HashMap::new(),
        renamed: m.ir.renamed(),
    };
    for (property, role) in mixed.plans.iter_mut().zip(&m.implied_temporals) {
        for atom in &mut property.atoms {
            let found = Found {
                places: places
                    .next()
                    .ok_or_else(|| super::internal("temporal atom places"))?,
                // Never interpret the behavior's atoms under an instance of
                // the property instead.
                fallback: (!assumed).then(|| vec![role.pred.location]),
            };
            if tlc {
                refuse_joined(atom, merged)?;
            } else {
                writer.map(atom, merged, &found)?;
            }
            expressions(atom, &mut |expr| {
                *expr = writer.write(*expr, &found)?;
                mixed.roots.push(*expr);
                Ok(())
            })?;
        }
    }
    Ok(mixed)
}

/// Where an atom's expressions are evaluated.
struct Found {
    places: Places,
    /// The instance of one whose place names none.
    fallback: Option<Around>,
}

impl Found {
    /// Whether `expr` is evaluated under `around` and no other instance.
    fn names(&self, expr: ExprId, around: &Around) -> bool {
        matches!(self.places.get(&expr), Some(Place::Instance(found)) if found == around)
    }
}

/// Writes the substitution each atom was found under around its parts.
struct Writer<'a> {
    m: &'a dive_model::Model,
    ir: &'a mut Ir,
    /// Each part under each substitution, and whether its place names that.
    written: HashMap<(Around, ExprId, bool), ExprId>,
    /// The innermost of these instances with variables of its own.
    own: HashMap<Around, (Around, Vec<out::Own>)>,
    /// The declarations that each instance binds to the root's own.
    renamed: BTreeSet<DeclId>,
}

impl Writer<'_> {
    /// The instances that `expr` reads a binding of, with those around them.
    /// `None` when it reads none.
    fn instance(&self, expr: ExprId, found: &Found) -> Result<Option<Around>, ExportError> {
        // An expression past the model's own is written already.
        if expr.index() >= self.m.ir.nodes().len() || !reads_enclosing_instance(self.m, expr) {
            return Ok(None);
        }
        match (found.places.get(&expr), &found.fallback) {
            (Some(Place::Instance(around)), _) | (_, Some(around)) => Ok(Some(around.clone())),
            // A module that the root and an instance both extend reads its
            // constants here as the root's own.
            (Some(Place::Root), None) => Ok(None),
            _ => Err(unsupported(SUBSTITUTION)),
        }
    }

    fn write(&mut self, expr: ExprId, found: &Found) -> Result<ExprId, ExportError> {
        match self.instance(expr, found)? {
            Some(around) => self.wrap(&around, expr, found.names(expr, &around)),
            None => Ok(expr),
        }
    }

    /// `expr` under the substitutions `around`. One whose place does not name
    /// those instances, as `named` says, must be reached from them directly.
    fn wrap(&mut self, around: &Around, expr: ExprId, named: bool) -> Result<ExprId, ExportError> {
        let key = (around.clone(), expr, named);
        if let Some(&written) = self.written.get(&key) {
            return Ok(written);
        }
        let mut wrapped = expr;
        for &instance in around.iter().rev() {
            let (next, inner) = if named {
                self.ir.under_substitution(instance, wrapped)
            } else {
                self.ir.with_substitution(instance, wrapped)
            }
            .ok_or_else(|| unsupported(SUBSTITUTION))?;
            *self.ir = next;
            wrapped = inner;
        }
        self.written.insert(key, wrapped);
        Ok(wrapped)
    }

    /// `around` with the innermost instance's own state, whose values are read
    /// under the instances around it.
    fn own(&mut self, around: &Around) -> Result<(Around, Vec<out::Own>), ExportError> {
        if let Some(own) = self.own.get(around) {
            return Ok(own.clone());
        }
        let mut wrappers = around.clone();
        let own = wrappers
            .pop()
            .and_then(|innermost| self.ir.with_own_state(innermost))
            .ok_or_else(|| unsupported(SUBSTITUTION))?;
        *self.ir = own.ir;
        let state = own
            .state
            .into_iter()
            .map(|v| {
                Ok(out::Own {
                    var: v.var,
                    name: v.name,
                    value: self.wrap(&wrappers, v.value, true)?,
                })
            })
            .collect::<Result<_, ExportError>>()?;
        wrappers.push(own.wrapper);
        let own = (wrappers, state);
        self.own.insert(around.clone(), own.clone());
        Ok(own)
    }

    /// Whether the innermost instance of `around` binds a variable to anything
    /// but the variable that its module shares with the root.
    fn renames(&self, around: &Around) -> bool {
        let Some(Expr::Subst { bindings, .. }) = around.last().map(|e| self.m.ir.expr(*e)) else {
            return false;
        };
        bindings.iter().any(|binding| {
            self.m.ir.decl(binding.decl).variable && !self.renamed.contains(&binding.decl)
        })
    }

    /// Prepares an atom found under one instance, itself nested or not. A question about
    /// enabledness that writing the instance out would change is asked of the
    /// instance's own state, if that keeps its unknowns apart. A step is read
    /// on its successor, since the action may assign no variable of the model.
    fn map(
        &mut self,
        atom: &mut out::Atom,
        merged: &Merged,
        found: &Found,
    ) -> Result<(), ExportError> {
        let mut around = None;
        let mut single = true;
        parts(atom, &mut |expr| {
            if let Some(instance) = self.instance(*expr, found)? {
                // A scope with a binding evaluated on entry names none.
                single &= (found.names(*expr, &instance)
                    || !instance
                        .iter()
                        .any(|e| reads_enclosing_instance(self.m, *e)))
                    && *around.get_or_insert_with(|| instance.clone()) == instance;
            }
            Ok(())
        })?;
        let Some(around) = around else {
            return refuse_joined(atom, merged);
        };
        if !single {
            return refuse_joined(atom, merged);
        }
        let action = match atom.test {
            out::Test::Enabled(_) => atom.expr,
            out::Test::NegatedEnabled(action) => action,
            out::Test::Nonstuttering(sub) => {
                // Only the walk of an action reads these two. It is right
                // where writing the instance out keeps the unknowns apart.
                let walked = !merged.actions.contains(&atom.expr)
                    && reaches(&self.m.ir, atom.expr, |node| {
                        matches!(node, Expr::StepBox { .. } | Expr::Cdot(..))
                    });
                if self.renames(&around) && !walked {
                    atom.test = out::Test::Mapped(sub);
                }
                return Ok(());
            }
            out::Test::Predicate | out::Test::Mapped(_) => return Ok(()),
        };
        if !atom.merged || merged.unowned.contains(&action) {
            return refuse_joined(atom, merged);
        }
        let (wrapper, state) = self.own(&around)?;
        atom.own = state;
        atom.merged = false;
        parts(atom, &mut |expr| {
            if self.instance(*expr, found)?.is_some() {
                *expr = self.wrap(&wrapper, *expr, found.names(*expr, &around))?;
            }
            Ok(())
        })
    }
}

/// Refuses a question that no update of one field answers.
fn refuse_joined(atom: &out::Atom, merged: &Merged) -> Result<(), ExportError> {
    let action = match atom.test {
        out::Test::NegatedEnabled(action) => action,
        _ => atom.expr,
    };
    if atom.merged && merged.joined.contains(&action) {
        return Err(unsupported(out::MERGED));
    }
    Ok(())
}

const SUBSTITUTION: &str = "unsupported temporal refinement substitution";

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
        let mut atoms = self.plans.iter_mut().flat_map(|p| &mut p.atoms);
        let written = atoms.try_for_each(|atom| {
            expressions(atom, &mut |expr| {
                *expr = exported.written.get(expr).copied().unwrap_or(*expr);
                if super::reaches_substitution(m, &exported.ir, *expr) {
                    let why = exported.unspecialized.as_ref();
                    return Err(unsupported(
                        why.map_or_else(|| SUBSTITUTION.to_owned(), ToString::to_string),
                    ));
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
    lower(&m, claims, &Merged::default(), &mut Vec::new())
}

/// TLC reads such a name by the instance's own variables (D-027).
const CAPTURED: &str = "ENABLED, WF or SF that reads the next state through an argument or LET name, inside an instance that renames a variable, under --compat=tlc; the default profile can answer it";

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

/// `atom` over the source model, and where its expressions are evaluated.
fn lower_atom(
    m: &dive_model::Model,
    atom: &PredicateAtom,
    merged: &Merged,
) -> Result<(out::Atom, Places), ExportError> {
    let mut places = Places::new();
    let (mut test, mut expr) = asked(&m.ir, atom);
    if let (out::Test::Predicate, &Expr::Enabled(action), false) =
        (test, m.ir.expr(expr), m.evaluator.options().is_tlc())
        && merged.asked.contains(&expr)
    {
        under(&m.evaluator, &atom.pred.scope, action, &mut places);
        (test, expr) = (out::Test::Enabled(None), action);
    }
    let scope = &atom.pred.scope;
    under(&m.evaluator, scope, expr, &mut places);
    match test {
        out::Test::Enabled(Some(e))
        | out::Test::NegatedEnabled(e)
        | out::Test::Nonstuttering(e)
        | out::Test::Mapped(e) => under(&m.evaluator, scope, e, &mut places),
        out::Test::Predicate | out::Test::Enabled(None) => {}
    }
    let mut slots = slots(&m.evaluator, &m.ir, scope, &mut places)?;
    let exact = |e: &mut ExprId| {
        if Merged::reached(&m.ir, *e, &merged.captured) {
            return Err(unsupported(CAPTURED));
        }
        if Merged::reached(&m.ir, *e, &merged.asked) {
            return Err(unsupported(out::MERGED));
        }
        Ok(())
    };
    // `expr` is the whole `~ENABLED A`, of which only `A` is read.
    let mut question = match test {
        out::Test::NegatedEnabled(action) if !m.evaluator.options().is_tlc() => action,
        _ => expr,
    };
    exact(&mut question)?;
    visit_slots(&mut slots, &mut { exact })?;
    let asks = matches!(test, out::Test::Enabled(_) | out::Test::NegatedEnabled(_));
    let atom = out::Atom {
        merged: asks && merged.actions.contains(&question),
        action: atom.kind == AtomKind::Action,
        test,
        expr,
        slots,
        own: Vec::new(),
    };
    Ok((atom, places))
}

fn lower<'a>(
    m: &dive_model::Model,
    claims: impl IntoIterator<Item = (&'a String, &'a dive_model::Pred)>,
    merged: &Merged,
    places: &mut Vec<Places>,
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
                let (atom, found) = lower_atom(m, atom, merged)?;
                places.push(found);
                Ok(atom)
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
