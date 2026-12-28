//! The `SPECIFICATION` shape check.
//!
//! A configuration that names a specification is admitted only when the
//! formula is `Init /\ [][Next]_v` with `v` covering every state variable,
//! conjoined with any number of state predicates and assumptions about whole
//! behaviors, such as `WF` and `SF`: an initial state satisfies every state
//! predicate, the implicit stutter preserves every state invariant, and TLC
//! checks the states without the assumptions.
//!
//! Ported from `scripts/symbolic/engine.py` (`check_specification`), with
//! its refusals in its order.

use std::collections::{BTreeSet, HashMap};

use dive_ir::{DefScope, Expr, ExprId, JunctionKind, Level, OpRef, QuantKind};

use crate::error::{Error, require};
use crate::eval;
use crate::eval::core::call;
use crate::model::{Assigned, Cx, Env};

/// Refuses a specification of any other shape.
///
/// # Errors
///
/// A refusal unless `name` is a top-level definition of the root module, its
/// body is `Init /\ [][A]_v`, possibly conjoined with other state predicates
/// and temporal assumptions,
/// with `A` the document's `Next`, and `v` is a
/// tuple of unprimed state variables, nested through definitions without
/// arguments, that names every state variable.
pub fn check_specification(cx: &mut Cx<'_>, name: &str) -> Result<(), Error> {
    let ir = cx.ir;
    // TLC resolves the name in the root module's context, which also holds
    // the definitions an unnamed `INSTANCE` imports under their own names.
    let Some(definition) = ir
        .root_def(name)
        .map(|id| ir.def(id))
        .filter(|def| matches!(def.scope, DefScope::TopLevel))
    else {
        return Err(Error::refusal("ambiguous specification definition"));
    };
    // TLC checks invariants and deadlock on the states of
    // `Init /\ [][Next]_v`, whatever else the specification assumes of
    // whole behaviors. Those trailing conjuncts are set aside.
    let Some(always) = always_conjunct(cx, definition.body, false, 0) else {
        return Err(Error::refusal("expected Init and a stuttering Next action"));
    };
    let Expr::Always(step) = &eval::node(ir, always)?.expr else {
        return Err(Error::refusal("expected always-action specification"));
    };
    let sub = match &eval::node(ir, *step)?.expr {
        Expr::StepBox { action, sub } if *action == cx.model.doc.next => *sub,
        _ => return Err(Error::refusal("unsupported stuttering action")),
    };
    let mut found = BTreeSet::new();
    variables(cx, sub, &mut found)?;
    let width = cx.model.names.len();
    require(
        found.len() == width && found.iter().all(|&var| var < width),
        "stuttering subscript omits variables",
    )
}

/// The conjunct `[][Next]_v` of a specification, once the others are set
/// aside: the state predicates, which the binding has joined into the
/// document's `Init`, and the temporal assumptions. The conjuncts are those
/// of a bulleted list or of nested binary conjunctions, such as
/// `Init /\ [][Next]_v /\ WF_v(Next)` or `Small /\ (Init /\ [][Next]_v)`. A
/// conjunct that names a definition is read as its body, as in
/// `LiveSpec == Spec /\ WF_v(Next)`.
///
/// `initial` tells whether an enclosing conjunction has a state predicate.
/// Where the formula has another shape, the answer is a conjunct that is
/// not `[][Next]_v`, or none.
fn always_conjunct(cx: &Cx<'_>, expr: ExprId, initial: bool, depth: usize) -> Option<ExprId> {
    let ir = cx.ir;
    // Toolbox configurations commonly give the entire temporal formula
    // a fresh name. An alias of a state predicate is still just a predicate.
    if !initial && matches!(ir.expr(expr), Expr::Def(def) if ir.def(*def).level != Level::Temporal)
    {
        return None;
    }
    let formula = unfolded(cx, expr);
    let Expr::Junction {
        kind: JunctionKind::And,
        items,
        ..
    } = ir.expr(formula)
    else {
        return initial.then_some(formula);
    };
    let mut items: &[ExprId] = items;
    while let [rest @ .., last] = items
        && rest.len() >= 2
        && assumption(ir, *last, 0, &mut HashMap::new())
    {
        items = rest;
    }
    let mut others = items
        .iter()
        .filter(|&&item| ir.node(item).level > Level::State);
    if let (Some(&other), None) = (others.next(), others.next())
        && (initial || items.len() > 1)
        && depth < 64
    {
        return always_conjunct(cx, other, true, depth + 1);
    }
    match *items {
        [first, second] if depth < 64 && assumption(ir, second, 0, &mut HashMap::new()) => {
            always_conjunct(cx, first, initial, depth + 1).or(Some(unfolded(cx, second)))
        }
        [_, second] => Some(unfolded(cx, second)),
        _ => None,
    }
}

/// The expression a chain of top-level definition names stands for.
fn unfolded(cx: &Cx<'_>, mut expr: ExprId) -> ExprId {
    let ir = cx.ir;
    for _ in 0..64 {
        let Expr::Def(def) = ir.expr(expr) else {
            break;
        };
        let definition = ir.def(*def);
        if definition.std.is_some()
            || cx.model.overrides.contains_key(def)
            || !definition.params.is_empty()
            || !matches!(definition.scope, DefScope::TopLevel)
        {
            break;
        }
        expr = definition.body;
    }
    expr
}

/// Whether `expr` is an assumption about whole behaviors, such as
/// `WF_v(A)`, `<>[][A]_v` or `c => SF_v(A)`: a temporal formula other than
/// the `[][A]_v` of the next-state relation, under conjunctions, universal
/// quantifiers, labels and top-level definitions.
///
/// `seen` holds the definitions already decided, so a definition shared by
/// several conjuncts is walked once.
fn assumption(
    ir: &dive_ir::Ir,
    expr: ExprId,
    depth: usize,
    seen: &mut HashMap<dive_ir::DefId, bool>,
) -> bool {
    if depth > 64 {
        return false;
    }
    let mut body = |def: dive_ir::DefId| {
        if let Some(&known) = seen.get(&def) {
            return known;
        }
        let definition = ir.def(def);
        let assumed = definition.std.is_none() && assumption(ir, definition.body, depth + 1, seen);
        seen.insert(def, assumed);
        assumed
    };
    match ir.expr(expr) {
        Expr::Quant {
            kind: QuantKind::Forall,
            body: inner,
            ..
        }
        | Expr::Label { body: inner, .. }
        | Expr::Selected(inner) => assumption(ir, *inner, depth + 1, seen),
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => items
            .iter()
            .all(|&item| assumption(ir, item, depth + 1, seen)),
        Expr::Def(def)
        | Expr::Apply {
            callee: OpRef::Def(def),
            ..
        } => body(*def),
        Expr::Always(inner) => ir.node(*inner).level == Level::Temporal,
        _ => ir.node(expr).level == Level::Temporal,
    }
}

/// Adds the state variables the subscript `expr` names to `found`.
pub(crate) fn variables(
    cx: &mut Cx<'_>,
    expr: ExprId,
    found: &mut BTreeSet<usize>,
) -> Result<(), Error> {
    cx.nested(|cx| {
        let ir = cx.ir;
        match &eval::node(ir, expr)?.expr {
            Expr::Tuple(items) => {
                for &item in items {
                    variables(cx, item, found)?;
                }
                Ok(())
            }
            Expr::Def(def) if !cx.model.overrides.contains_key(def) => {
                let (body, _) = call(cx, *def, &[], &Env::default(), &Assigned::new())?;
                variables(cx, body, found)
            }
            Expr::Var { var, primed: false } => {
                found.insert(var.index());
                Ok(())
            }
            _ => Err(Error::refusal("unsupported stuttering subscript")),
        }
    })
}
