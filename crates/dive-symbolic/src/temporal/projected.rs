//! A fairness action of a refinement mapping. With a Boolean state
//! expression P and a tuple U of variables, consider
//!
//! `<< G /\ P' = TRUE /\ UNCHANGED U >>_<<U, P>>`
//!
//! An enabled source must satisfy G and ~P. Conversely a valuation with
//! the same U and P true witnesses enabledness. Prove this implication for
//! every candidate source by projection. A finite layout can supply a
//! witness but cannot rule out a witness beyond it. Check occurrences on
//! actual edges separately, where the successor is already known.
//!
//! The scalar form has no U. For a literal K, the flag is the predicate
//! P = K. If P is a variable, ordinary assignment already witnesses
//! enabledness even for a K outside the layout.

use std::collections::BTreeSet;

use dive_ir::{BuiltinOp, DefScope, Expr, ExprId, JunctionKind, Level};

use super::{
    Assigned, Atom, Bdd, Bit, Cx, Edge, Env, Error, Key, Test, Truth, dialect, eval, ops,
    predicate, require,
};

struct Update {
    guard: ExprId,
    field: ExprId,
    literal: Option<ExprId>,
    kept: BTreeSet<Bit>,
}

/// Only closed, unmodified definitions. Leave calls with arguments,
/// overrides and locals to the ordinary action evaluator.
fn body<'a>(cx: &'a Cx<'_>, mut id: ExprId) -> Option<(ExprId, &'a Expr)> {
    for _ in 0..8 {
        let expr = &cx.ir.nodes().get(id.index())?.expr;
        let Expr::Def(d) = expr else {
            return Some((id, expr));
        };
        let def = cx.ir.defs().get(d.index())?;
        if cx.model.overrides.contains_key(d)
            || def.std.is_some()
            || def.recursive
            || !def.params.is_empty()
            || def.scope != DefScope::TopLevel
        {
            return None;
        }
        id = def.body;
    }
    None
}

fn recognize(cx: &Cx<'_>, action: ExprId, sub: ExprId) -> Option<Update> {
    let terms: &[ExprId] = match body(cx, action)?.1 {
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => items,
        Expr::Builtin {
            op: BuiltinOp::And,
            args,
        } => args,
        _ => return None,
    };
    let &[guard, set, ref tail @ ..] = terms else {
        return None;
    };
    if !matches!(
        cx.ir.nodes().get(guard.index())?.level,
        Level::State | Level::Constant
    ) {
        return None;
    }
    let (
        _,
        Expr::Builtin {
            op: BuiltinOp::Eq,
            args,
        },
    ) = body(cx, set)?
    else {
        return None;
    };
    let &[lhs, rhs] = args.as_ref() else {
        return None;
    };
    match *tail {
        [] => scalar(cx, guard, lhs, rhs, sub),
        [keep] => boolean(cx, guard, lhs, rhs, keep, sub),
        _ => None,
    }
}

// A value override replaces the definition's body entirely. Check the
// configured value here and let the ordinary evaluator read it below.
fn literal(cx: &Cx<'_>, rhs: ExprId) -> bool {
    if let Some(Expr::Def(id)) = cx.ir.nodes().get(rhs.index()).map(|node| &node.expr)
        && let Some(value) = cx.model.overrides.get(id)
    {
        return matches!(
            super::scalar(cx, value),
            Some(Key::Int(_) | Key::BigInt(_) | Key::Bool(_) | Key::Str(_) | Key::Model(_))
        );
    }
    matches!(
        body(cx, rhs),
        Some((_, Expr::Num(_) | Expr::Bool(_) | Expr::Str(_)))
    )
}

/// The same state expression must be assigned and observed. In particular
/// the source guard may mention variables that the action leaves free.
fn scalar(cx: &Cx<'_>, guard: ExprId, lhs: ExprId, rhs: ExprId, sub: ExprId) -> Option<Update> {
    let (field, observed) = body(cx, sub)?;
    if !literal(cx, rhs) {
        return None;
    }
    match (body(cx, lhs)?.1, observed) {
        (
            Expr::Var {
                var: written,
                primed: true,
            },
            Expr::Var { var, primed: false },
        ) if written == var && cx.model.names.len() > 1 => {}
        (Expr::Prime(value), _)
            if body(cx, *value)?.0 == field
                && cx.ir.nodes().get(field.index())?.level == Level::State => {}
        _ => return None,
    }
    Some(Update {
        guard,
        field,
        literal: Some(rhs),
        kept: BTreeSet::new(),
    })
}

fn boolean(
    cx: &Cx<'_>,
    guard: ExprId,
    lhs: ExprId,
    rhs: ExprId,
    keep: ExprId,
    sub: ExprId,
) -> Option<Update> {
    let (_, Expr::Prime(flag)) = body(cx, lhs)? else {
        return None;
    };
    let (flag, expr) = body(cx, *flag)?;
    if matches!(expr, Expr::Var { .. })
        || !matches!(body(cx, rhs)?.1, Expr::Bool(true))
        || cx.ir.nodes().get(flag.index())?.level != Level::State
    {
        return None;
    }
    let (_, Expr::Unchanged(tuple)) = body(cx, keep)? else {
        return None;
    };
    let fixed = match body(cx, *tuple)?.1 {
        Expr::Tuple(fixed) => fixed.as_ref(),
        // `UNCHANGED x` is `UNCHANGED <<x>>`.
        Expr::Var { primed: false, .. } => std::slice::from_ref(tuple),
        _ => return None,
    };
    let (_, Expr::Tuple(vars)) = body(cx, sub)? else {
        return None;
    };
    let (last, rest) = vars.split_last()?;
    if body(cx, *last)?.0 != flag || rest.len() != fixed.len() {
        return None;
    }
    let mut names = BTreeSet::new();
    for (&var, &unchanged) in rest.iter().zip(fixed) {
        let (
            _,
            Expr::Var {
                var: left,
                primed: false,
            },
        ) = body(cx, var)?
        else {
            return None;
        };
        let (
            _,
            Expr::Var {
                var: right,
                primed: false,
            },
        ) = body(cx, unchanged)?
        else {
            return None;
        };
        if left != right {
            return None;
        }
        names.insert(cx.model.names.get(left.index())?.as_str());
    }
    let mut kept = BTreeSet::new();
    for (path, leaf) in cx.model.layout.iter() {
        let Key::Model(name) = path.first()? else {
            return None;
        };
        if names.contains(name.as_str()) {
            kept.extend(&leaf.bits);
        }
    }
    Some(Update {
        guard,
        field: flag,
        literal: None,
        kept,
    })
}

fn selected(cx: &mut Cx<'_>, update: &Update, env: &Env) -> Result<Bdd, Error> {
    let Some(literal) = update.literal else {
        return predicate(cx, update.field, env);
    };
    let empty = Assigned::default();
    let value = eval::eval(cx, update.field, env, &empty)?;
    let target = eval::eval(cx, literal, env, &empty)?;
    dialect::same(cx, &value, &target)
}

pub(super) fn read(
    cx: &mut Cx<'_>,
    atom: &Atom,
    states: &Bdd,
    edges: &[Edge],
) -> Result<Option<Truth>, Error> {
    let (Test::Enabled(Some(sub)) | Test::Nonstuttering(sub) | Test::Mapped(sub)) = atom.test
    else {
        return Ok(None);
    };
    if !atom.slots.is_empty() || !atom.own.is_empty() || cx.context.is_some() {
        return Ok(None);
    }
    let Some(update) = recognize(cx, atom.expr, sub) else {
        return Ok(None);
    };
    let env = Env::default();
    let guard = ops::narrowed(cx, states, |cx| predicate(cx, update.guard, &env))?;
    let domain = crate::property::infer::layout_domain(cx)?;
    let flag = ops::narrowed(cx, &domain, |cx| selected(cx, &update, &env))?;
    let unset = cx.manager.not(&flag)?;
    let potential = cx.manager.conjunction(&[states.clone(), guard, unset])?;
    if matches!(atom.test, Test::Enabled(_)) {
        if matches!(cx.ir.expr(update.field), Expr::Var { .. }) {
            // Assign the literal to this variable, keeping the others
            // fixed. This witnesses every guard-true change, even when
            // the literal is outside the finite layout.
            return Ok(Some(Truth::State(potential)));
        }
        // Include witnesses excluded by a state or action constraint. A
        // miss in this projection calls for a wider layout, never FALSE.
        let satisfying = cx.manager.and(&domain, &flag)?;
        let hidden = cx
            .model
            .variables()
            .filter(|bit| !update.kept.contains(bit))
            .map(Bit::current)
            .collect::<Vec<_>>();
        let witnesses = cx.manager.exist(&satisfying, &hidden)?;
        let missing = cx.manager.not(&witnesses)?;
        let uncovered = cx.manager.and(&potential, &missing)?;
        require(
            cx.manager.is_false(&uncovered),
            if update.literal.is_some() {
                "cannot establish ENABLED for a projected scalar update"
            } else {
                "cannot establish ENABLED for a projected Boolean update"
            },
        )?;
        return Ok(Some(Truth::State(potential)));
    }
    require(atom.action, "a state atom over a step")?;
    let mut occurrences = Vec::with_capacity(edges.len());
    for edge in edges {
        let after = cx.manager.compose(&flag, &edge.change)?;
        let mut taken = cx.manager.and(&potential, &after)?;
        for (bit, value) in &edge.change {
            if update.kept.contains(bit) {
                let current = cx.manager.current(*bit)?;
                let same = cx.manager.equiv(&current, value)?;
                taken = cx.manager.and(&taken, &same)?;
            }
        }
        occurrences.push(taken);
    }
    Ok(Some(Truth::Action(occurrences)))
}
