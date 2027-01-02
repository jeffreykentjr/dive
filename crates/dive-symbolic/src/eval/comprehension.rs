//! `LET`, set filters and set maps.
//!
//! Ported from `scripts/symbolic/engine.py` (`let_scope` and the `Let`,
//! `SetFilter` and `SetMap` arms of `eval`). Refusals carry the Python
//! engine's text and come in its order. A binding whose guard is false is
//! skipped: its predicate or element is never evaluated.

use std::rc::Rc;

use dive_ir::{
    Arg, Bound, BuiltinOp, DefId, DefScope, Expr, ExprId, Ir, JunctionKind, OpRef, QuantKind, Slot,
};

use crate::bdd::Bdd;
use crate::dialect::{self, Binder};
use crate::error::Error;
use crate::eval::queries::{depends_on_successor, keeps_source, reads_successor};
use crate::eval::{self, core, records};
use crate::model::{Assigned, Cx, Env, Lazy, PartialLog};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Enumeration, Members, Value};

use super::structural;

/// What an eager reading can change and a discarded one must not keep: the
/// recorded partial operator states, the logs of the [`Lazy`] readings in
/// progress, and the dialect's caches of values read with them.
pub struct Checkpoint {
    met: u64,
    recorded: (OrderedMap<String, Bdd>, OrderedMap<String, Bdd>),
    logs: Vec<PartialLog>,
    cached: usize,
}

impl Checkpoint {
    /// The state before a reading.
    #[must_use]
    pub fn new(cx: &Cx<'_>) -> Self {
        Self {
            met: cx.model.partials_met,
            recorded: (
                cx.model.invariant_partials.clone(),
                cx.model.action_partials.clone(),
            ),
            logs: cx.model.partial_logs.clone(),
            cached: cx.dialect.cache_mark(),
        }
    }

    /// `reading`, which [`Self::rewind_if_partial`] may ask to repeat.
    pub fn read<'a, T>(&self, cx: &mut Cx<'a>, reading: impl FnOnce(&mut Cx<'a>) -> T) -> T {
        let outer = std::mem::replace(&mut cx.model.repeatable, true);
        let result = reading(cx);
        cx.model.repeatable = outer;
        result
    }

    /// Whether the reading since, which gave `result`, met a partial
    /// operator's failing alternative. Its value or refusal is then to be
    /// dropped, and what it recorded is undone here.
    ///
    /// A recursion that reached the depth limit would be read twice at each
    /// of its levels, and so `2^levels` times at the innermost one. A
    /// recursive function is therefore refused at once. Any other recursion
    /// is repeated by the outermost of the nested readings only.
    pub fn rewind_if_partial<T>(self, cx: &mut Cx<'_>, result: &Result<T, Error>) -> bool {
        if cx.model.partials_met == self.met || !matches!(result, Ok(_) | Err(Error::Refusal(_))) {
            return false;
        }
        if let Err(error) = result
            && (core::endless_function(error) || cx.model.repeatable && core::too_deep(error))
        {
            return false;
        }
        self.rewind(cx);
        true
    }

    /// Undoes what the reading since recorded.
    pub(crate) fn rewind(self, cx: &mut Cx<'_>) {
        (cx.model.invariant_partials, cx.model.action_partials) = self.recorded;
        cx.model.partial_logs = self.logs;
        cx.dialect.cache_rewind(self.cached);
    }
}

/// `body` read once, eagerly, for a binding TLC reads where it is used: a
/// `LET` value or an operator argument. `None` when the reading met a
/// partial operator, bound a Boolean in action position, named a variable
/// `Init` has not assigned yet or, in action position or a specification
/// with `ENABLED`, read a primed variable not yet assigned, so the binding
/// must be [`Lazy`].
///
/// # Errors
///
/// The refusals of a reading that met no partial operator.
pub fn read_or_defer(
    cx: &mut Cx<'_>,
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Value>, Error> {
    // An action may bind the successor before it first reads a
    // primed argument or LET. Force the variable against that branch's
    // assignments. An actual read before the assignment still refuses.
    if cx.action_formula
        && !cx.model.reading_init
        && !cx.model.priming
        && let Some((var, true)) = match cx.ir.expr(body) {
            Expr::Var { var, primed } => Some((*var, *primed)),
            Expr::Def(def) => crate::branches::defined_variable(cx, *def),
            _ => None,
        }
        && !assigned.contains_key(&var)
    {
        return Ok(None);
    }
    // The operator may be what assigns the variable, as in `Start(x)` with
    // `Start(v) == v = 0`. A read before that still refuses.
    if cx.model.reading_init
        && !cx.model.priming
        && let Some(var) = crate::branches::named_variable(cx, body, env)?
        && !assigned.contains_key(&var)
    {
        return Ok(None);
    }
    let checkpoint = Checkpoint::new(cx);
    // This speculative read only asks for a value. Walking every arm here
    // can unroll recursion past its base case before a comparison gets the
    // value. A Boolean in an action still keeps its expression below.
    let action = std::mem::take(&mut cx.action_formula);
    let ahead = std::mem::replace(&mut cx.model.reading_ahead, true);
    let value = checkpoint.read(cx, |cx| eval::eval(cx, body, env, assigned));
    cx.model.reading_ahead = ahead;
    cx.action_formula = action;
    if checkpoint.rewind_if_partial(cx, &value) {
        return Ok(None);
    }
    // The use may be inside an `ENABLED` that assigns the variable, or be
    // the action that does, as in `Mark(Step)` with `Mark(A) == A /\ m' = 1`. The
    // outermost reading ahead is the one deferred, so that a chain of calls
    // is not read twice at each link.
    if !ahead
        && let Err(error) = &value
        && error.is_unsupported()
        && unread_prime(cx, &error.to_string())
        && (reads_successor(cx, body, env) || action && depends_on_successor(cx, body, env))
    {
        return Ok(None);
    }
    // A Boolean argument or LET in an action can generate several
    // successors. Keep its expression for the witness walk, even when
    // its value has no partial operators. Ordinary value reads still
    // share the result through the lazy binding. A function or record
    // can carry the same alternatives until a guard selects its body.
    let value = value?;
    if action && (matches!(value, Value::Function(_)) || ops::boolean(cx, &value).is_ok()) {
        return Ok(None);
    }
    Ok(Some(value))
}

/// Whether the refusal `text` can be that of a successor not assigned yet. In
/// `Init` only an `ENABLED` has one, so any prime outside it is refused.
fn unread_prime(cx: &Cx<'_>, text: &str) -> bool {
    text.contains(core::FREE_PRIME)
        || cx.model.reading_init
            && (text.contains(core::UNBOUND) || text.contains(core::INIT_PRIME))
}

/// The environment extended by the values of `LET` definitions, each
/// evaluated in order in the environment the ones before it extended. The
/// witness walk uses it too.
///
/// TLC reads a `LET` value where it is used. A definition is read here once,
/// eagerly; when that reading meets a partial operator's failing
/// alternative ([`Model::partials_met`](crate::model::Model::partials_met)),
/// its value or refusal is dropped with what it recorded, and the
/// definition is kept as a [`Lazy`] read at each use, under that use's
/// context.
///
/// # Errors
///
/// A refusal of a definition declared `RECURSIVE`, and the definitions'
/// refusals that meet no partial operator.
pub fn let_scope(
    cx: &mut Cx<'_>,
    defs: &[DefId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Env, Error> {
    let ir = cx.ir;
    let mut local = env.clone();
    for def in defs {
        let Some(definition) = ir.defs().get(def.index()) else {
            return Err(Error::Bug(format!(
                "definition {} is outside the specification",
                def.0
            )));
        };
        let slot = match definition.scope {
            DefScope::LetValue { slot, .. }
                if definition.params.is_empty() && !definition.recursive =>
            {
                slot
            }
            // A `LET` operator with parameters is evaluated where it is
            // applied, by `call`, in a frame enclosed by this one as it
            // stands here.
            DefScope::Local { .. } if !definition.params.is_empty() && !definition.recursive => {
                local.bind_closure(*def);
                continue;
            }
            _ => return Err(Error::refusal("non-value or recursive LET")),
        };
        // A recursive function is read where it is applied, argument by
        // argument.
        let before = cx.model.stale_reads;
        if let Some(function) = super::families::recursion::binding(cx, definition.body, &local)? {
            local.mark_stale(slot, core::stale(cx, definition.body, before));
            local.bind_shared(slot, function);
            continue;
        }
        // A set that membership reads point by point has no value to bind.
        // A tuple carrying a Cartesian product must also keep the original
        // expression for uses that consume the product without listing it.
        let carries_product = matches!(ir.expr(definition.body), Expr::Tuple(entries)
            if entries.iter().any(|&item| matches!(ir.expr(item), Expr::Cartesian(_))));
        if carries_product || core::by_member(cx, definition.body, Some(&local))? {
            local.mark_stale(slot, core::stale(cx, definition.body, cx.model.stale_reads));
            let lazy = Lazy::new(definition.body, local.clone());
            local.bind_lazy(slot, lazy);
            continue;
        }
        let before = cx.model.stale_reads;
        if product_size(cx, definition.body, &local, assigned)?.is_some() {
            local.mark_stale(slot, core::stale(cx, definition.body, before));
            cx.model.stale_reads = before;
            let lazy = Lazy::new(definition.body, local.clone());
            local.bind_lazy(slot, lazy);
            continue;
        }
        // A literal with incomparable members can still decide membership
        // by identity or supply a factor of a provably empty product.
        let value = if let Some(set) = core::simple_literal(cx, definition.body, &local, assigned)?
        {
            ops::comparable_elements(&[&set.items])
                .is_ok()
                .then(|| set.into())
        } else {
            match read_or_defer(cx, definition.body, &local, assigned) {
                Err(Error::Refusal(reason))
                    if reason == core::VARYING_KEYS
                        && matches!(ir.expr(definition.body), Expr::FcnCons { .. }) =>
                {
                    let mut function = Lazy::new(definition.body, local.clone());
                    function.by_argument = true;
                    local.mark_stale(slot, core::stale(cx, definition.body, before));
                    local.bind_lazy(slot, function);
                    continue;
                }
                // Most uses read one entry, whose value then need not be one
                // of a table.
                Ok(Some(Value::Sparse(map)))
                    if map.0.keys().any(|key| key.as_integer().is_none())
                        && matches!(ir.expr(definition.body), Expr::FcnCons { .. }) =>
                {
                    let mut function = Lazy::new(definition.body, local.clone());
                    function.by_argument = true;
                    local.mark_stale(slot, core::stale(cx, definition.body, before));
                    local.bind_lazy(slot, function);
                    continue;
                }
                value => value?,
            }
        };
        // Eager or lazy, a value bound here outside `e'` to a current-state
        // reading is refused inside `e'` (`core::stale`).
        let current = core::stale(cx, definition.body, before);
        local.mark_stale(slot, current);
        // Binding a value is not reading it.
        cx.model.stale_reads = before;
        if let Some(value) = value {
            if keeps_source(cx, definition.body, &local, current) {
                let source = Lazy::new(definition.body, local.clone());
                local.bind_source(slot, source, cx.model.query);
            }
            local.locals.insert(slot, value);
        } else {
            let lazy = Lazy::new(definition.body, local.clone());
            local.bind_lazy(slot, lazy);
        }
    }
    Ok(local)
}

/// `LET defs IN body` (`Let`).
///
/// # Errors
///
/// The refusals of [`let_scope`] and of the body.
pub fn let_in(
    cx: &mut Cx<'_>,
    defs: &[DefId],
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let scope = let_scope(cx, defs, env, assigned)?;
    eval::eval(cx, body, &scope, assigned)
}

/// The one key of a binding of a single-variable binder.
fn single(keys: &[Key]) -> Result<&Key, Error> {
    match keys {
        [key] => Ok(key),
        _ => Err(Error::Bug(
            "a single-variable binder bound several keys".to_owned(),
        )),
    }
}

/// `{x \in S : p}` (`SetFilter`). Each member of `S` keeps its position and
/// belongs when it belongs to `S` and `p` holds of it; the result's
/// enumeration is the domain's. A set of functions on `1..n` is read as
/// the set of their tuples (`records::function_choices`).
///
/// # Errors
///
/// A refusal of an unbounded filter, of a domain that is not a set of
/// scalars, and the binder's, the domain's and the predicate's refusals.
pub fn set_filter(
    cx: &mut Cx<'_>,
    bound: &Bound,
    pred: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let Some(domain) = bound.domain else {
        return Err(Error::refusal("unbounded set filter"));
    };
    // `SUBSET S` is filtered as its subsets, as a binder walks them, and a
    // set of functions on 1..n as the set of their tuples.
    let domain = dialect::member_domain(cx, domain, env, assigned)?;
    let domain = match narrowed_subsets(cx, &domain, bound, pred, env, assigned)? {
        Some(narrowed) => narrowed,
        None => domain,
    };
    let domain = core::binder_domain(cx, domain)?;
    if let Some(functions) = super::functions::filtered(cx, (bound, &domain), pred, env, assigned)?
    {
        return Ok(functions);
    }
    filtered(cx, bound, domain, pred, env, assigned)
}

/// The members of `domain`, the value of `bound`'s domain, that `pred` holds
/// of.
fn filtered(
    cx: &mut Cx<'_>,
    bound: &Bound,
    domain: Value,
    pred: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let enumeration = match &domain {
        Value::Members(members) => members.enumeration,
        _ => return Err(Error::refusal("filter over a non-atomic set")),
    };
    let known = [domain];
    let binder = Binder {
        bounds: std::slice::from_ref(bound),
        multiple: false,
        known_domains: Some(&known),
        by_value: false,
    };
    let mut items = OrderedMap::new();
    dialect::bindings(
        cx,
        &binder,
        env,
        assigned,
        &mut |cx, keys, active, scope| {
            if cx.manager.is_false(&active) {
                return Ok(());
            }
            let key = single(keys)?.clone();
            let holds = eval::eval(cx, pred, scope, assigned)?;
            let holds = dialect::boolean(cx, &holds)?;
            let when = cx.manager.and(&active, &holds)?;
            items.insert(key, when);
            Ok(())
        },
    )?;
    Ok(Value::Members(Rc::new(Members::new(items, enumeration))))
}

/// A smaller powerset to read `{E \in SUBSET S : (\A e \in E : q) /\ ...}`
/// from, when the subsets of `S` are too many to walk or `S` is a powerset
/// itself: `SUBSET {e \in S : q}` holds every `E` the filter keeps. Core
/// reads the filter the same way (#853).
///
/// `q` may not read `E`. The singletons `{e}` make the filter read `q` of
/// every member, so this reads nothing more; where some `q` is refused or
/// undefined, the filter is read as written.
///
/// A conjunct `UNION E = T` may come before `\A e \in E : q`, as in a set of
/// partitions. It has a value for every `E` when the members of `S` are sets
/// whose elements compare with those of `T` ([`covers_compare`]), so leaving
/// out an `E` that fails `q` leaves out no error.
fn narrowed_subsets(
    cx: &mut Cx<'_>,
    domain: &Value,
    bound: &Bound,
    pred: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Value>, Error> {
    let (Value::PowerSet(power), [set], false) = (domain, &*bound.vars, bound.tuple) else {
        return Ok(None);
    };
    match &power.domain {
        Value::Members(members) if members.items.len() > ops::SUBSET_ALPHABET => {}
        Value::PowerSet(_) => {}
        _ => return Ok(None),
    }
    let mut leading = Vec::new();
    let mut covers = Vec::new();
    member_tests(cx.ir, pred, *set, &mut leading, &mut covers)?;
    if leading.is_empty() {
        return Ok(None);
    }
    let before = Checkpoint::new(cx);
    let mut narrow = || {
        let mut members = core::binder_domain(cx, power.domain.clone())?;
        for whole in &covers {
            covers_compare(cx, &members, *whole, env, assigned)?;
        }
        for (inner, holds) in &leading {
            members = filtered(cx, inner, members, *holds, env, assigned)?;
        }
        Ok(Value::powerset(members))
    };
    let narrowed = narrow();
    if before.rewind_if_partial(cx, &narrowed) {
        return Ok(None);
    }
    match narrowed {
        Ok(narrowed) => Ok(Some(narrowed)),
        Err(Error::Refusal(_)) => Ok(None),
        Err(error) => Err(error),
    }
}

/// Collects the leading conjuncts `\A e \in E : q` of `pred`, for `E` the
/// local in `set`, whose `q` does not read `E`, and into `covers` the `T` of
/// each `UNION E = T` among them whose `T` does not read `E`. Returns whether
/// every conjunct was one of the two.
fn member_tests<'ir>(
    ir: &'ir Ir,
    pred: ExprId,
    set: Slot,
    out: &mut Vec<(&'ir Bound, ExprId)>,
    covers: &mut Vec<ExprId>,
) -> Result<bool, Error> {
    let is_set = |expr: ExprId| -> Result<bool, Error> {
        Ok(matches!(
            &eval::node(ir, expr)?.expr,
            Expr::Local(local) if local.up == 0 && local.slot == set
        ))
    };
    match &eval::node(ir, pred)?.expr {
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for item in items {
                if !member_tests(ir, *item, set, out, covers)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Expr::Quant {
            kind: QuantKind::Forall,
            bounds,
            body,
        } => {
            let [bound] = &**bounds else {
                return Ok(false);
            };
            let Some(over) = bound.domain else {
                return Ok(false);
            };
            let test = is_set(over)? && bound.vars.len() == 1 && !reads_local(ir, *body, set)?;
            if test {
                out.push((bound, *body));
            }
            Ok(test)
        }
        Expr::Builtin {
            op: BuiltinOp::Eq,
            args,
        } => {
            let &[union, whole] = &**args else {
                return Ok(false);
            };
            let Expr::Builtin {
                op: BuiltinOp::BigUnion,
                args: operand,
            } = &eval::node(ir, union)?.expr
            else {
                return Ok(false);
            };
            let &[operand] = &**operand else {
                return Ok(false);
            };
            let cover = is_set(operand)? && !reads_local(ir, whole, set)?;
            if cover {
                covers.push(whole);
            }
            Ok(cover)
        }
        _ => Ok(false),
    }
}

/// Refuses unless `UNION E = whole` has a value for every `E` of
/// `SUBSET members`: the members are sets, `whole` is a set, and the
/// elements of all of them compare with each other.
fn covers_compare(
    cx: &mut Cx<'_>,
    members: &Value,
    whole: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<(), Error> {
    let whole = eval::eval(cx, whole, env, assigned)?;
    let (Value::Members(members), Value::Members(whole)) = (members, &whole) else {
        return Err(Error::refusal("a cover that is not a finite set"));
    };
    let mut elements: Vec<&Key> = whole.items.keys().collect();
    for member in members.items.keys() {
        let Key::Subset(inner) = member else {
            return Err(Error::refusal("a member that is not a set"));
        };
        elements.extend(inner);
    }
    ops::comparable([elements])
}

/// Whether `expr` may read the local in `slot`. Operators and definitions
/// that see the enclosing frame count as reading it.
fn reads_local(ir: &Ir, expr: ExprId, slot: Slot) -> Result<bool, Error> {
    let own_frame = |def: &DefId| {
        ir.defs()
            .get(def.index())
            .is_some_and(|def| matches!(def.scope, DefScope::TopLevel))
    };
    let closed = |op: &OpRef| match op {
        OpRef::Def(def) => own_frame(def),
        OpRef::Std(_) | OpRef::Builtin(_) | OpRef::Const(_) => true,
        OpRef::Param(_) | OpRef::Subst(_) | OpRef::Unbound(_) => false,
    };
    let node = &eval::node(ir, expr)?.expr;
    let reads = match node {
        Expr::Local(local) => local.slot == slot,
        Expr::Def(def) => !own_frame(def),
        Expr::Apply { callee, args } => {
            !closed(callee)
                || args.iter().any(|arg| match arg {
                    Arg::Op { op, .. } => !closed(op),
                    Arg::Expr { .. } => false,
                })
        }
        Expr::Let { .. } | Expr::Subst { .. } | Expr::SubstRef { .. } => true,
        _ => false,
    };
    if reads {
        return Ok(true);
    }
    for child in node.children() {
        if reads_local(ir, child, slot)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `{e : x \in S}` (`SetMap`). The image collects each alternative of `e`
/// in the order first produced, under the disjunction of the bindings that
/// produce it; an element that is a set is the scalar of its
/// [`ops::set_key`], a structural sequence its tuple alternatives
/// ([`structural::whole`]) and a function on `1..n` its tuples
/// ([`records::tuple_of`]). A mapped set is an explicit enumeration, so it
/// is [`Enumeration::Reducible`].
///
/// # Errors
///
/// A refusal of an element that is not a scalar, a set of scalars or a
/// sequence of scalars, the refusals of [`structural::to_atom`], and the
/// binder's, the domain's and the element's refusals.
pub fn set_map(
    cx: &mut Cx<'_>,
    element: ExprId,
    bounds: &[Bound],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
        by_value: true,
    };
    let mut items: OrderedMap<Key, Bdd> = OrderedMap::new();
    dialect::bindings(
        cx,
        &binder,
        env,
        assigned,
        &mut |cx, _keys, active, scope| {
            if cx.manager.is_false(&active) {
                return Ok(());
            }
            let value = eval::eval(cx, element, scope, assigned)?;
            // A structural sequence is its tuple alternatives, and a function
            // on `1..n` its tuples, so equal ones from different bindings
            // are one member.
            let value = records::tuple_of(cx, value)?;
            let value = structural::whole(cx, &value)?;
            let Value::Atom(atom) = ops::element(cx, value)? else {
                return Err(Error::refusal("set map of compound values"));
            };
            for (key, when) in atom.0.iter() {
                let term = cx.manager.and(&active, when)?;
                // `result.get(k, false) | term`; `false | term` is `term`.
                let joined = match items.get(key) {
                    Some(before) => cx.manager.or(before, &term)?,
                    None => term,
                };
                items.insert(key.clone(), joined);
            }
            Ok(())
        },
    )?;
    // A mapped set whose elements are of different kinds has a size TLA+
    // leaves open (ADR 0172), as a set literal does.
    ops::comparable([items.keys()])?;
    Ok(Value::Members(Rc::new(Members::new(
        items,
        Enumeration::Reducible,
    ))))
}

/// What is known about the size of a finite product without comparing
/// any members of its literal factors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ProductSize {
    Empty,
    Singleton,
    Nonempty,
}

impl ProductSize {
    pub(super) fn exact(self) -> Option<i64> {
        match self {
            Self::Empty => Some(0),
            Self::Singleton => Some(1),
            Self::Nonempty => None,
        }
    }
}

/// A nonempty mixed literal is finite even when we cannot determine its
/// size. For products and function spaces that fact can be sufficient.
/// Read all immediate operands, including those of an empty product.
pub(super) fn product_size(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<ProductSize>, Error> {
    use ProductSize::{Empty, Nonempty, Singleton};
    if cx.model.doc.profile != crate::input::Profile::Default
        || cx.model.deferring != Some(crate::model::Deferred::Invariants)
        || cx.model.doc.symmetry.is_some()
    {
        return Ok(None);
    }
    let Expr::Cartesian(items) = &eval::node(cx.ir, expr)?.expr else {
        return Ok(None);
    };
    let mut mixed = false;
    let mut literal = |cx: &mut Cx<'_>, id| -> Result<Option<ProductSize>, Error> {
        if core::local_literal(cx, id, env, assigned)?.is_some() {
            mixed = true;
            return Ok(Some(Nonempty));
        }
        let Expr::SetEnum(terms) = &eval::node(cx.ir, id)?.expr else {
            return Ok(None);
        };
        match terms.as_ref() {
            [] => Ok(Some(Empty)),
            [only] if core::immediate(cx, *only)? => {
                eval::eval(cx, id, env, assigned)?;
                Ok(Some(Singleton))
            }
            _ => Ok(None),
        }
    };
    let mut size = Singleton;
    for &item in items {
        let factor = if let Expr::FcnSet { domain, range } = &eval::node(cx.ir, item)?.expr {
            let (Some(domain), Some(range)) = (literal(cx, *domain)?, literal(cx, *range)?) else {
                return Ok(None);
            };
            match (domain, range) {
                // There is one empty function, and one function to a
                // singleton, whatever the size of the other operand.
                (Empty, _) | (_, Singleton) => Singleton,
                (_, Empty) => Empty,
                _ => Nonempty,
            }
        } else if let Some(axis) = literal(cx, item)? {
            axis
        } else {
            return Ok(None);
        };
        size = match (size, factor) {
            (Empty, _) | (_, Empty) => Empty,
            (Singleton, Singleton) => Singleton,
            _ => Nonempty,
        };
    }
    Ok(mixed.then_some(size))
}
