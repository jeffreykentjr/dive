//! Split existential witnesses bind values in a fresh frame at execution.
//! Given the same expression and ordered slot layout, their pure value
//! instructions use identical frame offsets. Keep generator occurrences
//! and guard memo sites separate so their labels, counters and cache
//! histories still belong to individual actions.

use std::collections::HashMap;
use std::ops::Range;

use dive_value::Value;

use crate::handle::Handle;

use super::{
    Action, Compiler, DefId, Error, ExprId, FOLD_BUDGET, FOLD_FUEL, G, GNode, Node, Role, Sb, Slot,
};

struct SplitBody {
    generators: Range<usize>,
    /// Logical fold budget on entry and exit of the original compilation.
    /// A fold normally gets `FOLD_FUEL`, capped by the remaining budget.
    fold_before: u64,
    fold_after: u64,
    /// Every attempted fold finished with fuel left, including evaluation errors.
    folds_with_spare_fuel: bool,
    root: G,
    frame: u32,
}

impl SplitBody {
    fn fold_cost(&self) -> u64 {
        self.fold_before - self.fold_after
    }

    fn folds_fit(&self, remaining: u64) -> bool {
        // Finite evaluation charges before work. If every fold finished
        // with fuel left, more than their total charges leaves every fold
        // on its original path, even below the usual per-fold allowance.
        // At equality the final charge can exhaust its fold.
        remaining == self.fold_before
            || (self.folds_with_spare_fuel && remaining > self.fold_cost())
            || (self.fold_after >= FOLD_FUEL && remaining >= self.fold_cost() + FOLD_FUEL)
    }
}

impl Compiler<'_> {
    pub(super) fn remaining_fold_fuel(&self) -> u64 {
        FOLD_BUDGET.saturating_sub(self.stats.fold_fuel + self.shared_fold_fuel)
    }

    /// A large split parameter retains the binder's exact value for replay.
    /// Compile its source in the original scalar frame for each leaf.
    pub(super) fn split_binding(
        &mut self,
        value: &Value,
        preset: &mut Vec<(u32, Handle)>,
    ) -> Result<Option<Sb>, Error> {
        if let Some(def) = self.split_constant(value) {
            return Ok(Some(Sb::SplitConstant(def)));
        }
        let Some((def, expr, args)) = self.filter.and_then(|origin| origin(value)) else {
            return Ok(None);
        };
        let (Some(frame), Some(node)) = (
            self.ir.defs().get(def.index()),
            self.ir.nodes().get(expr.index()),
        ) else {
            return Ok(None);
        };
        if frame.scope != dive_ir::DefScope::TopLevel
            || frame.params.len() != args.len()
            || frame.params.iter().any(|param| param.arity != 0)
            || args
                .iter()
                .any(|v| matches!(v, Value::Set(_) | Value::Fcn(_)))
            || !matches!(node.expr, dive_ir::Expr::SetFilter { .. })
            || node.level != dive_ir::Level::Constant
            || node.effects.intersects(dive_ir::Effects::IMPURE)
        {
            return Ok(None);
        }
        // One new environment per argument. A same-named parameter of
        // the receiving action can never shadow its defining slot.
        let env = self.new_env(def, None);
        for (i, arg) in args.iter().enumerate() {
            let flat = self.alloc();
            let h = self.convert(arg)?;
            let Some(slot) = self.envs[env].slots.get_mut(i) else {
                return Ok(None);
            };
            *slot = Sb::Flat(flat);
            preset.push((flat, h));
        }
        Ok(Some(Sb::SplitFilter { expr, env }))
    }

    /// The binder passed the startup value itself to a split action.
    /// Reuse the normal definition fallback only for the same allocation,
    /// never by comparing or hashing a possibly enormous set.
    fn split_constant(&self, value: &dive_value::Value) -> Option<DefId> {
        let dive_value::Value::Set(set) = value else {
            return None;
        };
        self.h
            .precomputed
            .iter()
            .filter_map(|(&d, v)| {
                if !matches!(v, dive_value::Value::Set(s) if s.ptr_eq(set)) {
                    return None;
                }
                let def = self.ir.def(d);
                (def.scope == dive_ir::DefScope::TopLevel
                    && def.level == dive_ir::Level::Constant
                    && def.params.is_empty()
                    && def.source.is_none()
                    && def.std.is_none()
                    && !def.recursive
                    && !def.effects.intersects(dive_ir::Effects::IMPURE)
                    && !self.h.overrides.contains(&d)
                    && !self.h.redirects.contains_key(&d))
                .then_some(d)
            })
            .min()
    }

    pub(super) fn next_actions(&mut self, roles: &[Role]) -> Result<Vec<Action>, Error> {
        let mut bodies: HashMap<(DefId, ExprId, Vec<Slot>), Option<SplitBody>> = HashMap::new();
        let mut actions = Vec::with_capacity(roles.len());
        let mut compiler_context = (self.def_slots.len(), self.settled.len());
        for role in roles {
            // These two compiler tables grow monotonically during role compilation.
            // apply_value uses definition thunk offsets to select eager application
            // or beta reduction. A settled constant can change the slot allocation
            // of a later occurrence. Recompile when either table grows.
            let current = (self.def_slots.len(), self.settled.len());
            if current != compiler_context {
                bodies.clear();
                compiler_context = current;
            }
            // A role inside a `LET` operator also reads the slots of its
            // outer frames, which the shared body's key does not hold.
            if role.slots.is_empty()
                || !role.outer.is_empty()
                || !role.substs.is_empty()
                || self.code.source_map.is_some()
                // A compiled split constant depends on the actual value.
                // Never share that body or reuse a previous flat-slot body.
                || role.slots.iter().any(|(_, v)| matches!(v, dive_value::Value::Set(s) if s.exceeds_startup_enumeration(self.h.ctx)))
            {
                actions.push(self.action(role, false)?);
                continue;
            }
            let key = (
                role.def,
                role.expr,
                role.slots.iter().map(|(s, _)| *s).collect(),
            );
            let fold_before = self.remaining_fold_fuel();
            match bodies.get(&key) {
                Some(Some(body)) if body.folds_fit(fold_before) => {
                    actions.push(self.instantiate_split(role, body)?);
                    continue;
                }
                Some(None) => {
                    actions.push(self.action(role, false)?);
                    continue;
                }
                _ => {}
            }
            let bounded_folds = (self.stats.fold_abandoned, self.stats.fold_skipped);
            let values = self.info.len();
            let generators = self.code.gnodes.len();
            let sites = self.code.sites.len();
            let compositions = self.compositions.len();
            let action = self.action(role, false)?;
            // A compiled call or a nested query owns another frame. Composition
            // patches its generator's resets after compilation. A step memo is
            // embedded in a value expression, unlike a direct generator guard.
            let share = self.compositions.len() == compositions
                && self.info[values..]
                    .iter()
                    .all(|i| !i.effect && !i.calls && !i.nested_query)
                && self.code.sites[sites..].iter().all(|s| !s.step);
            bodies.insert(
                key,
                share.then_some(SplitBody {
                    generators: generators..self.code.gnodes.len(),
                    fold_before,
                    fold_after: self.remaining_fold_fuel(),
                    folds_with_spare_fuel: bounded_folds
                        == (self.stats.fold_abandoned, self.stats.fold_skipped),
                    root: action.g,
                    frame: action.frame,
                }),
            );
            actions.push(action);
        }
        Ok(actions)
    }

    fn instantiate_split(&mut self, role: &Role, body: &SplitBody) -> Result<Action, Error> {
        // Convert this occurrence's actual values in their original order,
        // including any conversion error, before executing the shared code.
        let (_, preset) = self.role_env(role, false)?;
        // Preserve the point at which later occurrences cease folding. Only
        // real work goes into the published compilation statistics.
        self.shared_fold_fuel += body.fold_cost();
        let next = self.code.gnodes.len();
        G::try_from(next.saturating_add(body.generators.len()))
            .map_err(|_| Error::unsupported("a plan larger than the generator index limit"))?;
        #[allow(
            clippy::cast_possible_truncation,
            reason = "checked the full batch above"
        )]
        let offset = (next - body.generators.start) as G;
        for index in body.generators.clone() {
            let mut node = self.code.gnodes[index].clone();
            if let GNode::Guard(p) = node
                && let Node::Memo { body, .. } = self.code.nodes[p as usize]
            {
                self.guard(body)?;
            } else {
                shift_children(&mut node, offset);
                self.gpush(node)?;
            }
        }
        Ok(Action {
            name: role.name.clone(),
            g: body.root + offset,
            frame: body.frame,
            preset,
        })
    }
}

/// Generator compilation appends a closed batch of generator nodes for
/// each role. Only generator edges move. Value and flat slot indices
/// still refer to the original instructions and their frame layout.
fn shift_children(node: &mut GNode, offset: G) {
    match node {
        GNode::Composition {
            first: then,
            then: other,
            ..
        }
        | GNode::If { then, other, .. } => {
            *then += offset;
            *other += offset;
        }
        GNode::Conj(parts) | GNode::LabelArm(parts, _) => {
            for (g, _) in parts {
                *g += offset;
            }
        }
        GNode::Disj(parts) => {
            for g in parts {
                *g += offset;
            }
        }
        GNode::LateTarget { arms, other, .. } => {
            for g in arms {
                *g += offset;
            }
            *other += offset;
        }
        GNode::Case { arms, other } => {
            for (_, g) in arms {
                *g += offset;
            }
            if let Some(g) = other {
                *g += offset;
            }
        }
        GNode::Exists { body, .. }
        | GNode::Forall { body, .. }
        | GNode::FcnAction { body, .. }
        | GNode::Scope { body, .. }
        | GNode::Implies { rhs: body, .. }
        | GNode::StepBox { action: body, .. }
        | GNode::StepAngle { action: body, .. } => *body += offset,
        GNode::Guard(_)
        | GNode::LateAction { .. }
        | GNode::Call(_)
        | GNode::LabelGuard(_, _)
        | GNode::Assign { .. }
        | GNode::AssignIn { .. }
        | GNode::AssignInRaw { .. }
        | GNode::Unchanged(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::{FOLD_FUEL, SplitBody};

    #[test]
    fn split_folds_require_a_spare_unit_or_the_original_allowance() {
        let mut body = SplitBody {
            generators: 0..0,
            fold_before: 99,
            fold_after: 91,
            folds_with_spare_fuel: true,
            root: 0,
            frame: 0,
        };
        assert!(body.folds_fit(9));
        assert!(!body.folds_fit(8));
        body.folds_with_spare_fuel = false;
        assert!(!body.folds_fit(9));
        assert!(body.folds_fit(99));
        body.fold_before += FOLD_FUEL;
        body.fold_after += FOLD_FUEL;
        assert!(body.folds_fit(FOLD_FUEL + 8));
        assert!(!body.folds_fit(FOLD_FUEL + 7));
    }
}
