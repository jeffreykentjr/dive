//! Admission to the whole-values model.
//!
//! A session falls back to the whole-values model only for a plain
//! `INIT`/`NEXT` safety question ([`supported_configuration`]) whose layout
//! invariant binds an unprimed variable to a whole record set
//! ([`whole_record_layout`]).
//!
//! Ported from `scripts/symbolic/finite_values.py`
//! (`supported_configuration`, `whole_record_layout`).

use std::collections::BTreeSet;

use dive_ir::{BuiltinOp, Expr, ExprId, JunctionKind};

use crate::error::Error;
use crate::input::{InputFormat, SymbolicInput};

/// Whether `input` is a safety document with no `SPECIFICATION`,
/// `CONSTRAINT`, `ACTION_CONSTRAINT`, overridden definition, `ASSUME`,
/// `SYMMETRY` or constant.
#[must_use]
pub fn supported_configuration(input: &SymbolicInput) -> bool {
    input.format == InputFormat::Safety
        && input.specification.as_deref().is_none_or(str::is_empty)
        && input.action_constraints.is_empty()
        && input.constraints.is_empty()
        && input.overrides.is_empty()
        && input.assumptions.is_empty()
        && input.symmetry.is_none()
        && input.constants.is_empty()
}

/// Whether `layout` is a layout the whole-values model takes: through
/// definitions and conjunctions, it binds an unprimed variable to a record
/// set (`x \in [a : S, ...]`).
///
/// # Errors
///
/// None; the result is a `Result` for the session's signature.
pub fn whole_record_layout(input: &SymbolicInput, layout: ExprId) -> Result<bool, Error> {
    if !supported_configuration(input) {
        return Ok(false);
    }
    let ir = &input.ir;
    let mut pending = vec![layout];
    let mut visited = BTreeSet::new();
    while let Some(index) = pending.pop() {
        if !visited.insert(index) {
            continue;
        }
        match ir.expr(index) {
            Expr::Def(def) => pending.push(ir.def(*def).body),
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => pending.extend(items.iter().copied()),
            Expr::Builtin {
                op: BuiltinOp::In,
                args,
            } => {
                if let &[left, right] = &**args
                    && matches!(ir.expr(left), Expr::Var { primed: false, .. })
                    && matches!(ir.expr(right), Expr::RecordSet(_))
                {
                    return Ok(true);
                }
            }
            _ => {}
        }
    }
    Ok(false)
}
