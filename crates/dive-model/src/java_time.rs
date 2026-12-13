//! Whether a model reads `TLC!JavaTime` (D-054), so its run records the
//! value in reports and trace documents.

use dive_config::{ConstantEntry, ModelConfig};
use dive_ir::{Expr, Ir, OpRef, StdOp, Symbol};

/// Whether the specification bound with `cfg` can read `TLC!JavaTime`: an
/// expression names it, or the configuration does, as a substitution
/// target (`T <- JavaTime`, `Op <- [M] JavaTime`) or a role.
///
/// A definition whose body names `JavaTime` is found by the expression scan
/// wherever the configuration uses it. The answer is conservative: a
/// reference in an unused definition also counts.
#[must_use]
pub fn reads_java_time(ir: &Ir, cfg: &ModelConfig) -> bool {
    let is_java_time = |def: dive_ir::DefId| ir.def(def).std == Some(StdOp::TlcJavaTime);
    let refers = |op: &OpRef| match op {
        OpRef::Std(op) => *op == StdOp::TlcJavaTime,
        OpRef::Def(def) => is_java_time(*def),
        _ => false,
    };
    if ir.nodes().iter().any(|node| match &node.expr {
        Expr::Def(def) => is_java_time(*def),
        expr => expr.op_refs().into_iter().any(refers),
    }) {
        return true;
    }
    let mut names: Vec<&str> = cfg
        .constants
        .iter()
        .filter_map(|entry| {
            if let ConstantEntry::Substitution { target, .. } = entry {
                Some(target.text.as_str())
            } else {
                None
            }
        })
        .collect();
    names.extend(
        [
            &cfg.init,
            &cfg.next,
            &cfg.specification,
            &cfg.view,
            &cfg.alias,
        ]
        .into_iter()
        .flatten()
        .map(|name| name.text.as_str()),
    );
    for list in [
        &cfg.invariants,
        &cfg.properties,
        &cfg.constraints,
        &cfg.action_constraints,
        &cfg.postconditions,
    ] {
        names.extend(list.iter().map(|name| name.text.as_str()));
    }
    // A configuration name resolves in a module context, where an alias may
    // spell the definition differently from its declared name.
    ir.modules().iter().any(|module| {
        module.context.iter().any(|(name, symbol)| {
            matches!(symbol, Symbol::Def(def) if is_java_time(*def))
                && names.contains(&name.as_str())
        })
    }) || ir
        .defs()
        .iter()
        .any(|def| def.std == Some(StdOp::TlcJavaTime) && names.contains(&def.name.as_str()))
}
