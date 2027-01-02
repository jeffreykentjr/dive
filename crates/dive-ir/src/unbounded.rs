//! What a report says about a `CHOOSE`, `\A` or `\E` without a domain.
//!
//! TLC has no value for such an expression. It usually stands in a definition
//! such as `None == CHOOSE v : v \notin Nat`, which is written to be replaced
//! in the configuration, so the line that is missing there is worth naming.

use std::collections::HashSet;

use crate::{DefId, DefKind, DefScope, Expr, ExprId, Ir, Level, QuantKind};

impl Ir {
    /// Whether `e` is a `CHOOSE`, `\A` or `\E` without a domain.
    fn is_unbounded(&self, e: ExprId) -> bool {
        matches!(
            self.nodes().get(e.index()).map(|node| &node.expr),
            Some(Expr::Quant { bounds, .. }) if bounds.iter().any(|bound| bound.domain.is_none())
        )
    }

    /// The definition in which the unbounded expression in the body of `def`
    /// stands, and how the configuration replaces it where it can. `None` for
    /// an unnamed assumption.
    #[must_use]
    pub fn unbounded_hint(&self, mut def: DefId) -> Option<String> {
        // A `LET` definition or a `LAMBDA` is named by what it stands in.
        while let DefScope::Local { parent }
        | DefScope::Inline { parent }
        | DefScope::LetValue { parent, .. } = self.def(def).scope
        {
            def = parent;
        }
        let found = self.def(def);
        let name = &found.name;
        if name.is_empty() {
            return None;
        }
        // A configuration names a definition of the root module or of one it
        // extends, and gives it a model value of the same name.
        let replaceable = found.kind == DefKind::Operator
            && found.params.is_empty()
            && found.level == Level::Constant
            && !found.local
            && !name.contains('!')
            && matches!(
                self.node(found.body).expr,
                Expr::Quant {
                    kind: QuantKind::Choose,
                    ..
                }
            );
        Some(if replaceable {
            format!(
                "{name} has no set to choose from. The configuration can give it a value: CONSTANT {name} = {name}"
            )
        } else {
            format!("The expression is in the definition of {name}.")
        })
    }

    /// [`Self::unbounded_hint`] for the expression `e`, when it is unbounded.
    #[must_use]
    pub fn unbounded_hint_at(&self, e: ExprId) -> Option<String> {
        if !self.is_unbounded(e) {
            return None;
        }
        let mut seen = HashSet::new();
        for (id, def) in (0_u32..).map(DefId).zip(self.defs()) {
            let mut stack = vec![def.body];
            while let Some(next) = stack.pop() {
                if next == e {
                    return self.unbounded_hint(id);
                }
                if seen.insert(next)
                    && let Some(node) = self.nodes().get(next.index())
                {
                    node.expr.for_each_child(|child| stack.push(child));
                }
            }
        }
        None
    }
}
