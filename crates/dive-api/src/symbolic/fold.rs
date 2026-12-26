//! When SMT may keep a constant's already computed value.
//!
//! The exporter evaluated the closed, pure definition successfully. That
//! alone is insufficient: a comparison that succeeded under TLA+ rules
//! may fault under TLC's. Admit only expressions whose comparisons have
//! integer operands, including inside arguments and both arms of an IF.
//! Everything else goes through the ordinary definedness checks.

use dive_ir::{Arg, BuiltinOp, DefId, DefScope, Expr, ExprId, Ir, OpRef, SlotKind, StdOp};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Integer,
    Truth,
    Sequence,
    Text,
}

struct Check<'a> {
    ir: &'a Ir,
    remaining: u32,
    needs_value: bool,
}

pub(super) fn use_value(ir: &Ir, target: DefId) -> bool {
    // A bound on visits also limits expansion of shared LET definitions.
    let mut check = Check {
        ir,
        remaining: 256,
        needs_value: false,
    };
    check.kind(target, ir.def(target).body).is_some() && check.needs_value
}

impl Check<'_> {
    fn kind(&mut self, frame: DefId, e: ExprId) -> Option<Kind> {
        use Kind::{Integer, Sequence, Text, Truth};
        self.remaining = self.remaining.checked_sub(1)?;
        let ir = self.ir;
        match ir.expr(e) {
            Expr::Num(_) => Some(Integer),
            Expr::Str(_) => Some(Text),
            Expr::Bool(_) => Some(Truth),
            Expr::Local(r) if r.up == 0 => match ir.def(frame).frame.get(r.slot.0 as usize)?.kind {
                SlotKind::Param => Some(Integer),
                SlotKind::LetValue(d) => self.kind(frame, ir.def(d).body),
                _ => None,
            },
            Expr::Let { body, .. } => self.kind(frame, *body),
            Expr::Tuple(items) => {
                for &item in items {
                    self.kind(frame, item)?;
                }
                Some(Sequence)
            }
            Expr::If { cond, then, other } => {
                if self.kind(frame, *cond)? != Truth {
                    return None;
                }
                let result = self.kind(frame, *then)?;
                (self.kind(frame, *other)? == result).then_some(result)
            }
            Expr::Builtin {
                op: BuiltinOp::Eq | BuiltinOp::Neq,
                args,
            } => args
                .iter()
                .all(|&arg| self.kind(frame, arg) == Some(Integer))
                .then_some(Truth),
            Expr::Apply { callee, args } => {
                let kinds = args
                    .iter()
                    .map(|arg| match arg {
                        Arg::Expr { expr, .. } => self.kind(frame, *expr),
                        Arg::Op { .. } => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                match callee {
                    OpRef::Std(op) => self.standard(*op, &kinds),
                    OpRef::Def(d) => {
                        let def = ir.def(*d);
                        if !def.recursive
                            || def.scope != DefScope::TopLevel
                            || def.source.is_some()
                            || def.std.is_some()
                            || !kinds.iter().all(|&k| k == Integer)
                        {
                            return None;
                        }
                        // Direct recursion over integers. Check the body once
                        // under the inductive hypothesis for smaller calls.
                        self.needs_value = true;
                        if *d == frame || self.kind(*d, def.body)? == Integer {
                            Some(Integer)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn standard(&mut self, op: StdOp, args: &[Kind]) -> Option<Kind> {
        use Kind::{Integer, Sequence};
        use StdOp::{
            IntegersDiv, IntegersExpt, IntegersMinus, IntegersNeg, IntegersPlus, IntegersTimes,
            NaturalsDiv, NaturalsExpt, NaturalsMinus, NaturalsPlus, NaturalsTimes, SequencesConcat,
            SequencesLen, SequencesTail,
        };
        match (op, args) {
            (IntegersNeg, [Integer])
            | (
                IntegersPlus | IntegersMinus | IntegersTimes | IntegersDiv | NaturalsPlus
                | NaturalsMinus | NaturalsTimes | NaturalsDiv,
                [Integer, Integer],
            )
            | (SequencesLen, [Sequence]) => Some(Integer),
            (SequencesTail, [Sequence]) => Some(Sequence),
            (IntegersExpt | NaturalsExpt, [Integer, Integer]) => {
                self.needs_value = true;
                Some(Integer)
            }
            (SequencesConcat, [Sequence, Sequence]) => {
                self.needs_value = true;
                Some(Sequence)
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn an_integer_result_does_not_exclude_a_comparison_fault() -> Result<(), String> {
        let source = r#"---- MODULE Fold ----
EXTENDS Integers
D == IF {1,"a"} = {"a",1} THEN 2^3 ELSE 0
RECURSIVE F(_)
F(x) == IF x = 0 THEN (IF {1,"a"} = {"a",1} THEN 1 ELSE 0) ELSE F(x-1)
E == F(2)
===="#;
        let analysis =
            dive_sema::analyze_source("Fold.tla", source, &dive_sema::Options::default());
        let ir = super::super::lower(&analysis).map_err(|e| e.message().to_owned())?;
        for name in ["D", "E"] {
            let def = ir.root_def(name).ok_or_else(|| name.to_owned())?;
            assert!(!super::use_value(&ir, def), "{name}");
        }
        Ok(())
    }
}
