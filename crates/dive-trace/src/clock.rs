//! Where a simulation may read the clock (D-055).
//!
//! `TLCGet("duration")` reads the seconds since the run started, which no
//! replay can know. A simulation serves it only where its value can decide
//! nothing but whether the run stops: inside the value argument of
//! `TLCSet("exit", _)`. `TLCSet` is `TRUE` whatever its arguments are, so the
//! clock then changes neither which states a check admits nor the verdict of
//! any state: it decides only where the run stops. The simulator and the
//! validator decide the same way, from the IR alone.

use dive_ir::{Arg, Expr, ExprId, Ir, OpRef, StdOp};

/// Whether every `TLCGet("duration")` in `ir` lies syntactically inside the
/// value argument of a `TLCSet("exit", _)`, in the same definition body.
///
/// # Errors
///
/// The feature that keeps the clock out, by name: a `TLCGet("duration")`
/// elsewhere (in a check, an action, or a definition that an exit argument
/// calls), a `TLCGet` whose key is not a literal, `TLCGet` passed as an
/// operator argument, or a `TLCSet("exit", _)` inside another's value.
pub fn clock_decides_only_exit(ir: &Ir) -> Result<(), String> {
    let count = ir.expr_frames().len();
    let ids = || (0..count).filter_map(|i| u32::try_from(i).ok().map(ExprId));
    let std = |callee: &OpRef| match callee {
        OpRef::Std(op) => Some(*op),
        OpRef::Def(def) => ir.def(*def).std,
        _ => None,
    };
    let literal = |id: ExprId| match ir.expr(id) {
        Expr::Str(text) => Some(text.as_ref()),
        _ => None,
    };
    let mut inside = vec![false; count];
    for id in ids() {
        if let Expr::Apply { callee, args } = ir.expr(id)
            && std(callee) == Some(StdOp::TlcTLCSet)
            && let [Arg::Expr { expr: key, .. }, Arg::Expr { expr: value, .. }] = args.as_ref()
            && literal(*key) == Some("exit")
        {
            let mut work = vec![*value];
            while let Some(next) = work.pop() {
                if let Some(seen) = inside.get_mut(next.index())
                    && !*seen
                {
                    *seen = true;
                    ir.expr(next).for_each_child(|child| work.push(child));
                }
            }
        }
    }
    for id in ids() {
        let Expr::Apply { callee, args } = ir.expr(id) else {
            continue;
        };
        for arg in args {
            if let Arg::Op { op, .. } = arg
                && std(op) == Some(StdOp::TlcTLCGet)
            {
                return Err("TLCGet passed as an operator argument, with the clock".to_owned());
            }
        }
        // An exit nested in another's value would end the outer argument's
        // clock dependence early in the simulator's bookkeeping.
        if std(callee) == Some(StdOp::TlcTLCSet)
            && inside.get(id.index()).copied().unwrap_or(false)
            && let Some(Arg::Expr { expr: key, .. }) = args.first()
            && literal(*key) == Some("exit")
        {
            return Err(
                "TLCSet(\"exit\", _) inside the value of another, with the clock".to_owned(),
            );
        }
        if std(callee) != Some(StdOp::TlcTLCGet) {
            continue;
        }
        let key = match args.as_ref() {
            [Arg::Expr { expr, .. }] => *expr,
            _ => continue,
        };
        match ir.expr(key) {
            Expr::Str(text) if text.as_ref() == "duration" => {
                if !inside.get(id.index()).copied().unwrap_or(false) {
                    return Err(
                        "TLCGet(\"duration\") outside the value of TLCSet(\"exit\", _)".to_owned(),
                    );
                }
            }
            Expr::Str(_) | Expr::Num(_) => {}
            _ => return Err("TLCGet of a computed key, with the clock".to_owned()),
        }
    }
    Ok(())
}
