//! The value operators of the `TLC` module (`tlc2.module.TLC`): `:>`, `@@`
//! `Assert`, `Permutations` and `ToString` (printed by `crate::print`), and
//! the effects `Print` and `PrintT`, whose output the machine keeps in
//! order (`Machine::printed`), and `RandomElement`, which draws from the
//! machine's stream (`crate::random`), and `TLCGet`/`TLCSet`, against the
//! run's registers. `TLCEval` lists the elements of a lazy set. `Randomization!RandomSubset` and `RandomSetOfSubsets`
//! draw from the same stream. The reference is `dive-eval`'s `std` module
//! (`TlcMakeFcn`, `combine_fcn`, `TlcAssert`, `permutations`).

use dive_ir::StdOp;

use super::{arg, arg_error, enumerable, exc, refuse, wrong_value};
use crate::compare;
use crate::eval::Machine;
use crate::node::Kind;
use crate::strings::StringOrder;
use crate::{Error, Handle};

pub(super) fn implements(op: StdOp) -> bool {
    matches!(
        op,
        StdOp::TlcMakeFcn
            | StdOp::TlcCombineFcn
            | StdOp::TlcAssert
            | StdOp::TlcPermutations
            | StdOp::TlcToString
            | StdOp::TlcPrint
            | StdOp::TlcPrintT
            | StdOp::TlcRandomElement
            | StdOp::TlcTLCGet
            | StdOp::TlcTLCSet
            | StdOp::TlcTLCEval
            | StdOp::RandomizationRandomSubset
            | StdOp::RandomizationRandomSetOfSubsets
    )
}

pub(super) fn call(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    match op {
        StdOp::TlcMakeFcn => {
            let (d, e) = (arg(args, 0)?, arg(args, 1)?);
            // In the default profile a key holding an unbuilt literal (ADR
            // 0172 rule 1) is built: `{TRUE, 1} :> 7` has one point whose
            // identity the readings settle.
            let d = if m.heap.store().semantics().tlc_comparisons
                || crate::compare::materialized(&m.heap, d, 0)?
            {
                d
            } else {
                m.work_norm(d)?
            };
            crate::compare::require_materialized(&m.heap, &[d])?;
            Ok(m.heap.fcn_sorted(&[d], &[e]))
        }
        StdOp::TlcCombineFcn => combine(m, op, arg(args, 0)?, arg(args, 1)?),
        StdOp::TlcAssert => {
            let a = arg(args, 0)?;
            if a.as_bool() == Some(true) {
                return Ok(a);
            }
            Err(exc(
                2132,
                "The first argument of Assert evaluated to FALSE; the second argument was:",
            ))
        }
        StdOp::TlcPermutations => permutations(m, op, arg(args, 0)?),
        StdOp::TlcPrint => {
            let (a, b) = (arg(args, 0)?, arg(args, 1)?);
            let text = format!(
                "{}  {}",
                crate::print::pretty(&mut m.heap, a)?,
                crate::print::pretty(&mut m.heap, b)?
            );
            m.print(text)?;
            Ok(b)
        }
        StdOp::TlcPrintT => {
            let text = crate::print::pretty(&mut m.heap, arg(args, 0)?)?;
            m.print(text)?;
            Ok(Handle::TRUE)
        }
        StdOp::TlcRandomElement => random_element(m, op, arg(args, 0)?),
        StdOp::RandomizationRandomSubset | StdOp::RandomizationRandomSetOfSubsets => {
            draw(m, op, args)
        }
        StdOp::TlcTLCGet | StdOp::TlcTLCSet => register(m, op, args),
        StdOp::TlcTLCEval => listed(m, arg(args, 0)?),
        StdOp::TlcToString => {
            let text = crate::print::tlc_string(&mut m.heap, arg(args, 0)?)?;
            m.heap.string(&text)
        }
        _ => Err(Error::internal("not a TLC operator")),
    }
}

/// `TLCEval(v)`: the value `v`, a set by its elements. `Nat`, `Int` and
/// `Seq(S)` stay as they are; any other infinite set is an error, as in TLC.
fn listed(m: &mut Machine, v: Handle) -> Result<Handle, Error> {
    if matches!(
        m.heap.kind(v),
        None | Some(Kind::Nat | Kind::Int | Kind::SeqSet)
    ) || crate::eval::axes_unbuilt(&m.heap, v, 0)
    {
        // A set of values TLA+ does not compare is still that set.
        return Ok(v);
    }
    let set = m.work_norm(v)?;
    if m.heap
        .kind(set)
        .is_some_and(|kind| kind.is_symbolic() || kind == Kind::SetPred)
    {
        let mut elements = m.work_elements(set)?;
        return Ok(m.heap.set_from(&mut elements));
    }
    Ok(set)
}

/// `TLCGet(key)` or `TLCSet(key, value)`: `TLCGet("level")` from the
/// machine, any other key against the run's registers,
/// on the arguments converted to reference
/// values and the result converted back.
fn register(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    use crate::eval::CheckerAccess;
    let finite_refusal = || Error::unsupported("native finite mode TLCGet/TLCSet host access");
    match m.checker_access {
        CheckerAccess::Full => {}
        CheckerAccess::Level if op == StdOp::TlcTLCGet => {}
        CheckerAccess::Simulation if matches!(op, StdOp::TlcTLCGet | StdOp::TlcTLCSet) => {}
        CheckerAccess::Level | CheckerAccess::Denied | CheckerAccess::Simulation => {
            return Err(finite_refusal());
        }
    }

    let Some(p) = m.heap.store().printer().cloned() else {
        return Err(refuse(op, "registers without the model's names (M1 core)"));
    };
    let mut vals = Vec::with_capacity(args.len());
    for &h in args {
        vals.push(
            crate::print::to_value(
                &mut m.heap,
                &p.names,
                h,
                p.ctx,
                crate::print::Conversion::Report,
            )
            .map_err(Error::unsupported)?,
        );
    }
    if op == StdOp::TlcTLCGet
        && matches!(vals.first(), Some(dive_value::Value::Str(k)) if k.as_str() == "level")
    {
        return Handle::int(m.level)
            .ok_or_else(|| Error::unsupported("a level beyond the core's integers (M1 core)"));
    }
    if m.checker_access == CheckerAccess::Simulation {
        return simulation_register(m, op, &vals, p.ctx);
    }
    if m.checker_access != CheckerAccess::Full {
        return Err(finite_refusal());
    }
    let Some(registers) = m.heap.store().registers().cloned() else {
        return Err(refuse(
            op,
            "registers outside a model-checking run (M1 core)",
        ));
    };
    if op == StdOp::TlcTLCSet {
        m.heap.store().note_register_write();
    } else {
        m.heap.store().note_register_read(m.level);
    }
    let out = registers.call(op, &vals)?;
    crate::convert::from_value(&mut m.heap, &out, p.ctx)
}

/// Simulation's `TLCGet` and `TLCSet` (D-057), on converted arguments:
/// `"diameter"` is [`Machine::trace_number`], `"duration"` the whole
/// seconds since the run started when the plan reads it only to choose when
/// to stop, `"config"` the run's, and `TLCSet("exit", TRUE)` a stop request
/// that the driver reports as a stop. `TLCSet` returns `TRUE`, as TLC's does.
fn simulation_register(
    m: &mut Machine,
    op: StdOp,
    vals: &[dive_value::Value],
    ctx: dive_value::Ctx,
) -> Result<Handle, Error> {
    use dive_value::Value;
    let refusal = |key: &str| {
        Error::unsupported(format!(
            "simulation TLC{}({key:?}) host access",
            if op == StdOp::TlcTLCSet { "Set" } else { "Get" }
        ))
    };
    let Some(Value::Str(key)) = vals.first() else {
        return Err(Error::unsupported(
            "simulation TLCGet/TLCSet of an integer register",
        ));
    };
    let key = key.as_str();
    match (op, key) {
        (StdOp::TlcTLCGet, "diameter") => Handle::int(m.trace_number)
            .ok_or_else(|| Error::unsupported("a trace number beyond the core's integers")),
        (StdOp::TlcTLCGet, "duration") => {
            let Some(access) = m.simulation.filter(|access| access.duration) else {
                return Err(Error::unsupported(
                    "TLCGet(\"duration\") outside the comparison that is the condition of TLCSet(\"exit\", ...), where elapsed time would change a result",
                ));
            };
            let seconds = i64::try_from(access.started.elapsed().as_secs()).unwrap_or(i64::MAX);
            // TLC's `(int) (millis / 1000)`; beyond 2^31 - 1 seconds TLC
            // overflows, which no run reaches.
            Handle::int(seconds.min(i64::from(i32::MAX)))
                .ok_or_else(|| Error::internal("elapsed seconds outside the inline integers"))
        }
        (StdOp::TlcTLCGet, "config") => {
            let Some(registers) = m.heap.store().registers().cloned() else {
                return Err(refusal(key));
            };
            let out = registers.call(op, vals)?;
            crate::convert::from_value(&mut m.heap, &out, ctx)
        }
        (StdOp::TlcTLCSet, "exit") => {
            if matches!(vals.get(1), Some(Value::Bool(true))) {
                m.request_exit();
            }
            Ok(Handle::TRUE)
        }
        _ => Err(refusal(key)),
    }
}

/// `RandomElement(S)`, drawn by `dive-stdlib`'s operator from the
/// machine's stream, on `S` converted with its lazy form.
fn random_element(m: &mut Machine, op: StdOp, s: Handle) -> Result<Handle, Error> {
    let s = if s.is_compound() && m.heap.view(s).is_lazy() {
        m.work_norm(s)?
    } else {
        s
    };
    let simulation = m.draw.as_ref().is_some_and(|stream| stream.simulation());
    // A simulation draw is any member of its set, so it need not follow
    // TLC's per-component order on a lazily held set.
    if !simulation && let Some(why) = draw_ambiguous(m, s) {
        return Err(refuse(op, why));
    }
    draw(m, op, &[s])
}

/// A draw of `op` on `args` from the machine's stream, on the arguments
/// converted with their lazy forms, so that a set such as `[D -> R]` is
/// never enumerated to draw from it.
fn draw(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    let simulation = m.draw.as_ref().is_some_and(|stream| stream.simulation());
    if simulation && m.in_enabled > 0 {
        return Err(refuse(
            op,
            "inside ENABLED in simulation, where one draw cannot show that an action is disabled",
        ));
    }
    let Some(p) = m.heap.store().printer().cloned() else {
        return Err(refuse(op, "a draw without the model's names (M1 core)"));
    };
    let mut values = Vec::with_capacity(args.len());
    for &h in args {
        values.push(
            crate::print::to_value(
                &mut m.heap,
                &p.names,
                h,
                p.ctx,
                crate::print::Conversion::Draw,
            )
            .map_err(Error::unsupported)?,
        );
    }
    let Some(stream) = m.draw.as_mut() else {
        return Err(refuse(
            op,
            "a draw outside the search's random streams (M1 core)",
        ));
    };
    m.draws += 1;
    let out = stream.draw(op, &values, p.ctx)?;
    let out = crate::convert::from_value(&mut m.heap, &out, p.ctx)?;
    record(m, out)
}

/// Keeps a drawn value in the machine's log, interned so that it outlives
/// the generator's heap, when the engine records draws.
pub(super) fn record(m: &mut Machine, out: Handle) -> Result<Handle, Error> {
    if m.random_log.is_none() {
        return Ok(out);
    }
    let kept = m.heap.intern_exact(out)?;
    if let Some(log) = &mut m.random_log {
        log.push(kept);
    }
    Ok(kept)
}

/// Why TLC might draw otherwise from `s`: one value per component from a
/// lazy `[S -> T]`, `[a : S]` or `S \X T`, which the core may hold
/// enumerated when the plan builds such sets.
fn draw_ambiguous(m: &Machine, s: Handle) -> Option<&'static str> {
    if !s.is_compound() || !m.heap.store().lazy_sets() {
        return None;
    }
    let v = m.heap.view(s);
    match v.kind {
        Kind::Set => v
            .values()
            .iter()
            .any(|&e| {
                e.is_compound() && matches!(m.heap.view(e).kind, Kind::IntFcn | Kind::Fcn)
            })
            .then_some(
                "an enumerated set of functions, which TLC may hold as a lazy function, record or product set and draw from per component (M1 core)",
            ),
        Kind::FcnSet | Kind::RecSet | Kind::Product | Kind::Subset => {
            v.data.iter().find_map(|&d| draw_ambiguous(m, d))
        }
        _ => None,
    }
}

/// A function's entries, `None` for a value that is not a function.
fn pairs(m: &Machine, op: StdOp, h: Handle) -> Result<Option<Vec<(Handle, Handle)>>, Error> {
    if !h.is_compound() {
        return Ok(None);
    }
    let v = m.heap.view(h);
    match v.kind {
        Kind::IntFcn => {
            let mut out = Vec::with_capacity(v.data.len());
            for (k, &x) in (v.lo..).zip(v.data) {
                let k = Handle::int(k).ok_or_else(|| Error::internal("function domain"))?;
                out.push((k, x));
            }
            Ok(Some(out))
        }
        Kind::Fcn => Ok(Some(
            v.keys()
                .iter()
                .copied()
                .zip(v.values().iter().copied())
                .collect(),
        )),
        Kind::Lambda => Err(refuse(op, "a function argument the core keeps lazy")),
        _ => Ok(None),
    }
}

/// `f @@ g`: `f`'s entries, then those of `g` whose argument is not in
/// `f`'s domain, compared with `equals` (TLC's `TLC.CombineFcn`).
fn combine(m: &mut Machine, op: StdOp, f: Handle, g: Handle) -> Result<Handle, Error> {
    let Some(mut out) = pairs(m, op, f)? else {
        return Err(arg_error("first", "@@", "function"));
    };
    let Some(second) = pairs(m, op, g)? else {
        return Err(arg_error("second", "@@", "function"));
    };
    let n1 = out.len();
    for (d, x) in second {
        let mut found = false;
        for &(d1, _) in &out[..n1] {
            if compare::equals(&m.heap, d, d1)? {
                found = true;
                break;
            }
        }
        if !found {
            out.push((d, x));
        }
    }
    out.sort_unstable_by(|a, b| m.heap.cmp(a.0, b.0));
    let keys: Vec<Handle> = out.iter().map(|p| p.0).collect();
    if compare::check_set(&m.heap, &keys).is_err() {
        return Err(refuse(
            op,
            "a domain mixing values TLC cannot compare (TLC builds it unnormalized and fails only later)",
        ));
    }
    let vals: Vec<Handle> = out.iter().map(|p| p.1).collect();
    Ok(m.heap.fcn_sorted(&keys, &vals))
}

/// `Permutations(S)`: the bijections of `S`. TLC builds them in the
/// lexicographic order of their values over `S` in TLC's order, as an
/// unnormalized set. That is the normalized order of the result when the
/// core orders `S`'s elements as TLC does: integers and booleans always,
/// strings and model values under the token order. Other domains are
/// refused.
fn permutations(m: &mut Machine, op: StdOp, s: Handle) -> Result<Handle, Error> {
    let Some(domain) = enumerable(m, op, s)? else {
        return Err(wrong_value("Permutations", "a finite set"));
    };
    let token = m.heap.store().strings().order() == StringOrder::Token;
    let ordered = domain.iter().all(|&e| {
        e.as_int().is_some()
            || e.as_bool().is_some()
            || (token && (e.as_str_id().is_some() || e.as_model_id().is_some()))
    });
    if !ordered {
        return Err(refuse(
            op,
            "a set whose order in the core may differ from TLC's, which orders the permutations",
        ));
    }
    let n = domain.len();
    let mut out = Vec::new();
    let mut idx: Vec<usize> = (0..n).collect();
    loop {
        let vals: Vec<Handle> = idx.iter().map(|&i| domain[i]).collect();
        out.push(m.heap.fcn_sorted(&domain, &vals));
        if !next_permutation(&mut idx) {
            break;
        }
    }
    Ok(m.heap.set_from(&mut out))
}

/// Advances `idx` to its next permutation in lexicographic order; false
/// after the last.
pub(super) fn next_permutation(idx: &mut [usize]) -> bool {
    let Some(i) = idx.windows(2).rposition(|w| w[0] < w[1]) else {
        return false;
    };
    let Some(j) = idx.iter().rposition(|&x| x > idx[i]) else {
        return false;
    };
    idx.swap(i, j);
    idx[i + 1..].reverse();
    true
}
