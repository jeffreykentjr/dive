//! TLC's value printing.
//!
//! [`to_tlc_string`] ports the `toString` methods of `tlc2.value.impl` (tlaplus
//! `94d0c50`), including which lazy sets TLC expands when printing:
//! - `SUBSET S` when `|S| < 7`;
//! - `[S -> T]`, `[a : S]` and `S \X T` when they have fewer than 2000 elements
//!   (`TLCGlobals.enumBound`);
//! - filters and maps always;
//! - intervals never (`1..3`, or `{}` when empty).
//!
//! [`print_value`] adds TLC's pretty-printer ([`ppr`], a port of `tlc2.pprint`), as
//! `Print`, `PrintT`, error messages and counterexample states use it.

#![allow(
    clippy::many_single_char_names,
    reason = "ports keep short operand names (a, b, s, t, x, y)"
)]

use std::fmt::Write as _;

use crate::atom::Atom;
use crate::ctx::Ctx;
use crate::enumerate;
use crate::error::Result;
use crate::order::total_cmp;
use crate::stream::elems_in;
use crate::value::{FcnRepr, Set, SetRepr, Value};
use crate::walk::{Listed as Rewritten, Question, once};

pub use crate::pprint::{WIDTH, ppr, ppr_width};

/// `v` with every empty string written as the empty sequence, at any depth.
///
/// TLA+ makes `""` and `<<>>` one value, so under TLA+ comparisons an
/// operator that returns a value's text (`ToString`, `ToJson`) reads it
/// through this form. A value holding no empty string is returned as it is.
///
/// # Errors
/// A set or function that cannot be rebuilt.
///
/// # Examples
/// ```
/// use dive_value::{Ctx, Interner, Value, print};
///
/// let names = Interner::new();
/// let ctx = Ctx::default();
/// let v = Value::tuple(vec![Value::string(&names, "")]);
/// let written = print::empty_string_as_sequence(&v, ctx)?;
/// assert_eq!(print::to_tlc_string(&written, ctx)?, "<<<<>>>>");
/// # Ok::<(), dive_value::ValueError>(())
/// ```
pub fn empty_string_as_sequence(v: &Value, ctx: Ctx) -> Result<Value> {
    let _text = Text::begin(FULL);
    Ok(rewrite_empty_strings(v, ctx, &mut Rewritten::default())?.unwrap_or_else(|| v.clone()))
}

/// [`empty_string_as_sequence`], `None` for a value it does not change.
fn rewrite_empty_strings(v: &Value, ctx: Ctx, done: &mut Rewritten) -> Result<Option<Value>> {
    if let Some(rewritten) = done.get(v) {
        // What does not change is kept as itself.
        return Ok((!crate::walk::one(&rewritten, v)).then_some(rewritten));
    }
    let _guard = crate::depth::Guard::enter()?;
    Text::value()?;
    let rewritten = rewrite_parts(v, ctx, done)?;
    done.keep(v, rewritten.as_ref().unwrap_or(v));
    Ok(rewritten)
}

fn rewrite_parts(v: &Value, ctx: Ctx, done: &mut Rewritten) -> Result<Option<Value>> {
    Ok(match v {
        Value::Str(a) if a.as_str().is_empty() => Some(Value::tuple(Vec::new())),
        Value::Fcn(f) => {
            let mut changed = false;
            let mut pairs = Vec::with_capacity(f.len());
            for (k, x) in f.iter() {
                let key = rewrite_empty_strings(&k, ctx, done)?;
                let value = rewrite_empty_strings(x, ctx, done)?;
                changed |= key.is_some() || value.is_some();
                pairs.push((key.unwrap_or(k), value.unwrap_or_else(|| x.clone())));
            }
            if !changed {
                return Ok(None);
            }
            if f.as_tuple().is_some() {
                return Ok(Some(Value::tuple(
                    pairs.into_iter().map(|(_, x)| x).collect(),
                )));
            }
            let fields: Option<Vec<_>> = pairs
                .iter()
                .map(|(k, x)| match k {
                    Value::Str(a) => Some((a.clone(), x.clone())),
                    _ => None,
                })
                .collect();
            Some(match fields {
                Some(fields) if f.is_record_literal() => Value::record(fields, ctx)?,
                // A `""` argument among other strings is now `<<>>` among
                // strings, a domain TLC's comparisons would reject.
                _ => Value::fcn_canonical(pairs, ctx)?,
            })
        }
        Value::Set(s) => {
            let mut each = |items: &[Value]| -> Result<Option<Vec<Value>>> {
                let written = items
                    .iter()
                    .map(|x| rewrite_empty_strings(x, ctx, done))
                    .collect::<Result<Vec<_>>>()?;
                Ok(written.iter().any(Option::is_some).then(|| {
                    written
                        .into_iter()
                        .zip(items)
                        .map(|(new, old)| new.unwrap_or_else(|| old.clone()))
                        .collect()
                }))
            };
            match s.repr() {
                SetRepr::Enum | SetRepr::Raw(_) => match each(&s.quiet_elements(ctx)?)? {
                    // Sorted as they are: rebuilding through a set
                    // constructor would refuse a lazy element such as `Nat`.
                    Some(mut elements) => {
                        elements.sort_by(|a, b| total_cmp(a, b, ctx.order));
                        elements.dedup_by(|a, b| total_cmp(a, b, ctx.order).is_eq());
                        Some(Value::Set(Set::from_sorted(ctx.order, elements)))
                    }
                    None => None,
                },
                SetRepr::Subset(b) => {
                    rewrite_empty_strings(b, ctx, done)?.map(|b| Value::subset(b, ctx))
                }
                SetRepr::Seq(r) => {
                    rewrite_empty_strings(r, ctx, done)?.map(|r| Value::seq_set(r, ctx))
                }
                SetRepr::FcnSet(d, r) => each(&[d.clone(), r.clone()])?
                    .map(|p| Value::fcn_set(p[0].clone(), p[1].clone(), ctx)),
                SetRepr::Product(fs) => each(fs)?.map(|fs| Value::product(fs, ctx)),
                SetRepr::RcdSet(fs) => {
                    let sets: Vec<Value> = fs.iter().map(|(_, x)| x.clone()).collect();
                    match each(&sets)? {
                        Some(sets) => Some(Value::record_set(
                            fs.iter().map(|(a, _)| a.clone()).zip(sets).collect(),
                            ctx,
                        )?),
                        None => None,
                    }
                }
                SetRepr::Interval(..)
                | SetRepr::Nat
                | SetRepr::Int
                | SetRepr::Strings
                | SetRepr::Deferred(_) => None,
            }
        }
        Value::Bool(_) | Value::Int(_) | Value::BigInt(_) | Value::Str(_) | Value::Model(_) => None,
    })
}

thread_local! {
    static LEFT: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}

/// The most values one text shows.
const FULL: u64 = 1 << 33;

/// The most values the text in an error message shows.
const BRIEF: u64 = 1 << 20;

/// The bytes of a string that are written between two checks.
const TEXT_PIECE: usize = 1 << 16;

/// The text being written. A value whose parts share theirs, such as
/// `v \X v` of such a set, has a text far longer than itself, so a text counts
/// the values it shows. A text inside another counts for the outer one.
struct Text(bool);

impl Text {
    fn begin(most: u64) -> Self {
        let first = LEFT.with(|left| {
            let first = left.get().is_none();
            if first {
                left.set(Some(most));
            }
            first
        });
        Self(first)
    }

    /// Counts one value more.
    fn value() -> Result<()> {
        crate::stop::tick();
        LEFT.with(|left| match left.get() {
            Some(0) => Err(crate::room::out_of_room()),
            Some(n) => {
                left.set(Some(n - 1));
                Ok(())
            }
            None => Ok(()),
        })
    }

    /// Counts the steps of `more` bytes of one string and makes room for them.
    /// Storage that is large is asked for, at most twice what there is, with
    /// what its reader may copy.
    fn room(more: usize, out: &mut String) -> Result<()> {
        const MOST: usize = crate::room::MAX_TEXT_BYTES;
        crate::stop::ticks(u32::try_from(more / 64).unwrap_or(u32::MAX));
        if out.len() + more > MOST {
            Self::end();
            return Err(crate::room::long_text());
        }
        let bytes = out.capacity();
        // Every character of the string may be escaped.
        let needed = 64 + 2 * more;
        if bytes - out.len() >= needed || bytes < crate::room::LARGE_ALLOCATION {
            return Ok(());
        }
        let wanted = (2 * bytes).min(MOST + needed).max(out.len() + needed);
        let copied = 2 * wanted as u64;
        if !crate::room::memory_allows(copied).unwrap_or(copied <= crate::room::MAX_SET_BYTES) {
            Self::end();
            return Err(crate::room::out_of_room());
        }
        out.reserve_exact(wanted - out.len());
        Ok(())
    }

    /// Lets this text show no more values.
    fn end() {
        LEFT.with(|left| {
            if left.get().is_some() {
                left.set(Some(0));
            }
        });
    }
}

impl Drop for Text {
    fn drop(&mut self) {
        if self.0 {
            LEFT.with(|left| left.set(None));
        }
    }
}

/// Runs `write`, whose texts are for an error message: one that would show
/// more than [`BRIEF`] values is not written.
pub(crate) fn brief<T>(write: impl FnOnce() -> T) -> T {
    let _text = Text::begin(BRIEF);
    write()
}

/// The text of `v` in an error message: TLC's pretty-printed form, or a
/// placeholder naming its kind for one of more than 2^20 values.
///
/// ```
/// use dive_value::{Ctx, Value, print::describe};
/// assert_eq!(describe(&Value::from(2), Ctx::tlc()), "2");
/// ```
#[must_use]
pub fn describe(v: &Value, ctx: Ctx) -> String {
    brief(|| ppr(&to_tlc_string_lenient(v, ctx)))
}

/// [`print_value`] for an error message: a value that raises an error while it
/// is written has the text of [`describe`], and so has one of more than 2^20
/// values.
///
/// ```
/// use dive_value::{Ctx, Value, print::error_text};
/// assert_eq!(error_text(&Value::from(2), Ctx::tlc()), "2");
/// ```
#[must_use]
pub fn error_text(v: &Value, ctx: Ctx) -> String {
    brief(|| print_value(v, ctx).unwrap_or_else(|_| to_tlc_string_lenient(v, ctx)))
}

/// `Value.toStringUnchecked()`: the single-line form, with errors raised while
/// deciding how to print a lazy set propagated (as in `Print` and `ToString`).
///
/// ```
/// use dive_value::{Ctx, Interner, Value, print::to_tlc_string};
/// let ctx = Ctx::tlc();
/// let names = Interner::new();
/// let v = Value::set(vec![Value::from(2), Value::from(1)], ctx)?;
/// assert_eq!(to_tlc_string(&v, ctx)?, "{1, 2}");
/// let s = Value::string(&names, "a\"b");
/// assert_eq!(to_tlc_string(&s, ctx)?, r#""a\"b""#);
/// # Ok::<(), dive_value::ValueError>(())
/// ```
///
/// # Errors
/// Normalization errors of unnormalized sets, and errors raised while sizing or
/// enumerating a lazy set that TLC would expand.
pub fn to_tlc_string(v: &Value, ctx: Ctx) -> Result<String> {
    let _text = Text::begin(FULL);
    let mut out = String::new();
    write_value(
        v,
        ctx,
        Mode {
            swallow: false,
            mark: true,
            converted_products: false,
        },
        &mut out,
    )?;
    Ok(out)
}

/// [`to_tlc_string`] for an error message, which does not show a value of more
/// than 2^20 parts.
///
/// ```
/// use dive_value::{Ctx, Value, print::message_text};
/// assert_eq!(message_text(&Value::from(2), Ctx::tlc())?, "2");
/// # Ok::<(), dive_value::ValueError>(())
/// ```
///
/// # Errors
/// As [`to_tlc_string`], and for a value of more parts.
pub fn message_text(v: &Value, ctx: Ctx) -> Result<String> {
    brief(|| to_tlc_string(v, ctx))
}

/// `Value.toString()`: like [`to_tlc_string`], but errors raised while deciding whether
/// to expand a lazy set are swallowed (the set is printed in its lazy form), as TLC
/// does when building error messages. Never fails; an unprintable value prints as a
/// placeholder naming its kind.
#[must_use]
pub fn to_tlc_string_lenient(v: &Value, ctx: Ctx) -> String {
    let _text = Text::begin(FULL);
    let mut out = String::new();
    match write_value(
        v,
        ctx,
        Mode {
            swallow: true,
            mark: true,
            converted_products: false,
        },
        &mut out,
    ) {
        Ok(()) => out,
        Err(_) => format!("<unprintable {}>", v.kind_name()),
    }
}

/// What `Print`/`PrintT` print for a value: `Values.ppr(v.toStringUnchecked())`.
///
/// # Errors
/// As [`to_tlc_string`].
pub fn print_value(v: &Value, ctx: Ctx) -> Result<String> {
    Ok(ppr(&to_tlc_string(v, ctx)?))
}

/// Fallible `Values.ppr(v.toString())` for an argument diagnostic.
///
/// Like TLC's checked rendering, this swallows failures while choosing a lazy
/// expansion, then propagates failures while printing its selected or symbolic
/// form. Concrete empty Products convert before their unused axes normalize.
/// Existing infallible diagnostic callers retain [`to_tlc_string_lenient`].
/// Callers retain their conversion guards for unproved Product shapes; the
/// empty-conversion proof covers explicit storage, 32-bit intervals and nested
/// Products, in source order. Other lazy forms keep their established renderer.
///
/// ```
/// use dive_value::{Ctx, Value, print::print_error_value};
/// let ctx = Ctx::tlc();
/// let value = Value::product(vec![Value::nat(ctx), Value::empty_set(ctx)], ctx);
/// assert_eq!(print_error_value(&value, ctx)?, "(Nat \\X {})");
/// # Ok::<(), dive_value::ValueError>(())
/// ```
///
/// # Errors
/// Normalization and nested rendering errors outside TLC's expansion-selection
/// catch. An unprintable fallback is never replaced with a placeholder.
pub fn print_error_value(v: &Value, ctx: Ctx) -> Result<String> {
    let _text = Text::begin(FULL);
    let mut out = String::new();
    write_value(
        v,
        ctx,
        Mode {
            swallow: true,
            mark: true,
            converted_products: true,
        },
        &mut out,
    )?;
    Ok(ppr(&out))
}

/// A state as TLC prints it in a counterexample (`TLCStateMut.toString`): one
/// `/\ x = value` line per variable, or `x = value` when there is a single variable.
/// Each value is pretty-printed on its own, at width 80.
///
/// # Errors
/// As [`to_tlc_string`].
pub fn format_state(vars: &[(&str, &Value)], ctx: Ctx) -> Result<String> {
    let mut out = String::new();
    if let [(name, v)] = vars {
        let _ = writeln!(out, "{name} = {}", ppr(&to_tlc_string(v, ctx)?));
        return Ok(out);
    }
    for (name, v) in vars {
        let _ = writeln!(out, "/\\ {name} = {}", ppr(&to_tlc_string(v, ctx)?));
    }
    Ok(out)
}

/// `StringValue.PrintVersion`: escapes `"`, `\`, tab, newline, form feed and carriage
/// return.
#[must_use]
pub fn escape_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    escape_into(s, &mut out);
    out
}

fn escape_into(s: &str, out: &mut String) {
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\u{000C}' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            c => out.push(c),
        }
    }
}

/// `FcnRcdValue.isName`: whether a string field prints in record syntax.
fn is_name(s: &str) -> bool {
    let mut has_letter = false;
    let mut len = 0usize;
    for u in s.encode_utf16() {
        len += 1;
        if u == u16::from(b'_') {
            continue;
        }
        let Some(c) = char::from_u32(u32::from(u)) else {
            // A lone surrogate is neither a letter nor a digit in Java.
            return false;
        };
        if !java_is_letter_or_digit(c) {
            return false;
        }
        has_letter |= java_is_letter(c);
    }
    has_letter && (len < 4 || !(s.starts_with("WF_") || s.starts_with("SF_")))
}

/// `Character.isLetter`, exact for ASCII; Unicode's alphabetic property otherwise.
pub(crate) fn java_is_letter(c: char) -> bool {
    if c.is_ascii() {
        c.is_ascii_alphabetic()
    } else {
        c.is_alphabetic()
    }
}

/// `Character.isLetterOrDigit`, exact for ASCII; Unicode's alphanumeric property
/// otherwise.
pub(crate) fn java_is_letter_or_digit(c: char) -> bool {
    if c.is_ascii() {
        c.is_ascii_alphanumeric()
    } else {
        c.is_alphanumeric()
    }
}

/// How a value is being printed.
#[derive(Clone, Copy)]
struct Mode {
    /// Swallow errors raised while deciding how to print a lazy set (`toString`).
    swallow: bool,
    /// Print as TLC does, normalizing unnormalized sets as a side effect. Off only
    /// for `Debug`, which must not change anything observable.
    mark: bool,
    /// Use Product.toSetEnum demand for the fallible diagnostic boundary only.
    converted_products: bool,
}

/// The `Debug` form: TLC's printing, without normalizing anything and without
/// failing on what TLC would expand.
pub(crate) fn to_debug_string(v: &Value) -> Option<String> {
    let _text = Text::begin(FULL);
    let mut out = String::new();
    let mode = Mode {
        swallow: true,
        mark: false,
        converted_products: false,
    };
    write_value(v, Ctx::default(), mode, &mut out).ok()?;
    Some(out)
}

fn write_list<'a>(
    items: impl Iterator<Item = &'a Value>,
    ctx: Ctx,
    mode: Mode,
    out: &mut String,
) -> Result<()> {
    for (i, v) in items.enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        write_value(v, ctx, mode, out)?;
    }
    Ok(())
}

/// The size estimate TLC uses to decide whether to expand `[S -> T]`.
fn fcn_set_bound(d: &Value, r: &Value, ctx: Ctx, mode: Mode) -> Result<u128> {
    if crate::tlc::is_empty(d, ctx)? {
        return Ok(1);
    }
    let dsz = component_size(d, ctx, mode)?;
    let rsz = u128::from(component_size(r, ctx, mode)?);
    let mut sz: u128 = 1;
    let mut i = 0;
    while i < dsz && sz <= 2_147_483_647 {
        sz *= rsz;
        i += 1;
    }
    Ok(sz)
}

/// The size estimate TLC uses to decide whether to expand `[a : S]` and `S \X T`.
fn product_bound<'a>(comps: impl Iterator<Item = &'a Value>, ctx: Ctx, mode: Mode) -> Result<u128> {
    let mut sz: u128 = 1;
    for c in comps {
        let n = u128::from(component_size(c, ctx, mode)?);
        if n == 0 {
            return Ok(0);
        }
        if sz <= 2_147_483_647 {
            sz *= n;
        }
    }
    Ok(sz)
}

fn component_size(v: &Value, ctx: Ctx, mode: Mode) -> Result<u64> {
    match v {
        Value::Set(s)
            if mode.converted_products
                && matches!(s.repr(), SetRepr::Product(_))
                && concrete_empty(v, 0) == Some(true) =>
        {
            // Product.size checks isEmpty before sizing any of its axes.
            Ok(0)
        }
        Value::Set(s) if mode.mark => s.size(ctx),
        Value::Set(s) => enumerate::quiet_size(s)
            .and_then(|n| u64::try_from(n).ok())
            .ok_or_else(|| crate::stream::not_enumerable(v, ctx)),
        Value::Fcn(f) => Ok(f.len() as u64),
        _ => Err(crate::stream::not_enumerable(v, ctx)),
    }
}

/// Read-only, bounded `Value.isEmpty` on explicit, interval and Product storage.
/// Unknown earlier operands decline before inspecting a later empty operand.
fn concrete_empty(value: &Value, depth: u8) -> Option<bool> {
    if depth >= 64 {
        return None;
    }
    let Value::Set(set) = value else {
        return None;
    };
    if let Some(values) = set.stored_elements() {
        return Some(values.is_empty());
    }
    if let Some((lo, hi)) = set.as_interval() {
        return match (lo.to_i64(), hi.to_i64()) {
            (Some(lo), Some(hi)) if hi < lo => Some(true),
            (Some(lo), Some(hi)) => hi
                .checked_sub(lo)
                .and_then(|n| n.checked_add(1))
                .filter(|&n| n <= i64::from(i32::MAX))
                .map(|_| false),
            _ => None,
        };
    }
    let axes = set.as_product()?;
    let empty: std::result::Result<_, ()> = once(Question::Explicit, set, || {
        for axis in axes {
            if concrete_empty(axis, depth + 1).ok_or(())? {
                return Ok(Some(1));
            }
        }
        Ok(Some(0))
    });
    empty.ok().map(|empty| empty == Some(1))
}

/// TLC's `TLCGlobals.enumBound`.
const ENUM_BOUND: u128 = 2000;

#[allow(
    clippy::too_many_lines,
    reason = "one arm per TLC toString method, kept together for comparison"
)]
fn write_value(v: &Value, ctx: Ctx, mode: Mode, out: &mut String) -> Result<()> {
    let _guard = crate::depth::Guard::enter()?;
    Text::value()?;
    Text::room(0, out)?;
    match v {
        Value::Bool(b) => out.push_str(if *b { "TRUE" } else { "FALSE" }),
        Value::Int(_) | Value::BigInt(_) => {
            let _ = write!(out, "{}", v.as_int().unwrap_or(crate::Int::ZERO));
        }
        Value::Str(a) => {
            out.push('"');
            let mut rest = a.as_str();
            while !rest.is_empty() {
                let piece = rest.floor_char_boundary(TEXT_PIECE);
                let (now, later) = rest.split_at(piece);
                Text::room(now.len(), out)?;
                escape_into(now, out);
                rest = later;
            }
            out.push('"');
        }
        Value::Model(a) => out.push_str(a.as_str()),
        Value::Fcn(f) => write_fcn(f, ctx, mode, out)?,
        Value::Set(s) => write_set(s, ctx, mode, out)?,
    }
    Ok(())
}

#[inline(never)]
fn write_fcn(f: &crate::Fcn, ctx: Ctx, mode: Mode, out: &mut String) -> Result<()> {
    match &f.0.repr {
        FcnRepr::Tuple(e) => {
            out.push_str("<<");
            write_list(e.iter(), ctx, mode, out)?;
            out.push_str(">>");
        }
        // `RecordValue.toString` always uses record syntax; a string-domain
        // `FcnRcdValue` only when every field is a name (`isRcd`).
        FcnRepr::Record(fs)
            if f.is_record_literal() || fs.iter().all(|(a, _)| is_name(a.as_str())) =>
        {
            let mut fields: Vec<(Atom, Value)> = fs.to_vec();
            if f.order() != ctx.order {
                fields.sort_by(|a, b| a.0.cmp_with(&b.0, ctx.order));
            }
            out.push('[');
            for (i, (a, x)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(a.as_str());
                out.push_str(" |-> ");
                write_value(x, ctx, mode, out)?;
            }
            out.push(']');
        }
        _ => {
            let mut pairs: Vec<(Value, Value)> = f.iter().map(|(d, x)| (d, x.clone())).collect();
            if f.order() != ctx.order {
                pairs.sort_by(|a, b| a.0.cmp_with(&b.0, ctx.order));
            }
            out.push('(');
            for (i, (d, x)) in pairs.iter().enumerate() {
                if i > 0 {
                    out.push_str(" @@ ");
                }
                write_value(d, ctx, mode, out)?;
                out.push_str(" :> ");
                write_value(x, ctx, mode, out)?;
            }
            out.push(')');
        }
    }
    Ok(())
}

// An enumeration error can print the very set whose enumeration failed.
// Retrying that expansion repeats the error indefinitely, even for a shallow
// acyclic value. Keep the original error and let lenient printing use its
// existing symbolic fallback. This does not change value nesting limits.
thread_local! {
    static EXPANDING: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}

struct Expansion;
impl Expansion {
    fn enter(set: &crate::Set) -> Result<Self> {
        let id = std::sync::Arc::as_ptr(&set.0) as usize;
        let added = EXPANDING.with(|active| {
            let mut active = active.borrow_mut();
            if active.contains(&id) {
                false
            } else {
                active.push(id);
                true
            }
        });
        if added {
            Ok(Self)
        } else {
            Err(crate::error::ValueError::new(
                crate::error::ErrorKind::NotEnumerable,
                "Cannot expand a set again while printing its enumeration error.",
            ))
        }
    }
}
impl Drop for Expansion {
    fn drop(&mut self) {
        EXPANDING.with(|active| {
            active.borrow_mut().pop();
        });
    }
}

#[inline(never)]
#[allow(
    clippy::too_many_lines,
    reason = "one arm per TLC toString method of a set, kept together for comparison"
)]
fn write_set(s: &crate::Set, ctx: Ctx, mode: Mode, out: &mut String) -> Result<()> {
    let expand = |decide: Result<bool>| -> Result<bool> {
        match decide {
            Ok(b) => Ok(b),
            Err(_) if mode.swallow => Ok(false),
            Err(e) => Err(e),
        }
    };
    let enumerated = |out: &mut String| -> Result<()> {
        let _expansion = Expansion::enter(s)?;
        let elems = if mode.mark {
            elems_in(s, ctx, true)?
        } else {
            s.quiet_elements(ctx)?
        };
        out.push('{');
        write_list(elems.iter(), ctx, mode, out)?;
        out.push('}');
        Ok(())
    };
    match s.repr() {
        SetRepr::Enum | SetRepr::Raw(_) | SetRepr::Deferred(_) => enumerated(out)?,
        SetRepr::Interval(lo, hi) => {
            if lo <= hi {
                let _ = write!(out, "{lo}..{hi}");
            } else {
                out.push_str("{}");
            }
        }
        SetRepr::Subset(b) => {
            if expand(component_size(b, ctx, mode).map(|n| n < 7))? {
                enumerated(out)?;
            } else {
                out.push_str("SUBSET ");
                if matches!(b, Value::Set(t) if t.as_interval().is_some()) {
                    out.push('(');
                    write_value(b, ctx, mode, out)?;
                    out.push(')');
                } else {
                    write_value(b, ctx, mode, out)?;
                }
            }
        }
        SetRepr::FcnSet(d, r) => {
            let small = expand(fcn_set_bound(d, r, ctx, mode).map(|n| n < ENUM_BOUND))?;
            let printed = small && {
                let mut tmp = String::new();
                match enumerated(&mut tmp) {
                    Ok(()) => {
                        out.push_str(&tmp);
                        true
                    }
                    Err(_) if mode.swallow => false,
                    Err(e) => return Err(e),
                }
            };
            if !printed {
                out.push('[');
                write_value(d, ctx, mode, out)?;
                out.push_str(" -> ");
                write_value(r, ctx, mode, out)?;
                out.push(']');
            }
        }
        SetRepr::RcdSet(fs) => {
            if expand(product_bound(fs.iter().map(|(_, x)| x), ctx, mode).map(|n| n < ENUM_BOUND))?
            {
                enumerated(out)?;
            } else {
                out.push('[');
                for (i, (a, x)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(a.as_str());
                    out.push_str(": ");
                    write_value(x, ctx, mode, out)?;
                }
                out.push(']');
            }
        }
        SetRepr::Product(fs) => {
            if mode.converted_products {
                return write_error_product(s, fs, ctx, mode, out);
            }
            if expand(product_bound(fs.iter(), ctx, mode).map(|n| n < ENUM_BOUND))? {
                enumerated(out)?;
            } else if !fs.is_empty() {
                out.push('(');
                for (i, x) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" \\X ");
                    }
                    write_value(x, ctx, mode, out)?;
                }
                out.push(')');
            }
        }
        SetRepr::Nat => out.push_str("Nat"),
        SetRepr::Int => out.push_str("Int"),
        SetRepr::Strings => out.push_str("STRING"),
        SetRepr::Seq(r) => {
            out.push_str("Seq(");
            write_value(r, ctx, mode, out)?;
            out.push(')');
        }
    }
    Ok(())
}

/// `SetOfTuplesValue.toString` catches expansion selection, including conversion,
/// but renders the resulting collection or original axes outside that catch.
fn write_error_product(
    set: &crate::Set,
    axes: &[Value],
    ctx: Ctx,
    mode: Mode,
    out: &mut String,
) -> Result<()> {
    let expanded: Result<_> = (|| {
        let bound = product_bound(axes.iter(), ctx, mode)?;
        if bound >= ENUM_BOUND {
            return Ok(None);
        }
        if bound == 0 && concrete_empty(&Value::Set(set.clone()), 0) == Some(true) {
            return Ok(Some((std::sync::Arc::from([]), None)));
        }
        let guard = Expansion::enter(set)?;
        let elems = elems_in(set, ctx, true)?;
        Ok(Some((elems, Some(guard))))
    })();
    match expanded {
        Err(error)
            if matches!(
                error.kind(),
                crate::ErrorKind::Interrupted { .. }
                    | crate::ErrorKind::Unsupported
                    | crate::ErrorKind::DeferredError { .. }
                    | crate::ErrorKind::DiveLimit
                    | crate::ErrorKind::Codec
            ) =>
        {
            // Host control and deferred evaluator provenance are not a TLC
            // expansion exception that this boundary can safely discard.
            return Err(error);
        }
        Ok(Some((elems, _guard))) => {
            out.push('{');
            write_list(elems.iter(), ctx, mode, out)?;
            out.push('}');
        }
        Ok(None) | Err(_) => {
            if !axes.is_empty() {
                out.push('(');
                for (i, axis) in axes.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" \\X ");
                    }
                    write_value(axis, ctx, mode, out)?;
                }
                out.push(')');
            }
        }
    }
    Ok(())
}
