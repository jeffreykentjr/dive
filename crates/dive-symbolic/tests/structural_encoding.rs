//! The encoding of a structural sequence field is one to one (#1705).
//!
//! A sequence field of an inferred path layout holds a length and one
//! scalar per position. A position past the length could hold any of its
//! alternatives, so without a rule a sequence shorter than the capacity
//! would have several encodings, and the search would count one sequence as
//! several states. The rule is that such a position holds its first
//! alternative: `structural::canonical` keeps those states, and
//! `encode::encode` writes every assignment that way.
//!
//! These tests prove the rule by brute force on every assignment of the
//! field's bits, for capacities 0 to 3 and alphabets of 1 to 3 elements
//! (a spare code for 3):
//!
//! - every encoded state the rule keeps decodes to exactly one sequence,
//!   and every sequence the layout holds has exactly one such state, so two
//!   different padding values never decode to the same sequence;
//! - without the rule a short sequence has many encodings, so the rule is
//!   what makes the encoding unique;
//! - `Tail` and `Append`, written through `encode`, land on the one
//!   encoding of the expected sequence from every state the rule keeps.
//!
//! The frozen probe records check the same layouts end to end against the
//! Python engine's streams (`fixtures/probe-corpus/T2.toml`,
//! `path-seq-two-ways`) and `dive-api/tests/symbolic_path_sequences.rs`
//! against Core.

use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use dive_ir::{ExprId, Ir, VarId};
use dive_symbolic::allocate::{self, Plan};
use dive_symbolic::bdd::{Bdd, Bit, Manager};
use dive_symbolic::dialect::Base;
use dive_symbolic::encode;
use dive_symbolic::eval::structural;
use dive_symbolic::input::{InputFormat, SymbolicInput};
use dive_symbolic::model::{Assigned, Cx, Model, Types};
use dive_symbolic::probe::Silent;
use dive_symbolic::pyrepr::Key;
use dive_symbolic::value::{Atom, Members, Sequence, Value};
use dive_symbolic::{Error, Limits};

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

const MODULE: &str = "---- MODULE M ----\n\
                      EXTENDS Sequences\n\
                      VARIABLE s\n\
                      Init == s = <<>>\n\
                      Next == s' = s\n\
                      ====\n";

fn document() -> Outcome<SymbolicInput> {
    let analysis = dive_sema::analyze_source("M.tla", MODULE, &dive_sema::Options::default());
    if !analysis.diagnostics().is_empty() {
        return Err(format!("{:?}", analysis.diagnostics()));
    }
    let ir: Arc<Ir> = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
    let body = |name: &str| -> Outcome<ExprId> {
        ir.root_def(name)
            .map(|def| ir.def(def).body)
            .ok_or_else(|| format!("no {name}"))
    };
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: false,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body("Init")?,
        invariants: Vec::new(),
        next: body("Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    })
}

/// The elements `"e0"`, `"e1"`, ... of an alphabet of `size`.
fn alphabet(size: usize) -> Vec<Key> {
    (0..size)
        .map(|index| Key::Str(format!("e{index}")))
        .collect()
}

/// Every sequence over `elements` of length at most `capacity`, shortest
/// first.
fn sequences(elements: &[Key], capacity: usize) -> Vec<Vec<Key>> {
    let mut all = vec![Vec::new()];
    let mut layer = vec![Vec::new()];
    for _ in 0..capacity {
        let mut next = Vec::new();
        for prefix in &layer {
            for element in elements {
                let mut longer: Vec<Key> = prefix.clone();
                longer.push(element.clone());
                next.push(longer);
            }
        }
        all.extend(next.iter().cloned());
        layer = next;
    }
    all
}

/// One assignment of the state bits, bit `i` from bit `i` of `code`.
fn point(width: u32, code: u64) -> Vec<(Bit, bool)> {
    (0..width)
        .map(|bit| (Bit(bit), (code >> bit) & 1 == 1))
        .collect()
}

/// The truth of `f` at `point`.
fn holds(manager: &mut Manager, f: &Bdd, point: &[(Bit, bool)]) -> Outcome<bool> {
    let value = manager.restrict(f, point).map_err(text)?;
    if manager.is_true(&value) {
        Ok(true)
    } else if manager.is_false(&value) {
        Ok(false)
    } else {
        Err("a function of bits outside the layout".to_owned())
    }
}

/// What one layout of `s` gives, read over every assignment of its bits.
struct Read {
    /// The assignments that hold no spare code, as bit codes.
    encoded: Vec<u64>,
    /// The assignments `structural::canonical` keeps among them.
    canonical: Vec<u64>,
    /// The sequence each encoded assignment decodes to, if any.
    decoded: BTreeMap<u64, Vec<Key>>,
    /// The code `Tail(s)` writes from each kept non-empty assignment.
    tails: BTreeMap<u64, u64>,
    /// The code `Append(s, e0)` writes from each kept assignment shorter
    /// than the capacity.
    appends: BTreeMap<u64, u64>,
}

/// The next-state code `bits` writes from the state `code`: a bit `bits`
/// leaves out keeps its value.
fn written(
    manager: &mut Manager,
    width: u32,
    bits: &dive_symbolic::model::Bits,
    code: u64,
) -> Outcome<u64> {
    let at = point(width, code);
    let mut next = code;
    for (bit, function) in bits.iter() {
        let mask = 1_u64 << bit.0;
        if holds(manager, function, &at)? {
            next |= mask;
        } else {
            next &= !mask;
        }
    }
    Ok(next)
}

/// The bits the assignment of `value` to `s` under `guard` writes.
fn write(cx: &mut Cx<'_>, value: Value, guard: &Bdd) -> Outcome<dive_symbolic::model::Bits> {
    let mut assigned = Assigned::new();
    assigned.insert(VarId(0), value);
    encode::encode(cx, &assigned, Some(guard)).map_err(text)
}

/// Lays out `s` as a structural sequence of `capacity` over `elements` and
/// reads it over every assignment of its bits.
#[allow(clippy::too_many_lines, reason = "one walk over every assignment")]
fn read(capacity: usize, elements: &[Key]) -> Outcome<Read> {
    let doc = document()?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut probe = Silent;
    let mut cx = Cx::new(
        &doc.ir,
        &mut manager,
        &mut model,
        &Base,
        &limits,
        &mut probe,
    );
    let truth = cx.manager.constant(true);
    let element: Members = elements
        .iter()
        .map(|key| (key.clone(), truth.clone()))
        .collect();
    let mut types = Types::new();
    types.insert(VarId(0), Value::seq_space(capacity, element.into()));
    cx.model.types = types.clone();
    let plan = Plan {
        order_by_path: true,
        table_order: None,
        state_bit_limit: 64,
    };
    allocate::allocate(&mut cx, &types, &[], &plan).map_err(text)?;
    let width = cx.model.width;
    let Some(Value::Sequence(current)) = cx.model.state.get(&VarId(0)).cloned() else {
        return Err("s is not laid out as a structural sequence".to_owned());
    };
    // No spare code in any field: the encoded states.
    let mut spare = cx.manager.constant(false);
    let leaves: Vec<_> = cx.model.layout.values().cloned().collect();
    for leaf in leaves {
        let Some(choices) = leaf.choices else {
            continue;
        };
        let mut currents = Vec::new();
        for bit in &leaf.bits {
            currents.push(cx.manager.current(*bit).map_err(text)?);
        }
        for (code, key) in choices.iter().enumerate() {
            if key.is_padding() {
                let pattern = cx
                    .manager
                    .encoding(&currents, u64::try_from(code).map_err(|e| e.to_string())?)
                    .map_err(text)?;
                spare = cx.manager.or(&spare, &pattern).map_err(text)?;
            }
        }
    }
    let canonical = structural::canonical(&mut cx).map_err(text)?;
    let decoding = structural::to_atom(&mut cx, &current).map_err(text)?;

    // The writes of Tail and Append from the current sequence.
    let lengths = current.len.0.clone();
    let mut nonempty = cx.manager.constant(false);
    let mut room = cx.manager.constant(false);
    for (key, guard) in lengths.iter() {
        let Key::Int(length) = key else { continue };
        if *length > 0 {
            nonempty = cx.manager.or(&nonempty, guard).map_err(text)?;
        }
        if usize::try_from(*length).is_ok_and(|length| length < capacity) {
            room = cx.manager.or(&room, guard).map_err(text)?;
        }
    }
    let tail_bits = if capacity > 0 {
        cx.context = Some(nonempty.clone());
        let tail = structural::tail(&mut cx, &current, "Tail").map_err(text)?;
        cx.context = None;
        Some(write(&mut cx, tail, &nonempty)?)
    } else {
        None
    };
    let append_bits = if capacity > 0 {
        let first: Value = Atom::from_iter([(elements[0].clone(), truth.clone())]).into();
        let longer = structural::append(&mut cx, &current, &first).map_err(text)?;
        let Value::Sequence(longer) = longer else {
            return Err("Append of a structural sequence is not one".to_owned());
        };
        // Keep the lengths that fit; a longer one escapes the layout.
        let mut fits = Atom::default();
        for (key, guard) in longer.len.0.iter() {
            if matches!(key, Key::Int(length) if usize::try_from(*length).is_ok_and(|length| length <= capacity))
            {
                let kept = cx.manager.and(guard, &room).map_err(text)?;
                fits.0.insert(key.clone(), kept);
            }
        }
        let longer = Sequence {
            len: fits,
            slots: longer.slots.clone(),
        };
        Some(write(&mut cx, longer.into(), &room)?)
    } else {
        None
    };

    let mut out = Read {
        encoded: Vec::new(),
        canonical: Vec::new(),
        decoded: BTreeMap::new(),
        tails: BTreeMap::new(),
        appends: BTreeMap::new(),
    };
    for code in 0..1_u64 << width {
        let at = point(width, code);
        if holds(cx.manager, &spare, &at)? {
            continue;
        }
        out.encoded.push(code);
        let mut found = Vec::new();
        for (key, condition) in decoding.0.iter() {
            if holds(cx.manager, condition, &at)? {
                found.push(key.clone());
            }
        }
        match found.as_slice() {
            [] => {}
            [Key::Tuple(items)] => {
                out.decoded.insert(code, items.clone());
            }
            more => return Err(format!("state {code:b} decodes to {more:?}")),
        }
        if !holds(cx.manager, &canonical, &at)? {
            continue;
        }
        out.canonical.push(code);
        if let Some(bits) = &tail_bits
            && holds(cx.manager, &nonempty, &at)?
        {
            out.tails
                .insert(code, written(cx.manager, width, bits, code)?);
        }
        if let Some(bits) = &append_bits
            && holds(cx.manager, &room, &at)?
        {
            out.appends
                .insert(code, written(cx.manager, width, bits, code)?);
        }
    }
    Ok(out)
}

#[test]
fn every_sequence_has_exactly_one_encoding() -> Outcome<()> {
    for capacity in 0..=3 {
        for size in 1..=3 {
            let elements = alphabet(size);
            let read = read(capacity, &elements)?;
            let all = sequences(&elements, capacity);
            // Each kept state decodes to one sequence of the layout...
            let mut encodings: HashMap<Vec<Key>, Vec<u64>> = HashMap::new();
            for code in &read.canonical {
                let sequence = read.decoded.get(code).ok_or_else(|| {
                    format!("{capacity}/{size}: kept state {code:b} decodes to nothing")
                })?;
                encodings.entry(sequence.clone()).or_default().push(*code);
            }
            // ... and each sequence of the layout is exactly one kept state:
            // no two padding values decode to the same sequence.
            for sequence in &all {
                let codes = encodings.get(sequence).cloned().unwrap_or_default();
                assert_eq!(
                    codes.len(),
                    1,
                    "{capacity}/{size}: {sequence:?} has the kept encodings {codes:?}"
                );
            }
            assert_eq!(
                encodings.len(),
                all.len(),
                "{capacity}/{size}: kept states decode outside the layout"
            );
            assert_eq!(read.canonical.len(), all.len(), "{capacity}/{size}");
        }
    }
    Ok(())
}

#[test]
fn without_the_pin_a_short_sequence_has_many_encodings() -> Outcome<()> {
    let elements = alphabet(2);
    let read = read(3, &elements)?;
    let empty = read
        .encoded
        .iter()
        .filter(|code| read.decoded.get(code).is_some_and(Vec::is_empty))
        .count();
    // Any of 2 elements at each of the 3 positions past the length.
    assert_eq!(empty, 8);
    let kept = read
        .canonical
        .iter()
        .filter(|code| read.decoded.get(code).is_some_and(Vec::is_empty))
        .count();
    assert_eq!(kept, 1);
    Ok(())
}

#[test]
fn tail_and_append_write_the_one_encoding() -> Outcome<()> {
    for capacity in 1..=3 {
        for size in 1..=3 {
            let elements = alphabet(size);
            let read = read(capacity, &elements)?;
            let kept: std::collections::BTreeSet<u64> = read.canonical.iter().copied().collect();
            for (code, sequence) in &read.decoded {
                if !kept.contains(code) {
                    continue;
                }
                if !sequence.is_empty() {
                    let next = read
                        .tails
                        .get(code)
                        .ok_or_else(|| format!("no Tail from {sequence:?}"))?;
                    assert!(kept.contains(next), "{capacity}/{size}: Tail({sequence:?})");
                    assert_eq!(read.decoded.get(next), Some(&sequence[1..].to_vec()));
                }
                if sequence.len() < capacity {
                    let next = read
                        .appends
                        .get(code)
                        .ok_or_else(|| format!("no Append from {sequence:?}"))?;
                    assert!(
                        kept.contains(next),
                        "{capacity}/{size}: Append({sequence:?})"
                    );
                    let mut longer = sequence.clone();
                    longer.push(elements[0].clone());
                    assert_eq!(read.decoded.get(next), Some(&longer));
                }
            }
        }
    }
    Ok(())
}

/// A value with no alternative under its guard must fail, not be written as
/// code 0, the first alternative.
#[test]
fn a_guarded_value_without_an_alternative_is_a_bug() -> Outcome<()> {
    let doc = document()?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut probe = Silent;
    let mut cx = Cx::new(
        &doc.ir,
        &mut manager,
        &mut model,
        &Base,
        &limits,
        &mut probe,
    );
    let truth = cx.manager.constant(true);
    let element: Members = alphabet(2)
        .into_iter()
        .map(|key| (key, truth.clone()))
        .collect();
    let mut types = Types::new();
    types.insert(VarId(0), Value::seq_space(1, element.into()));
    cx.model.types = types.clone();
    let plan = Plan {
        order_by_path: true,
        table_order: None,
        state_bit_limit: 64,
    };
    allocate::allocate(&mut cx, &types, &[], &plan).map_err(text)?;
    let value: Value = Sequence {
        len: std::iter::once((Key::Int(1), truth.clone())).collect::<Atom>(),
        slots: vec![Atom::default().into()],
    }
    .into();
    let mut assigned = Assigned::new();
    assigned.insert(VarId(0), value);
    match encode::encode(&mut cx, &assigned, Some(&truth)) {
        Err(Error::Bug(message)) if message.contains("no alternative") => {}
        other => return Err(format!("{other:?}")),
    }
    let never = cx.manager.constant(false);
    encode::encode(&mut cx, &assigned, Some(&never)).map_err(text)?;
    Ok(())
}
