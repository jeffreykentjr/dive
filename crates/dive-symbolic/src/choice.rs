//! Spike: choices as quantified bits.
use crate::bdd::{Bdd, Bit};
use crate::error::{Error, require};
use crate::model::Cx;
use crate::ops;
use crate::value::{Enumeration, Members, Value};

pub(crate) fn enabled(cx: &Cx<'_>) -> bool {
    std::env::var_os("DIVE_SPIKE_CHOICE").is_some()
        && cx.model.doc.symmetry.is_none()
        && !cx.model.refining
}

fn fresh(cx: &mut Cx<'_>, count: usize) -> Result<Vec<Bit>, Error> {
    let start = cx.model.width + cx.model.choice_used;
    let count = u32::try_from(count).map_err(|_| Error::refusal("too many choice bits"))?;
    require(start + count <= cx.manager.pairs(), "too many choice bits")?;
    cx.model.choice_used += count;
    Ok((start..start + count).map(Bit).collect())
}

/// A subset of `domain` as one symbolic set, with the condition that it is one.
pub(crate) fn subset(cx: &mut Cx<'_>, domain: &Value) -> Result<Option<(Value, Bdd, Vec<Bit>)>, Error> {
    let Value::Members(members) = domain else { return Ok(None) };
    if !(4..=ops::SUBSET_ALPHABET).contains(&members.items.len()) {
        return Ok(None);
    }
    ops::comparable([members.items.keys()])?;
    let entries: Vec<_> = members.items.iter().map(|(k, w)| (k.clone(), w.clone())).collect();
    let bits = fresh(cx, entries.len())?;
    let mut items = Vec::new();
    let mut valid = cx.manager.constant(true);
    for ((key, when), &bit) in entries.into_iter().zip(&bits) {
        let chosen = cx.manager.current(bit)?;
        let present = cx.manager.and(&chosen, &when)?;
        let absent = cx.manager.not(&chosen)?;
        let ok = cx.manager.or(&absent, &when)?;
        valid = cx.manager.and(&valid, &ok)?;
        items.push((key, present));
    }
    let value = Members::new(items, Enumeration::Unique).into();
    Ok(Some((value, valid, bits)))
}

/// Pads each factor's unused choice bits to zero; returns the union of bits.
pub(crate) fn pad(cx: &mut Cx<'_>, factors: &mut [Bdd], used: &[Vec<Bit>]) -> Result<Vec<Bit>, Error> {
    let mut union: Vec<Bit> = used.iter().flatten().copied().collect();
    union.sort_unstable();
    union.dedup();
    for (factor, own) in factors.iter_mut().zip(used) {
        for bit in &union {
            if !own.contains(bit) {
                let b = cx.manager.current(*bit)?;
                let zero = cx.manager.not(&b)?;
                *factor = cx.manager.and(factor, &zero)?;
            }
        }
    }
    Ok(union)
}

/// One factor over fresh index bits that has one model per true alternative.
pub(crate) fn indexed(cx: &mut Cx<'_>, factors: &[Bdd]) -> Result<(Bdd, Vec<Bit>), Error> {
    let width = (usize::BITS - (factors.len() - 1).leading_zeros()) as usize;
    let bits = fresh(cx, width)?;
    let vars = bits.iter().map(|&b| cx.manager.current(b)).collect::<Result<Vec<_>, _>>()?;
    let mut out = cx.manager.constant(false);
    for (index, factor) in factors.iter().enumerate() {
        let code = cx.manager.encoding(&vars, index as u64)?;
        let term = cx.manager.and(&code, factor)?;
        out = cx.manager.or(&out, &term)?;
    }
    Ok((out, bits))
}

/// `f` with every choice bit quantified away.
pub(crate) fn project(cx: &mut Cx<'_>, f: &Bdd) -> Result<Bdd, Error> {
    if cx.model.choice_used == 0 {
        return Ok(f.clone());
    }
    let vars: Vec<_> = (cx.model.width..cx.model.width + cx.model.choice_used)
        .map(|b| Bit(b).current())
        .collect();
    cx.manager.exist(f, &vars)
}
