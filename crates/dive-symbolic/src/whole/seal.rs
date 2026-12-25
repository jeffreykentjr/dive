//! The seal of a whole-values predicate.
//!
//! The seal is an HMAC-SHA-256 under the local proof key of
//! `[format, implementation, relation, payload]`: the predicate format,
//! [`formats::IMPLEMENTATION`], everything the model was bound to except
//! its invariants, and the predicate document without its seal. So a file
//! written by this engine for this relation authorizes its transition
//! obligations for any list of invariants, and nothing else does: another
//! implementation (the Python engine included), other sources, another key
//! or any other change to the document.
//!
//! The Python engine binds the document's JSON members; this engine binds
//! the SHA-256 of the `serde` JSON of the same [`SymbolicInput`] without
//! `invariants`. Seals of the two engines never authenticate each other
//! anyway, since each binds its own implementation.
//!
//! Ported from `scripts/symbolic/finite_values.py` (`seal`).

use std::fmt::Write as _;

use sha2::{Digest as _, Sha256};

use super::Model;
use super::search::State;
use crate::error::Error;
use crate::formats;
use crate::input::SymbolicInput;
use crate::pyjson::Json;
use crate::seal;

/// The SHA-256, in lower-case hex, of the `serde` JSON of `input` without
/// its `invariants`: what a seal binds of the relation.
///
/// ```
/// use std::sync::Arc;
/// use dive_symbolic::input::{InputFormat, NamedExpr, Profile, SymbolicInput};
/// use dive_symbolic::whole::seal::relation;
///
/// let source = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0\n====\n";
/// let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
/// let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
/// let body = |name: &str| ir.root_def(name).map(|def| ir.def(def).body).ok_or("a definition");
/// let mut input = SymbolicInput {
///     assumptions: Vec::new(), check_deadlock: true, constants: Vec::new(),
///     action_constraints: Vec::new(),
///     constraints: Vec::new(), explicit_deadlock: false, format: InputFormat::Safety,
///     init: body("Init")?, invariants: Vec::new(), next: body("Next")?,
///     overrides: Default::default(), profile: Profile::Tlc, specification: None,
///     init_properties: Vec::new(),
///     step_properties: None, symmetry: None, ir: Arc::clone(&ir), temporal: Vec::new(),
/// };
/// let bare = relation(&input)?;
/// input.invariants.push(NamedExpr { name: "Inv".into(), expr: body("Inv")? });
/// assert_eq!(relation(&input)?, bare);
/// input.check_deadlock = false;
/// assert_ne!(relation(&input)?, bare);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
///
/// # Errors
///
/// [`Error::Bug`] when the document cannot be written as JSON.
pub fn relation(input: &SymbolicInput) -> Result<String, Error> {
    let unwritable = |error: serde_json::Error| Error::Bug(format!("a bound document: {error}"));
    let mut value = serde_json::to_value(input).map_err(unwritable)?;
    if let serde_json::Value::Object(members) = &mut value {
        members.remove("invariants");
    }
    let bytes = serde_json::to_vec(&value).map_err(unwritable)?;
    let mut text = String::with_capacity(64);
    for byte in Sha256::digest(&bytes).as_slice() {
        // Writing to a String cannot fail.
        let _ = write!(text, "{byte:02x}");
    }
    Ok(text)
}

/// What a seal of `payload` signs for the model in `state`.
///
/// # Errors
///
/// As [`relation`].
pub fn context(state: &State, payload: &Json) -> Result<Json, Error> {
    Ok(Json::Array(vec![
        Json::from(formats::WHOLE_PREDICATE),
        Json::from(formats::IMPLEMENTATION.as_str()),
        Json::from(relation(&state.doc)?),
        payload.clone(),
    ]))
}

/// The seal of `payload` for this model's relation under `key`, as 64
/// lower-case hex digits.
///
/// # Errors
///
/// As [`relation`], or [`Error::Bug`] for a key that is not
/// [`seal::KEY_BYTES`] long.
pub fn seal(model: &Model, payload: &Json, key: &[u8]) -> Result<String, Error> {
    seal::sign(key, &context(model.state(), payload)?)
}
