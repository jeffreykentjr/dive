//! Receipts, seals and the obligation cache.
//!
//! With a local proof key, a checked predicate carries a receipt of the
//! transition obligations it discharged, so a later check of the same
//! predicate against the same relation can skip them, and a named-induction
//! proof keeps a cache of the obligations it has already discharged. Both are
//! authenticated with HMAC-SHA-256 over [`pyjson::pack`] bytes, and both bind
//! [`formats::IMPLEMENTATION`]: an artifact signed by another implementation,
//! the Python engine included, does not authenticate and its obligations are
//! discharged again.
//!
//! The key arrives as bytes and so does a cache file; nothing here reads or
//! writes a file. No key byte is printed, by `Debug` or in an error.
//!
//! # What the key protects
//!
//! Whoever can write a receipt or a cache file but does not hold the key can
//! make dive forget results (delete, truncate or corrupt the file, or put an
//! older authentic file back) and nothing else: every row dive trusts was
//! signed under the key for exactly this context. Whoever holds the key can
//! make dive skip any obligation.
//!
//! Ported from `scripts/symbolic/obligation_receipt.py` and
//! `verified_obligations.py`. The content identities are
//! [`Identities`].

use std::collections::{BTreeSet, HashSet};
use std::fmt::{self, Write as _};

use hmac::{Hmac, KeyInit as _, Mac as _};
use num_bigint::BigInt;
use sha2::{Digest as _, Sha256};

use crate::bdd::{Bdd, Manager};
use crate::count::Identities;
use crate::error::Error;
use crate::formats;
use crate::ordered::OrderedMap;
use crate::pyjson::{self, Json};

/// The length of a proof key, in bytes.
pub const KEY_BYTES: usize = 32;
/// The most rows (action digests or obligation tokens) a receipt or a cache
/// may list.
pub const MAX_ROWS: usize = 100_000;
/// The most action groups a cache may hold.
pub const MAX_GROUPS: usize = 1024;
/// The largest cache file that is read. A caller reads at most one byte more
/// and passes what it got to [`ObligationCache::open`].
pub const MAX_CACHE_BYTES: usize = 8 << 20;

/// The length of a digest or a MAC in lower-case hex.
const HEX: usize = 64;
/// The deepest nesting a cache file may have.
const MAX_DEPTH: usize = 512;
/// The most digits of an integer in a cache file: `CPython`'s limit.
const MAX_INT_DIGITS: usize = 4300;

fn hex(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        // Writing to a String cannot fail.
        let _ = write!(text, "{byte:02x}");
    }
    text
}

/// The bytes `text` names, when it is exactly 64 lower-case hex digits. Any
/// other text cannot equal a MAC this module writes.
fn unhex(text: &str) -> Option<[u8; 32]> {
    let digits = text.as_bytes();
    if digits.len() != HEX {
        return None;
    }
    let nibble = |digit: u8| match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        _ => None,
    };
    let mut bytes = [0; 32];
    for (byte, &[high, low]) in bytes.iter_mut().zip(digits.as_chunks::<2>().0) {
        *byte = nibble(high)? << 4 | nibble(low)?;
    }
    Some(bytes)
}

/// Whether `value` is a string of 64 ASCII characters: the shape Python
/// requires of a row or a MAC before it looks any further.
fn is_row(value: &Json) -> bool {
    value
        .as_str()
        .is_some_and(|text| text.len() == HEX && text.is_ascii())
}

fn keyed(key: &[u8], message: &[u8]) -> Result<Hmac<Sha256>, Error> {
    let wrong = || Error::Bug(format!("a proof key is {KEY_BYTES} bytes"));
    if key.len() != KEY_BYTES {
        return Err(wrong());
    }
    let mut mac = Hmac::<Sha256>::new_from_slice(key).map_err(|_| wrong())?;
    mac.update(message);
    Ok(mac)
}

/// The SHA-256 of [`pyjson::pack`] of `value`, as lower-case hex: how every
/// context, token and layout digest is made.
///
/// ```
/// use dive_symbolic::{seal, Json};
///
/// // sha256 of the bytes ["a",1]
/// assert_eq!(
///     seal::digest(&Json::Array(vec![Json::from("a"), Json::from(1_u64)]))?,
///     "135f17a475a61afdeeaf3759ad2e45ad1c7abb192395abe47e41fc8e395dc1a9"
/// );
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// None for a value [`pyjson::pack`] accepts, which is every value.
pub fn digest(value: &Json) -> Result<String, Error> {
    Ok(hex(&Sha256::digest(pyjson::pack(value)?)))
}

/// The HMAC-SHA-256 of [`pyjson::pack`] of `context` under `key`, as
/// lower-case hex.
///
/// ```
/// use dive_symbolic::{seal, Json};
///
/// let context = Json::Array(vec![Json::from("format-v1"), Json::from(7_u64)]);
/// let seal = seal::sign(&[7; 32], &context)?;
/// assert_eq!(seal.len(), 64);
/// assert!(seal::verify(&[7; 32], &context, &seal)?);
/// assert!(!seal::verify(&[8; 32], &context, &seal)?);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// [`Error::Bug`] for a key that is not [`KEY_BYTES`] long.
pub fn sign(key: &[u8], context: &Json) -> Result<String, Error> {
    Ok(hex(&keyed(key, &pyjson::pack(context)?)?
        .finalize()
        .into_bytes()))
}

/// Whether `signature` is the seal of `context` under `key`. The comparison
/// takes the same time wherever the two differ. Only the exact text
/// [`sign`] writes verifies: 64 lower-case hex digits.
///
/// ```
/// use dive_symbolic::{seal, Json};
///
/// let seal = seal::sign(&[1; 32], &Json::Null)?;
/// assert!(seal::verify(&[1; 32], &Json::Null, &seal)?);
/// assert!(!seal::verify(&[1; 32], &Json::Null, &seal.to_uppercase())?);
/// assert!(!seal::verify(&[1; 32], &Json::Null, "")?);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// [`Error::Bug`] for a key that is not [`KEY_BYTES`] long.
pub fn verify(key: &[u8], context: &Json, signature: &str) -> Result<bool, Error> {
    let mac = keyed(key, &pyjson::pack(context)?)?;
    Ok(unhex(signature).is_some_and(|tag| mac.verify_slice(&tag).is_ok()))
}

/// `key` bound to `implementation`: the HMAC-SHA-256 of [`pyjson::pack`] of
/// `["dive-symbolic-bound-key-v1", implementation]` under `key`, itself a
/// key of [`KEY_BYTES`]. A caller that covers more sources than
/// [`formats::IMPLEMENTATION`] signs with the key bound to its own identity,
/// so an artifact a build with other sources signed does not authenticate.
///
/// ```
/// use dive_symbolic::seal;
///
/// let one = seal::bound_key(&[7; 32], "dive 1 sources a")?;
/// assert_eq!(one.len(), seal::KEY_BYTES);
/// assert_ne!(one, seal::bound_key(&[7; 32], "dive 1 sources b")?);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// [`Error::Bug`] for a key that is not [`KEY_BYTES`] long.
pub fn bound_key(key: &[u8], implementation: &str) -> Result<Vec<u8>, Error> {
    let context = Json::Array(vec![
        Json::from("dive-symbolic-bound-key-v1"),
        Json::from(implementation),
    ]);
    Ok(keyed(key, &pyjson::pack(&context)?)?
        .finalize()
        .into_bytes()
        .to_vec())
}

/// One effect of a relation: its guard, and the next-state function of each
/// bit it writes, by bit name.
pub type Effect = (Bdd, Vec<(String, Bdd)>);

/// Everything a closure receipt is bound to: the predicate, the input
/// encoding, the admission and the relation. The JSON parts are the ones the
/// Python engine packs: `model.names`, the layout as `[path, bit names,
/// choices]` rows, and `[constants, overrides, sorted counters, profile]`.
#[derive(Clone, Copy, Debug)]
pub struct Closure<'a> {
    /// The variable names.
    pub names: &'a Json,
    /// The layout rows.
    pub layout: &'a Json,
    /// The constants, the overrides, the counters and the profile.
    pub bindings: &'a Json,
    /// The property being proved.
    pub property: &'a str,
    /// The candidate predicate.
    pub candidate: &'a Bdd,
    /// The state constraint.
    pub constraint: &'a Bdd,
    /// The initial states.
    pub initial: &'a Bdd,
    /// The sources whose successors leave the layout.
    pub invalid_sources: &'a Bdd,
    /// The named properties, in the model's order.
    pub properties: &'a [(String, Bdd)],
    /// The effects, in the model's order. A receipt names them by position.
    pub effects: &'a [Effect],
}

/// The receipt of one candidate predicate: which effects of the relation it
/// is already known to be closed under.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::seal::{Closure, Receipt};
/// use dive_symbolic::{Error, Json, Limits};
///
/// # fn main() -> Result<(), Error> {
/// let mut m = Manager::new(&Limits::default())?;
/// let (x, truth) = (m.current(Bit(0))?, m.constant(true));
/// let nothing = m.constant(false);
/// let (names, layout, bindings) = (Json::Array(vec![]), Json::Array(vec![]), Json::Array(vec![]));
/// let effects = [(x.clone(), vec![("b0".to_owned(), nothing.clone())]), (truth.clone(), vec![])];
/// let closure = Closure {
///     names: &names,
///     layout: &layout,
///     bindings: &bindings,
///     property: "Safe",
///     candidate: &x,
///     constraint: &truth,
///     initial: &x,
///     invalid_sources: &nothing,
///     properties: &[],
///     effects: &effects,
/// };
/// let receipt = Receipt::new(&[7; 32], &mut m, &closure)?;
/// let signed = receipt.encode([1])?;
/// assert_eq!(receipt.checked(&signed)?.into_iter().collect::<Vec<_>>(), [1]);
/// // Another key, or another candidate, trusts none of it.
/// assert!(Receipt::new(&[8; 32], &mut m, &closure)?.checked(&signed)?.is_empty());
/// # Ok(())
/// # }
/// ```
#[derive(Clone)]
pub struct Receipt {
    key: Vec<u8>,
    context: String,
    actions: Vec<String>,
}

impl fmt::Debug for Receipt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Receipt")
            .field("context", &self.context)
            .field("actions", &self.actions)
            .finish_non_exhaustive()
    }
}

impl Receipt {
    /// The receipt namespace of `closure` under `key`, bound to
    /// [`formats::IMPLEMENTATION`].
    ///
    /// # Errors
    ///
    /// A stop while hashing a diagram, or [`Error::Bug`] for a key that is
    /// not [`KEY_BYTES`] long or a diagram of another manager.
    pub fn new(key: &[u8], manager: &mut Manager, closure: &Closure<'_>) -> Result<Self, Error> {
        Self::with_implementation(&formats::IMPLEMENTATION, key, manager, closure)
    }

    /// [`new`](Self::new) bound to `implementation` instead. The engine binds
    /// [`formats::IMPLEMENTATION`]; the oracle fixtures name a fixed one so
    /// that they outlive a version.
    ///
    /// # Errors
    ///
    /// As [`new`](Self::new).
    pub fn with_implementation(
        implementation: &str,
        key: &[u8],
        manager: &mut Manager,
        closure: &Closure<'_>,
    ) -> Result<Self, Error> {
        keyed(key, &[])?;
        let mut identities = Identities::receipt();
        let mut id = |node: &Bdd| identities.hex(manager, node);
        let mut properties = Vec::with_capacity(closure.properties.len());
        // Python hashes in argument order; the memo makes the order
        // invisible, and a stop is a stop wherever it happens.
        let candidate = Json::from(id(closure.candidate)?);
        let constraint = Json::from(id(closure.constraint)?);
        let initial = Json::from(id(closure.initial)?);
        let invalid_sources = Json::from(id(closure.invalid_sources)?);
        for (name, node) in closure.properties {
            properties.push(Json::Array(vec![
                Json::from(name.as_str()),
                Json::from(id(node)?),
            ]));
        }
        let context = digest(&Json::Array(vec![
            Json::from(formats::CLOSURE_OBLIGATIONS),
            Json::from(implementation),
            closure.names.clone(),
            closure.layout.clone(),
            closure.bindings.clone(),
            Json::from(closure.property),
            candidate,
            constraint,
            initial,
            invalid_sources,
            Json::Array(properties),
        ]))?;
        let mut actions = Vec::with_capacity(closure.effects.len());
        for (guard, update) in closure.effects {
            let guard = Json::from(id(guard)?);
            let mut writes = Vec::with_capacity(update.len());
            for (name, expr) in update {
                writes.push((name.as_str(), id(expr)?));
            }
            writes.sort();
            let writes = writes
                .into_iter()
                .map(|(name, expr)| Json::Array(vec![Json::from(name), Json::from(expr)]))
                .collect();
            actions.push(digest(&Json::Array(vec![guard, Json::Array(writes)]))?);
        }
        Ok(Self {
            key: key.to_vec(),
            context,
            actions,
        })
    }

    /// The namespace: the digest of everything the receipt is bound to.
    #[must_use]
    pub fn context(&self) -> &str {
        &self.context
    }

    /// The digest of each effect, in the order of [`Closure::effects`].
    #[must_use]
    pub fn actions(&self) -> &[String] {
        &self.actions
    }

    fn message(&self, rows: Vec<Json>) -> Json {
        Json::Array(vec![Json::from(self.context.as_str()), Json::Array(rows)])
    }

    /// The signed receipt for the effects at the positions `checked`:
    /// `{"context", "actions", "mac"}`.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] for a position that is not an effect.
    pub fn encode(&self, checked: impl IntoIterator<Item = usize>) -> Result<Json, Error> {
        let mut rows = BTreeSet::new();
        for position in checked {
            rows.insert(self.actions.get(position).ok_or_else(|| {
                Error::Bug(format!("a receipt has no effect at position {position}"))
            })?);
        }
        let rows: Vec<Json> = rows
            .into_iter()
            .map(|row| Json::from(row.as_str()))
            .collect();
        let mac = sign(&self.key, &self.message(rows.clone()))?;
        Ok(Json::object([
            ("context", Json::from(self.context.as_str())),
            ("actions", Json::Array(rows)),
            ("mac", Json::from(mac)),
        ]))
    }

    /// The positions of the effects `receipt` authentically lists. A receipt
    /// of another context, of a wrong shape, over the limits or with a wrong
    /// MAC lists none.
    ///
    /// # Errors
    ///
    /// None in practice; see [`verify`].
    pub fn checked(&self, receipt: &Json) -> Result<BTreeSet<usize>, Error> {
        let none = BTreeSet::new();
        if !matches!(receipt, Json::Object(_))
            || receipt.get("context").and_then(Json::as_str) != Some(self.context.as_str())
        {
            return Ok(none);
        }
        let (Some(Json::Array(rows)), Some(Json::Str(mac))) =
            (receipt.get("actions"), receipt.get("mac"))
        else {
            return Ok(none);
        };
        if rows.len() > MAX_ROWS
            || mac.len() != HEX
            || !mac.is_ascii()
            || !rows.iter().all(is_row)
            || !verify(&self.key, &self.message(rows.clone()), mac)?
        {
            return Ok(none);
        }
        let accepted: HashSet<&str> = rows.iter().filter_map(Json::as_str).collect();
        Ok(self
            .actions
            .iter()
            .enumerate()
            .filter(|(_, action)| accepted.contains(action.as_str()))
            .map(|(position, _)| position)
            .collect())
    }
}

/// What reading the cache file told the cache.
///
/// Python's `implementation-unavailable` has no counterpart: the Rust
/// implementation identity is a constant and cannot fail to be computed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CacheStatus {
    /// No cache path or no key: nothing is read, remembered or written.
    Disabled,
    /// There was no file.
    New,
    /// The file could not be read.
    Unreadable,
    /// The file is not a cache of this context, or is over
    /// [`MAX_CACHE_BYTES`].
    Incompatible,
    /// The file has this context but a wrong shape, is over a limit or has a
    /// wrong MAC.
    Unauthenticated,
    /// The file was signed under the key for this context.
    Authenticated,
    /// The file is not JSON.
    Malformed,
}

impl CacheStatus {
    /// The word a row reports.
    ///
    /// ```
    /// use dive_symbolic::seal::CacheStatus;
    ///
    /// assert_eq!(CacheStatus::Unauthenticated.as_str(), "unauthenticated");
    /// ```
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::New => "new",
            Self::Unreadable => "unreadable",
            Self::Incompatible => "incompatible",
            Self::Unauthenticated => "unauthenticated",
            Self::Authenticated => "authenticated",
            Self::Malformed => "malformed",
        }
    }
}

impl fmt::Display for CacheStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// What the caller found at the cache path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CacheFile<'a> {
    /// No file.
    Missing,
    /// A file that could not be opened or read.
    Unreadable,
    /// The first bytes of the file: all of it, or [`MAX_CACHE_BYTES`] and
    /// one more when it is larger.
    Bytes(&'a [u8]),
}

/// How much of a proof came from the cache: the `reuse` member of a
/// named-induction row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reuse {
    /// Obligations answered by the authenticated file.
    pub retained: u64,
    /// Obligations answered by an earlier answer of this run.
    pub local_hits: u64,
    /// Obligations discharged.
    pub discharged: u64,
    /// What reading the file told.
    pub input: CacheStatus,
    /// Action groups answered by the authenticated file.
    pub retained_groups: u64,
    /// Action groups not found there.
    pub discharged_groups: u64,
}

impl Reuse {
    /// The object Python reports, in its key order.
    ///
    /// ```
    /// use dive_symbolic::seal::ObligationCache;
    /// use dive_symbolic::pyjson;
    ///
    /// let reuse = ObligationCache::disabled().finish()?.reuse;
    /// assert_eq!(
    ///     pyjson::dumps(&reuse.to_json())?,
    ///     r#"{"retained": 0, "local_hits": 0, "discharged": 0, "input": "disabled", "retained_groups": 0, "discharged_groups": 0}"#
    /// );
    /// # Ok::<(), dive_symbolic::Error>(())
    /// ```
    #[must_use]
    pub fn to_json(&self) -> Json {
        Json::object([
            ("retained", Json::from(self.retained)),
            ("local_hits", Json::from(self.local_hits)),
            ("discharged", Json::from(self.discharged)),
            ("input", Json::from(self.input.as_str())),
            ("retained_groups", Json::from(self.retained_groups)),
            ("discharged_groups", Json::from(self.discharged_groups)),
        ])
    }
}

/// What a finished cache leaves: the counts, and the file to publish.
#[derive(Clone, Debug, PartialEq)]
pub struct Finished {
    /// The counts of the run.
    pub reuse: Reuse,
    /// The bytes to put at the cache path in one atomic replacement, when
    /// there is a key and something within the limits to keep. A failure to
    /// write them is ignored: the proof stands without the file.
    pub file: Option<Vec<u8>>,
}

/// The authenticated cache of exact, already discharged obligations of one
/// namespace.
///
/// An obligation is named by the JSON of its exact inputs. The cache answers
/// it from the authenticated file or from this run, and otherwise runs the
/// caller's check and remembers the answer.
///
/// ```
/// use dive_symbolic::seal::{CacheFile, CacheStatus, ObligationCache};
/// use dive_symbolic::{Error, Json};
///
/// # fn main() -> Result<(), Error> {
/// let namespace = Json::Array(vec![Json::from("bdd-v1"), Json::from("Spec")]);
/// let premise = Json::Array(vec![Json::from("premise"), Json::from("goal")]);
///
/// let mut first = ObligationCache::open(&[7; 32], &namespace, CacheFile::Missing)?;
/// assert!(first.unsat(&premise, false, || Ok(true))?);
/// let file = first.finish()?.file.expect("something to keep");
///
/// let mut second = ObligationCache::open(&[7; 32], &namespace, CacheFile::Bytes(&file))?;
/// assert_eq!(second.status(), CacheStatus::Authenticated);
/// assert!(second.unsat(&premise, false, || Err(Error::Bug("not discharged again".into())))?);
/// assert_eq!(second.finish()?.reuse.retained, 1);
/// # Ok(())
/// # }
/// ```
#[derive(Clone)]
pub struct ObligationCache {
    key: Option<Vec<u8>>,
    context: String,
    prior: HashSet<String>,
    proved: HashSet<String>,
    prior_groups: OrderedMap<String, Json>,
    groups: OrderedMap<String, Json>,
    reuse: Reuse,
}

impl fmt::Debug for ObligationCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ObligationCache")
            .field("context", &self.context)
            .field("reuse", &self.reuse)
            .finish_non_exhaustive()
    }
}

impl ObligationCache {
    /// The cache of a run without a cache path or without a key: every
    /// obligation is discharged and nothing is kept.
    #[must_use]
    pub fn disabled() -> Self {
        Self {
            key: None,
            context: String::new(),
            prior: HashSet::new(),
            proved: HashSet::new(),
            prior_groups: OrderedMap::new(),
            groups: OrderedMap::new(),
            reuse: Reuse {
                retained: 0,
                local_hits: 0,
                discharged: 0,
                input: CacheStatus::Disabled,
                retained_groups: 0,
                discharged_groups: 0,
            },
        }
    }

    /// The cache of `namespace` under `key`, bound to
    /// [`formats::IMPLEMENTATION`], with what `file` authentically holds.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] for a key that is not [`KEY_BYTES`] long. A bad file
    /// is a [`CacheStatus`], not an error.
    pub fn open(key: &[u8], namespace: &Json, file: CacheFile<'_>) -> Result<Self, Error> {
        Self::open_with_implementation(&formats::IMPLEMENTATION, key, namespace, file)
    }

    /// [`open`](Self::open) bound to `implementation` instead; see
    /// [`Receipt::with_implementation`].
    ///
    /// # Errors
    ///
    /// As [`open`](Self::open).
    pub fn open_with_implementation(
        implementation: &str,
        key: &[u8],
        namespace: &Json,
        file: CacheFile<'_>,
    ) -> Result<Self, Error> {
        keyed(key, &[])?;
        let mut cache = Self::disabled();
        cache.key = Some(key.to_vec());
        cache.context = digest(&Json::Array(vec![
            Json::from(formats::OBLIGATION_CACHE),
            namespace.clone(),
            Json::from(implementation),
        ]))?;
        cache.reuse.input = cache.read(key, file)?;
        Ok(cache)
    }

    /// What the MAC of a cache file is taken over.
    fn tag(&self, rows: Vec<Json>, groups: OrderedMap<String, Json>) -> Json {
        Json::Array(vec![
            Json::from(self.context.as_str()),
            Json::Array(rows),
            Json::Object(groups),
        ])
    }

    fn read(&mut self, key: &[u8], file: CacheFile<'_>) -> Result<CacheStatus, Error> {
        let raw = match file {
            CacheFile::Missing => return Ok(CacheStatus::New),
            CacheFile::Unreadable => return Ok(CacheStatus::Unreadable),
            CacheFile::Bytes(raw) => raw,
        };
        if raw.len() > MAX_CACHE_BYTES {
            return Ok(CacheStatus::Incompatible);
        }
        let Some(document) = loads(raw) else {
            return Ok(CacheStatus::Malformed);
        };
        if !matches!(document, Json::Object(_))
            || document.get("context").and_then(Json::as_str) != Some(self.context.as_str())
        {
            return Ok(CacheStatus::Incompatible);
        }
        let (Some(Json::Array(rows)), Some(Json::Object(groups)), Some(Json::Str(mac))) = (
            document.get("obligations"),
            document.get("groups"),
            document.get("mac"),
        ) else {
            return Ok(CacheStatus::Unauthenticated);
        };
        if rows.len() > MAX_ROWS
            || !mac.is_ascii()
            || mac.len() != HEX
            || !rows.iter().all(is_row)
            || groups.len() > MAX_GROUPS
            || !verify(key, &self.tag(rows.clone(), groups.clone()), mac)?
        {
            return Ok(CacheStatus::Unauthenticated);
        }
        self.prior = rows
            .iter()
            .filter_map(|row| row.as_str().map(str::to_owned))
            .collect();
        self.prior_groups = groups.clone();
        Ok(CacheStatus::Authenticated)
    }

    /// Whether there is a key, so that answers are looked up and remembered.
    /// A caller need not build the inputs of an obligation otherwise.
    #[must_use]
    pub fn active(&self) -> bool {
        self.key.is_some()
    }

    /// What reading the file told.
    #[must_use]
    pub fn status(&self) -> CacheStatus {
        self.reuse.input
    }

    /// The namespace digest, empty for a disabled cache.
    #[must_use]
    pub fn context(&self) -> &str {
        &self.context
    }

    /// Whether the obligation with exactly these `inputs` holds, which is
    /// what `discharge` decides when no authenticated answer is known. A
    /// true answer is always remembered; a false one only with
    /// `remember_sat`, and then only a pool that holds exactly one of the
    /// two answers is believed.
    ///
    /// # Errors
    ///
    /// Whatever `discharge` returns.
    pub fn unsat(
        &mut self,
        inputs: &Json,
        remember_sat: bool,
        discharge: impl FnOnce() -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        if self.key.is_none() {
            self.reuse.discharged += 1;
            return discharge();
        }
        let token = |answer: &str| digest(&Json::Array(vec![inputs.clone(), Json::from(answer)]));
        let yes = token("unsat")?;
        let no = if remember_sat {
            Some(token("sat")?)
        } else {
            None
        };
        for (pool, counter) in [
            (&self.prior, &mut self.reuse.retained),
            (&self.proved, &mut self.reuse.local_hits),
        ] {
            let holds = pool.contains(&yes);
            if holds != no.as_ref().is_some_and(|no| pool.contains(no)) {
                *counter += 1;
                return Ok(holds);
            }
        }
        self.reuse.discharged += 1;
        let result = discharge()?;
        if result {
            self.proved.insert(yes);
        } else if let Some(no) = no {
            self.proved.insert(no);
        }
        Ok(result)
    }

    fn group_key(inputs: &Json) -> Result<String, Error> {
        digest(&Json::Array(vec![
            Json::from("action-group-v1"),
            inputs.clone(),
        ]))
    }

    /// The evidence the authenticated file holds for the action group with
    /// exactly these `inputs`.
    ///
    /// # Errors
    ///
    /// None in practice; see [`digest`].
    pub fn group(&mut self, inputs: &Json) -> Result<Option<Json>, Error> {
        let found = if self.key.is_some() {
            self.prior_groups
                .get(&Self::group_key(inputs)?)
                .filter(|evidence| !matches!(evidence, Json::Null))
                .cloned()
        } else {
            None
        };
        if found.is_some() {
            self.reuse.retained_groups += 1;
        } else {
            self.reuse.discharged_groups += 1;
        }
        Ok(found)
    }

    /// Remembers `evidence` for the action group with exactly these
    /// `inputs`.
    ///
    /// # Errors
    ///
    /// None in practice; see [`digest`].
    pub fn group_proved(&mut self, inputs: &Json, evidence: Json) -> Result<(), Error> {
        if self.key.is_some() {
            self.groups.insert(Self::group_key(inputs)?, evidence);
        }
        Ok(())
    }

    /// The counts of the run and the file that keeps its answers together
    /// with the authenticated ones it started from.
    ///
    /// Two runs that finish at once each publish a complete, separately
    /// authenticated file; the later one wins and can lose the other's
    /// answers, never add a false one.
    ///
    /// # Errors
    ///
    /// None in practice; see [`sign`].
    pub fn finish(self) -> Result<Finished, Error> {
        let reuse = self.reuse;
        let Some(key) = self.key.as_deref() else {
            return Ok(Finished { reuse, file: None });
        };
        let mut groups = self.prior_groups.clone();
        groups.extend(self.groups.clone());
        let mut rows: Vec<&String> = self.prior.union(&self.proved).collect();
        rows.sort();
        if (rows.is_empty() && groups.is_empty())
            || rows.len() > MAX_ROWS
            || groups.len() > MAX_GROUPS
        {
            return Ok(Finished { reuse, file: None });
        }
        let rows: Vec<Json> = rows
            .into_iter()
            .map(|row| Json::from(row.as_str()))
            .collect();
        let mac = sign(key, &self.tag(rows.clone(), groups.clone()))?;
        let mut file = pyjson::pack(&Json::object([
            ("context", Json::from(self.context.as_str())),
            ("obligations", Json::Array(rows)),
            ("groups", Json::Object(groups)),
            ("mac", Json::from(mac)),
        ]))?;
        file.push(b'\n');
        Ok(Finished {
            reuse,
            file: Some(file),
        })
    }
}

/// `json.loads(raw)` for a cache file, or `None` where Python raises.
///
/// Whatever this accepts is packed again before its MAC is checked, so a
/// file authenticates only if what was read is what was signed. It reads
/// what Python reads, with three declared differences that all end in a
/// file that is not trusted: UTF-16 and UTF-32 text, an escaped lone
/// surrogate, and nesting deeper than [`MAX_DEPTH`] (Python stops at its
/// recursion limit) are malformed here.
fn loads(raw: &[u8]) -> Option<Json> {
    let text = std::str::from_utf8(raw).ok()?;
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut reader = Reader {
        text: text.as_bytes(),
        at: 0,
    };
    reader.space();
    let value = reader.value(0)?;
    reader.space();
    (reader.at == reader.text.len()).then_some(value)
}

/// A cursor over JSON text that is valid UTF-8.
struct Reader<'a> {
    text: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.get(self.at).copied()
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.at += 1;
        }
    }

    fn eat(&mut self, word: &str) -> bool {
        let found = self
            .text
            .get(self.at..)
            .is_some_and(|rest| rest.starts_with(word.as_bytes()));
        if found {
            self.at += word.len();
        }
        found
    }

    fn digits(&mut self) -> usize {
        let start = self.at;
        while self.peek().is_some_and(|byte| byte.is_ascii_digit()) {
            self.at += 1;
        }
        self.at - start
    }

    fn value(&mut self, depth: usize) -> Option<Json> {
        if depth > MAX_DEPTH {
            return None;
        }
        match self.peek()? {
            b'"' => self.string().map(Json::Str),
            b'{' => self.object(depth),
            b'[' => self.array(depth),
            b'n' => self.eat("null").then_some(Json::Null),
            b't' => self.eat("true").then_some(Json::Bool(true)),
            b'f' => self.eat("false").then_some(Json::Bool(false)),
            b'N' => self.eat("NaN").then_some(Json::Float(f64::NAN)),
            b'I' => self.eat("Infinity").then_some(Json::Float(f64::INFINITY)),
            b'-' if self.eat("-Infinity") => Some(Json::Float(f64::NEG_INFINITY)),
            _ => self.number(),
        }
    }

    fn number(&mut self) -> Option<Json> {
        let start = self.at;
        if self.peek() == Some(b'-') {
            self.at += 1;
        }
        let whole = self.at;
        let leading_zero = self.peek() == Some(b'0');
        if leading_zero {
            self.at += 1;
        } else if self.digits() == 0 {
            return None;
        }
        let whole_digits = self.at - whole;
        let mut float = false;
        let fraction = self.at;
        if self.peek() == Some(b'.') {
            self.at += 1;
            if self.digits() == 0 {
                self.at = fraction;
            } else {
                float = true;
            }
        }
        let exponent = self.at;
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.at += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.at += 1;
            }
            if self.digits() == 0 {
                self.at = exponent;
            } else {
                float = true;
            }
        }
        let text = std::str::from_utf8(self.text.get(start..self.at)?).ok()?;
        if float {
            text.parse().ok().map(Json::Float)
        } else if whole_digits > MAX_INT_DIGITS {
            None
        } else {
            text.parse::<BigInt>().ok().map(Json::Int)
        }
    }

    fn hex4(&mut self) -> Option<u32> {
        let digits = self.text.get(self.at..self.at + 4)?;
        if !digits.iter().all(u8::is_ascii_hexdigit) {
            return None;
        }
        self.at += 4;
        u32::from_str_radix(std::str::from_utf8(digits).ok()?, 16).ok()
    }

    fn string(&mut self) -> Option<String> {
        self.at += 1;
        let mut out = Vec::new();
        loop {
            let byte = self.peek()?;
            self.at += 1;
            match byte {
                b'"' => return String::from_utf8(out).ok(),
                b'\\' => {
                    let escape = self.peek()?;
                    self.at += 1;
                    let character = match escape {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => self.escaped()?,
                        _ => return None,
                    };
                    out.extend_from_slice(character.encode_utf8(&mut [0; 4]).as_bytes());
                }
                0..0x20 => return None,
                _ => out.push(byte),
            }
        }
    }

    /// The character of a `\uXXXX` escape whose `\u` is read, with the low
    /// half that follows a high surrogate.
    fn escaped(&mut self) -> Option<char> {
        let first = self.hex4()?;
        if !(0xd800..0xdc00).contains(&first) {
            return char::from_u32(first);
        }
        if !self.eat("\\u") {
            return None;
        }
        let second = self.hex4()?;
        if !(0xdc00..0xe000).contains(&second) {
            return None;
        }
        char::from_u32(0x1_0000 + ((first - 0xd800) << 10) + (second - 0xdc00))
    }

    fn array(&mut self, depth: usize) -> Option<Json> {
        self.at += 1;
        let mut items = Vec::new();
        self.space();
        if self.eat("]") {
            return Some(Json::Array(items));
        }
        loop {
            self.space();
            items.push(self.value(depth + 1)?);
            self.space();
            if self.eat("]") {
                return Some(Json::Array(items));
            }
            if !self.eat(",") {
                return None;
            }
        }
    }

    fn object(&mut self, depth: usize) -> Option<Json> {
        self.at += 1;
        let mut members = OrderedMap::new();
        self.space();
        if self.eat("}") {
            return Some(Json::Object(members));
        }
        loop {
            self.space();
            if self.peek() != Some(b'"') {
                return None;
            }
            let name = self.string()?;
            self.space();
            if !self.eat(":") {
                return None;
            }
            self.space();
            // A repeated name keeps its first position and its last value,
            // as a Python dict does.
            members.insert(name, self.value(depth + 1)?);
            self.space();
            if self.eat("}") {
                return Some(Json::Object(members));
            }
            if !self.eat(",") {
                return None;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Json, hex, loads, unhex};
    use crate::pyjson;

    #[test]
    fn hex_reads_back_only_what_it_writes() {
        let bytes: Vec<u8> = (0..32).map(|i| i * 8 + 3).collect();
        let text = hex(&bytes);
        assert_eq!(unhex(&text).map(|read| read.to_vec()), Some(bytes));
        assert_eq!(unhex(&text.to_uppercase()), None);
        assert_eq!(unhex(&text[1..]), None);
        assert_eq!(unhex(&format!("{}g", &text[1..])), None);
    }

    #[test]
    fn reads_what_python_reads() {
        let packed = |text: &str| {
            loads(text.as_bytes()).and_then(|value| {
                pyjson::pack(&value)
                    .ok()
                    .and_then(|bytes| String::from_utf8(bytes).ok())
            })
        };
        assert_eq!(
            packed(" {\"b\" : [1, -0, 2.50, 1e2, 123456789012345678901234567890], \"a\":\"\\ud83d\\ude00\\/\\u00e9\"}\n").as_deref(),
            Some(r#"{"a":"\ud83d\ude00/\u00e9","b":[1,0,2.5,100.0,123456789012345678901234567890]}"#)
        );
        assert_eq!(
            packed(r#"{"a":1,"a":[NaN,Infinity,-Infinity]}"#).as_deref(),
            Some(r#"{"a":[NaN,Infinity,-Infinity]}"#)
        );
        assert_eq!(packed("\u{feff}[]").as_deref(), Some("[]"));
        for bad in [
            "",
            "[1,]",
            "{\"a\":1,}",
            "01",
            "1.",
            "1e",
            "-",
            "[1 2]",
            "{1:2}",
            "\"\\x\"",
            "\"\t\"",
            "\"\\ud800\"",
            "\"\\ud800\\u0041\"",
            "nul",
            "[] []",
            "'a'",
            "\"a",
        ] {
            assert_eq!(loads(bad.as_bytes()), None, "{bad:?}");
        }
        assert_eq!(loads(&[b'"', 0xff, b'"']), None);
        assert!(loads("[".repeat(100_000).as_bytes()).is_none());
        assert!(loads("9".repeat(4300).as_bytes()).is_some());
        assert!(loads("9".repeat(4301).as_bytes()).is_none());
        assert_eq!(loads(b"-0"), Some(Json::from(0_u64)));
    }
}
