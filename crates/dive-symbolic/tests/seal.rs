//! Receipts, seals and the obligation cache against the Python engine.
//!
//! `fixtures/make_seal.py` runs the engine's own `pack`, `ObligationReceipt`
//! and `VerifiedObligations` over fixed inputs, with the implementation
//! identity and the key injected, and writes `fixtures/seal.json`; the script
//! documents the fields. `fixture_is_current` runs its `--check`, is ignored
//! by default and needs `python3` on `PATH`:
//!
//! ```sh
//! cargo test -p dive-symbolic --test seal -- --ignored
//! ```
//!
//! The four scenarios of `scripts/symbolic/test_verified_obligations.py` are
//! the tests named `scenario_*`.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::process::Command;

use dive_symbolic::bdd::{Bdd, Bit, Manager};
use dive_symbolic::pyjson::{self, Json};
use dive_symbolic::seal::{
    self, CacheFile, CacheStatus, Closure, Effect, MAX_CACHE_BYTES, MAX_GROUPS, MAX_ROWS,
    ObligationCache, Receipt,
};
use dive_symbolic::{Error, Limits, formats};
use serde_json::Value;

const VECTORS: &str = include_str!("fixtures/seal.json");
const GENERATOR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/make_seal.py");

fn vectors() -> Value {
    serde_json::from_str(VECTORS).expect("the fixture is JSON")
}

fn list(value: &Value) -> &[Value] {
    value.as_array().expect("a list")
}

fn text(value: &Value) -> &str {
    value.as_str().expect("a string")
}

fn json(value: &Value) -> Json {
    match value {
        Value::Null => Json::Null,
        Value::Bool(flag) => Json::Bool(*flag),
        Value::Number(number) => number.as_i64().map_or_else(
            || Json::Float(number.as_f64().expect("a float")),
            Json::from,
        ),
        Value::String(text) => Json::from(text.as_str()),
        Value::Array(items) => Json::Array(items.iter().map(json).collect()),
        Value::Object(members) => Json::object(
            members
                .iter()
                .map(|(name, value)| (name.as_str(), json(value))),
        ),
    }
}

fn implementation(vectors: &Value) -> &str {
    text(&vectors["implementation"])
}

fn key(vectors: &Value) -> Vec<u8> {
    let digits = text(&vectors["key"]);
    (0..digits.len() / 2)
        .map(|i| u8::from_str_radix(&digits[2 * i..2 * i + 2], 16).expect("hex"))
        .collect()
}

fn strings(values: &[&str]) -> Json {
    Json::Array(values.iter().map(|value| Json::from(*value)).collect())
}

#[test]
fn digests_and_seals_are_pythons() -> Result<(), Error> {
    let vectors = vectors();
    let key = key(&vectors);
    let cases = list(&vectors["seals"]);
    assert!(cases.len() >= 8);
    for case in cases {
        let value = json(&case[0]);
        assert_eq!(seal::digest(&value)?, text(&case[1]), "{case}");
        let mac = seal::sign(&key, &value)?;
        assert_eq!(mac, text(&case[2]), "{case}");
        assert!(seal::verify(&key, &value, &mac)?);
        let mut other = key.clone();
        other[31] ^= 1;
        assert!(!seal::verify(&other, &value, &mac)?);
        // Python compares the text: only the lower-case hex it wrote passes.
        assert!(!seal::verify(&key, &value, &mac.to_uppercase())? || mac == mac.to_uppercase());
        for end in [0, 1, 63] {
            assert!(!seal::verify(&key, &value, &mac[..end])?);
        }
        assert!(!seal::verify(&key, &value, &format!("{mac}0"))?);
        assert!(!seal::verify(&key, &value, &"é".repeat(32))?);
        let flipped = format!(
            "{}{}",
            &mac[..63],
            if mac.ends_with('0') { '1' } else { '0' }
        );
        assert!(!seal::verify(&key, &value, &flipped)?);
    }
    Ok(())
}

#[test]
fn a_key_of_another_length_is_refused_by_name() {
    for length in [0, 1, 31, 33, 64] {
        let key = vec![7; length];
        for result in [
            seal::sign(&key, &Json::Null).map(|_| ()),
            seal::verify(&key, &Json::Null, &"0".repeat(64)).map(|_| ()),
            ObligationCache::open(&key, &Json::Null, CacheFile::Missing).map(|_| ()),
        ] {
            assert_eq!(
                result,
                Err(Error::Bug("a proof key is 32 bytes".to_owned()))
            );
        }
    }
}

/// The closure case of the fixture, built in a manager of its own.
struct Model {
    manager: Manager,
    names: Json,
    layout: Json,
    bindings: Json,
    property: String,
    candidate: Bdd,
    constraint: Bdd,
    initial: Bdd,
    invalid_sources: Bdd,
    properties: Vec<(String, Bdd)>,
    effects: Vec<Effect>,
}

impl Model {
    fn new(case: &Value) -> Self {
        let bits: Vec<&str> = list(&case["bits"]).iter().map(text).collect();
        let mut manager =
            Manager::with_bits(bits.iter().copied(), &Limits::default()).expect("a manager");
        let mut function = |spec: &Value| {
            let point: Vec<(Bit, bool)> = list(&spec[1])
                .iter()
                .map(|literal| {
                    let position = bits
                        .iter()
                        .position(|bit| *bit == text(&literal[0]))
                        .expect("a declared bit");
                    (
                        Bit(u32::try_from(position).expect("a small index")),
                        literal[1].as_bool().expect("a bit value"),
                    )
                })
                .collect();
            let cube = manager.cube(&point).expect("a cube");
            if spec[0].as_bool().expect("a flag") {
                manager.not(&cube).expect("a complement")
            } else {
                cube
            }
        };
        let named = |pairs: &Value, function: &mut dyn FnMut(&Value) -> Bdd| {
            list(pairs)
                .iter()
                .map(|pair| (text(&pair[0]).to_owned(), function(&pair[1])))
                .collect::<Vec<_>>()
        };
        let candidate = function(&case["candidate"]);
        let constraint = function(&case["constraint"]);
        let initial = function(&case["initial"]);
        let invalid_sources = function(&case["invalid_sources"]);
        let properties = named(&case["properties"], &mut function);
        let effects = list(&case["effects"])
            .iter()
            .map(|effect| (function(&effect[0]), named(&effect[1], &mut function)))
            .collect();
        Self {
            names: json(&case["names"]),
            layout: json(&case["layout"]),
            bindings: json(&case["bindings"]),
            property: text(&case["property"]).to_owned(),
            candidate,
            constraint,
            initial,
            invalid_sources,
            properties,
            effects,
            manager,
        }
    }

    fn receipt(&mut self, implementation: Option<&str>, key: &[u8], candidate: &Bdd) -> Receipt {
        let closure = Closure {
            names: &self.names,
            layout: &self.layout,
            bindings: &self.bindings,
            property: &self.property,
            candidate,
            constraint: &self.constraint,
            initial: &self.initial,
            invalid_sources: &self.invalid_sources,
            properties: &self.properties,
            effects: &self.effects,
        };
        match implementation {
            Some(name) => Receipt::with_implementation(name, key, &mut self.manager, &closure),
            None => Receipt::new(key, &mut self.manager, &closure),
        }
        .expect("a receipt")
    }
}

fn positions(value: &Value) -> Vec<usize> {
    list(value)
        .iter()
        .map(|item| usize::try_from(item.as_u64().expect("a position")).expect("a position"))
        .collect()
}

#[test]
fn closure_receipt_is_pythons() -> Result<(), Error> {
    let vectors = vectors();
    let (key, case) = (key(&vectors), &vectors["closure"]);
    let mut model = Model::new(case);
    let candidate = model.candidate.clone();
    let receipt = model.receipt(Some(implementation(&vectors)), &key, &candidate);
    assert_eq!(receipt.context(), text(&case["context"]));
    let actions: Vec<&str> = list(&case["actions"]).iter().map(text).collect();
    assert_eq!(receipt.actions(), actions);
    assert_eq!(
        actions[0], actions[3],
        "the same effect twice is one digest"
    );

    let encoded = list(&case["encoded"]);
    assert_eq!(encoded.len(), 4);
    for pair in encoded {
        let signed = receipt.encode(positions(&pair[0]))?;
        assert_eq!(
            pyjson::dumps(&signed)?,
            pyjson::dumps(&Json::object([
                ("context", json(&pair[1]["context"])),
                ("actions", json(&pair[1]["actions"])),
                ("mac", json(&pair[1]["mac"])),
            ]))?,
            "{pair}"
        );
    }

    let checked = list(&case["checked"]);
    assert!(checked.len() >= 20);
    let mut accepted = 0;
    for row in checked {
        let found: Vec<usize> = receipt.checked(&json(&row[1]))?.into_iter().collect();
        assert_eq!(found, positions(&row[2]), "{}", row[0]);
        accepted += usize::from(!found.is_empty());
    }
    assert_eq!(accepted, 4);
    assert!(matches!(receipt.encode([4]), Err(Error::Bug(_))));
    Ok(())
}

#[test]
fn a_receipt_is_bound_to_implementation_key_and_candidate() -> Result<(), Error> {
    let vectors = vectors();
    let key = key(&vectors);
    let mut model = Model::new(&vectors["closure"]);
    let candidate = model.candidate.clone();
    let oracle = model.receipt(Some(implementation(&vectors)), &key, &candidate);
    let signed = oracle.encode([0, 1, 2])?;
    assert_eq!(oracle.checked(&signed)?.len(), 4);

    // The engine's own identity: another namespace, same action digests.
    let own = model.receipt(None, &key, &candidate);
    let named = model.receipt(Some(formats::IMPLEMENTATION.as_str()), &key, &candidate);
    assert_eq!(own.context(), named.context());
    assert_ne!(own.context(), oracle.context());
    assert_eq!(own.actions(), oracle.actions());
    assert!(own.checked(&signed)?.is_empty());
    assert_eq!(
        own.checked(&own.encode([2])?)?
            .into_iter()
            .collect::<Vec<_>>(),
        [2]
    );

    let other_key = model.receipt(Some(implementation(&vectors)), &[9; 32], &candidate);
    assert_eq!(other_key.context(), oracle.context());
    assert!(other_key.checked(&signed)?.is_empty());

    let weaker = model.constraint.clone();
    let other_candidate = model.receipt(Some(implementation(&vectors)), &key, &weaker);
    assert_ne!(other_candidate.context(), oracle.context());
    assert!(other_candidate.checked(&signed)?.is_empty());

    let shown = format!("{oracle:?}");
    assert!(shown.contains(oracle.context()));
    assert!(
        !shown.contains("101, 102") && !shown.contains("key"),
        "{shown}"
    );
    Ok(())
}

/// The proofs of `test_verified_obligations.py` over one cache file.
struct Scenario {
    vectors: Value,
    key: Vec<u8>,
    /// Whether the fixture's identity is bound, so that its texts apply,
    /// instead of the engine's own.
    oracle: bool,
    file: Option<Vec<u8>>,
}

fn unexpected() -> Result<bool, Error> {
    panic!("reused proof must not run a solver")
}

impl Scenario {
    fn new(oracle: bool) -> Self {
        let vectors = vectors();
        Self {
            key: key(&vectors),
            vectors,
            oracle,
            file: None,
        }
    }

    fn expected(&self, name: &str) -> Option<&str> {
        self.oracle
            .then(|| text(&self.vectors["cache"]["scenario"][name]))
    }

    fn proof(&self, last: &str) -> ObligationCache {
        let mut namespace = json(&self.vectors["cache"]["namespace"]);
        if let Json::Array(parts) = &mut namespace {
            *parts.last_mut().expect("a last part") = Json::from(last);
        }
        let file = self
            .file
            .as_deref()
            .map_or(CacheFile::Missing, CacheFile::Bytes);
        if self.oracle {
            ObligationCache::open_with_implementation(
                implementation(&self.vectors),
                &self.key,
                &namespace,
                file,
            )
        } else {
            ObligationCache::open(&self.key, &namespace, file)
        }
        .expect("a cache")
    }

    fn inputs() -> Json {
        strings(&[
            "exact admitted action",
            "all configured conjuncts",
            "closed destination",
        ])
    }

    /// The same action group under one more requirement.
    fn requirement() -> Json {
        strings(&[
            "exact admitted action",
            "all configured conjuncts",
            "closed destination",
            "new requirement",
        ])
    }

    fn evidence() -> Json {
        Json::object([
            ("action", Json::from("Move")),
            ("feasible", Json::from(1_u64)),
        ])
    }

    /// Finishes `proof`, publishing what it writes, and checks its counts.
    fn finish(&mut self, proof: ObligationCache, name: &str) -> seal::Reuse {
        let finished = proof.finish().expect("a finished cache");
        if let Some(expected) = self.expected(name) {
            assert_eq!(
                pyjson::dumps(&finished.reuse.to_json()).expect("text"),
                expected
            );
        }
        if let Some(file) = finished.file {
            self.file = Some(file);
        }
        finished.reuse
    }

    /// The first proof: nothing is known, everything is discharged and kept.
    fn first(&mut self) -> Result<(), Error> {
        let mut first = self.proof("current");
        assert_eq!(first.status(), CacheStatus::New);
        assert!(first.unsat(&strings(&["premise", "bad goal"]), false, || Ok(true))?);
        assert!(!first.unsat(&strings(&["premise", "reachable goal"]), true, || Ok(false))?);
        assert_eq!(first.group(&Self::inputs())?, None);
        first.group_proved(&Self::inputs(), Self::evidence())?;
        let reuse = self.finish(first, "first");
        assert_eq!(
            (reuse.retained, reuse.discharged, reuse.discharged_groups),
            (0, 2, 1)
        );
        if let Some(expected) = self.expected("file") {
            assert_eq!(self.file.as_deref(), Some(expected.as_bytes()));
        }
        Ok(())
    }
}

fn scenarios(check: impl Fn(&mut Scenario) -> Result<(), Error>) -> Result<(), Error> {
    for oracle in [true, false] {
        let mut scenario = Scenario::new(oracle);
        scenario.first()?;
        check(&mut scenario)?;
    }
    Ok(())
}

#[test]
fn scenario_a_first_proof_discharges_and_saves() -> Result<(), Error> {
    scenarios(|scenario| {
        let file = scenario.file.as_deref().expect("a file");
        assert_eq!(file.last(), Some(&b'\n'));
        assert!(file.is_ascii());
        Ok(())
    })
}

#[test]
fn scenario_saved_results_are_reused_without_a_solver() -> Result<(), Error> {
    scenarios(|scenario| {
        let mut current = scenario.proof("current");
        assert!(current.unsat(&strings(&["premise", "bad goal"]), false, unexpected)?);
        assert!(!current.unsat(&strings(&["premise", "reachable goal"]), true, unexpected)?);
        assert_eq!(
            current.group(&Scenario::inputs())?,
            Some(Scenario::evidence())
        );
        assert_eq!(current.group(&Scenario::requirement())?, None);
        let before = scenario.file.clone();
        let reuse = scenario.finish(current, "current");
        assert_eq!(reuse.retained, 2);
        assert_eq!(reuse.input, CacheStatus::Authenticated);
        assert_eq!(scenario.file, before, "the same answers are the same file");
        Ok(())
    })
}

#[test]
fn a_new_requirement_is_an_independent_scope() -> Result<(), Error> {
    scenarios(|scenario| {
        let mut current = scenario.proof("current");
        assert_eq!(current.group(&Scenario::requirement())?, None);
        // A sat answer was kept only where it was asked to be remembered.
        assert!(!current.unsat(&strings(&["premise", "reachable goal"]), true, unexpected)?);
        assert!(current.unsat(&strings(&["premise", "bad goal"]), true, unexpected)?);
        let mut ran = false;
        assert!(
            !current.unsat(&strings(&["premise", "another goal"]), false, || {
                ran = true;
                Ok(false)
            })?
        );
        assert!(ran);
        let reuse = current.finish()?.reuse;
        assert_eq!((reuse.retained, reuse.discharged), (2, 1));
        assert_eq!((reuse.retained_groups, reuse.discharged_groups), (0, 1));
        Ok(())
    })
}

#[test]
fn scenario_changed_premises_share_nothing() -> Result<(), Error> {
    scenarios(|scenario| {
        let mut changed = scenario.proof("changed premises");
        assert_eq!(changed.status(), CacheStatus::Incompatible);
        assert_eq!(changed.group(&Scenario::inputs())?, None);
        assert!(!changed.unsat(&strings(&["premise", "bad goal"]), false, || Ok(false))?);
        let before = scenario.file.clone();
        let reuse = scenario.finish(changed, "changed");
        assert_eq!((reuse.retained, reuse.discharged), (0, 1));
        assert_eq!(scenario.file, before, "nothing proved, nothing published");
        Ok(())
    })
}

#[test]
fn scenario_a_wrong_mac_falls_back_to_a_cold_proof() -> Result<(), Error> {
    scenarios(|scenario| {
        let file = String::from_utf8(scenario.file.take().expect("a file")).expect("ASCII");
        let mac = file.find("\"mac\":\"").expect("a mac") + 7;
        let forged = format!("{}{}{}", &file[..mac], "0".repeat(64), &file[mac + 64..]);
        assert_ne!(forged, file);
        scenario.file = Some(forged.into_bytes());
        let mut untrusted = scenario.proof("current");
        assert!(!untrusted.unsat(&strings(&["premise", "bad goal"]), false, || Ok(false))?);
        assert_eq!(untrusted.group(&Scenario::inputs())?, None);
        let reuse = scenario.finish(untrusted, "untrusted");
        assert_eq!(reuse.input.as_str(), "unauthenticated");
        assert_eq!(
            (reuse.retained, reuse.retained_groups, reuse.discharged),
            (0, 0, 1)
        );
        Ok(())
    })
}

#[test]
fn the_engine_does_not_trust_another_implementations_file() -> Result<(), Error> {
    let mut scenario = Scenario::new(true);
    scenario.first()?;
    scenario.oracle = false;
    let mut own = scenario.proof("current");
    assert_eq!(own.status(), CacheStatus::Incompatible);
    assert!(!own.unsat(&strings(&["premise", "bad goal"]), false, || Ok(false))?);
    assert_eq!(own.finish()?.reuse.retained, 0);
    Ok(())
}

#[test]
fn cache_files_read_as_python_reads_them() -> Result<(), Error> {
    let vectors = vectors();
    let (key, case) = (key(&vectors), &vectors["cache"]);
    let namespace = json(&case["namespace"]);
    let rows = list(&case["inputs"]);
    assert!(rows.len() >= 26);
    let mut seen = std::collections::BTreeSet::new();
    for row in rows {
        let file = row[1]
            .as_str()
            .map_or(CacheFile::Missing, |text| CacheFile::Bytes(text.as_bytes()));
        let cache = ObligationCache::open_with_implementation(
            implementation(&vectors),
            &key,
            &namespace,
            file,
        )?;
        assert_eq!(cache.context(), text(&case["context"]));
        assert_eq!(cache.status().as_str(), text(&row[2]), "{}", row[0]);
        seen.insert(cache.status().as_str());
        let written = cache.finish()?.file;
        assert_eq!(
            written.as_deref(),
            row[3].as_str().map(str::as_bytes),
            "{}",
            row[0]
        );
    }
    assert_eq!(
        seen.into_iter().collect::<Vec<_>>(),
        [
            "authenticated",
            "incompatible",
            "malformed",
            "new",
            "unauthenticated"
        ]
    );
    Ok(())
}

/// A cache file of `rows` and `groups` signed under `key`, as `finish`
/// would write it were there no limits.
fn signed_file(key: &[u8], context: &str, rows: &[String], groups: &Json) -> Vec<u8> {
    let rows = Json::Array(rows.iter().map(|row| Json::from(row.as_str())).collect());
    let mac = seal::sign(
        key,
        &Json::Array(vec![Json::from(context), rows.clone(), groups.clone()]),
    )
    .expect("a mac");
    pyjson::pack(&Json::object([
        ("context", Json::from(context)),
        ("obligations", rows),
        ("groups", groups.clone()),
        ("mac", Json::from(mac)),
    ]))
    .expect("text")
}

#[test]
fn limits_hold_on_reading_and_on_writing() -> Result<(), Error> {
    let key = [3; 32];
    let namespace = strings(&["limits"]);
    let open = |file: CacheFile<'_>| ObligationCache::open(&key, &namespace, file);
    let context = open(CacheFile::Missing)?.context().to_owned();
    let rows: Vec<String> = (0..=MAX_ROWS).map(|row| format!("{row:064x}")).collect();
    let none = Json::object::<&str>([]);

    let full = signed_file(&key, &context, &rows[..MAX_ROWS], &none);
    assert!(full.len() < MAX_CACHE_BYTES);
    let cache = open(CacheFile::Bytes(&full))?;
    assert_eq!(cache.status(), CacheStatus::Authenticated);
    assert_eq!(
        cache.finish()?.file.map(|mut file| {
            file.pop();
            file
        }),
        Some(full.clone())
    );

    // One row more than the limit is not trusted even though it is signed.
    let over = signed_file(&key, &context, &rows, &none);
    assert_eq!(
        open(CacheFile::Bytes(&over))?.status(),
        CacheStatus::Unauthenticated
    );

    // A full cache that learns one more answer keeps its file as it is.
    let mut cache = open(CacheFile::Bytes(&full))?;
    assert!(cache.unsat(&strings(&["new"]), false, || Ok(true))?);
    assert!(cache.unsat(&strings(&["new"]), false, unexpected)?);
    let finished = cache.finish()?;
    assert_eq!(
        (finished.reuse.local_hits, finished.reuse.discharged),
        (1, 1)
    );
    assert_eq!(finished.file, None);

    let groups = |count: usize| {
        Json::object((0..count).map(|group| (format!("{group:064x}"), Json::from(group))))
    };
    let most = signed_file(&key, &context, &[], &groups(MAX_GROUPS));
    assert_eq!(
        open(CacheFile::Bytes(&most))?.status(),
        CacheStatus::Authenticated
    );
    let more = signed_file(&key, &context, &[], &groups(MAX_GROUPS + 1));
    assert_eq!(
        open(CacheFile::Bytes(&more))?.status(),
        CacheStatus::Unauthenticated
    );
    let mut cache = open(CacheFile::Bytes(&most))?;
    cache.group_proved(&strings(&["one more"]), Json::from(true))?;
    assert_eq!(cache.finish()?.file, None);

    // An oversized file is set aside before it is parsed or authenticated.
    let mut padded = full;
    padded.resize(MAX_CACHE_BYTES, b' ');
    assert_eq!(
        open(CacheFile::Bytes(&padded))?.status(),
        CacheStatus::Authenticated
    );
    padded.push(b' ');
    assert_eq!(
        open(CacheFile::Bytes(&padded))?.status(),
        CacheStatus::Incompatible
    );
    assert_eq!(
        open(CacheFile::Unreadable)?.status(),
        CacheStatus::Unreadable
    );
    assert_eq!(
        open(CacheFile::Bytes("[".repeat(1 << 20).as_bytes()))?.status(),
        CacheStatus::Malformed
    );
    Ok(())
}

#[test]
fn answers_of_one_run_are_local_hits() -> Result<(), Error> {
    let mut cache = ObligationCache::open(&[5; 32], &Json::Null, CacheFile::Missing)?;
    assert!(cache.active());
    let (holds, fails) = (strings(&["holds"]), strings(&["fails"]));
    assert!(cache.unsat(&holds, false, || Ok(true))?);
    assert!(cache.unsat(&holds, false, unexpected)?);
    assert!(cache.unsat(&holds, true, unexpected)?);
    // A failure is discharged again unless it was asked to be remembered.
    assert!(!cache.unsat(&fails, false, || Ok(false))?);
    assert!(!cache.unsat(&fails, true, || Ok(false))?);
    assert!(!cache.unsat(&fails, true, unexpected)?);
    // An error of the check is the answer, and nothing is remembered.
    let stopped = || Err(Error::Bug("stopped".to_owned()));
    assert!(cache.unsat(&strings(&["stops"]), true, stopped).is_err());
    assert!(cache.unsat(&strings(&["stops"]), true, || Ok(true))?);
    // Evidence proved in this run is published, not read back in the run.
    cache.group_proved(&holds, Json::from(1_u64))?;
    assert_eq!(cache.group(&holds)?, None);
    let finished = cache.finish()?;
    let reuse = finished.reuse;
    assert_eq!(
        (reuse.retained, reuse.local_hits, reuse.discharged),
        (0, 3, 5)
    );
    assert_eq!((reuse.retained_groups, reuse.discharged_groups), (0, 1));

    // A file that holds both answers of one obligation answers neither way.
    let mut cache = ObligationCache::open(&[5; 32], &Json::Null, CacheFile::Missing)?;
    let context = cache.context().to_owned();
    assert!(cache.unsat(&holds, true, || Ok(true))?);
    let yes = seal::digest(&Json::Array(vec![holds.clone(), Json::from("unsat")]))?;
    let no = seal::digest(&Json::Array(vec![holds.clone(), Json::from("sat")]))?;
    let one = signed_file(
        &[5; 32],
        &context,
        std::slice::from_ref(&yes),
        &Json::object::<&str>([]),
    );
    assert_eq!(
        cache
            .finish()?
            .file
            .as_deref()
            .map(|file| &file[..file.len() - 1]),
        Some(&one[..])
    );
    let both = signed_file(&[5; 32], &context, &[no, yes], &Json::object::<&str>([]));
    let mut cache = ObligationCache::open(&[5; 32], &Json::Null, CacheFile::Bytes(&both))?;
    assert_eq!(cache.status(), CacheStatus::Authenticated);
    assert!(cache.unsat(&holds, false, unexpected)?);
    let mut ran = false;
    assert!(cache.unsat(&holds, true, || {
        ran = true;
        Ok(true)
    })?);
    assert!(ran);
    Ok(())
}

#[test]
fn without_a_key_every_obligation_is_discharged() -> Result<(), Error> {
    let mut cache = ObligationCache::disabled();
    assert!(!cache.active());
    assert_eq!(cache.status(), CacheStatus::Disabled);
    for _ in 0..2 {
        assert!(cache.unsat(&Json::Null, true, || Ok(true))?);
    }
    cache.group_proved(&Json::Null, Json::from(1_u64))?;
    assert_eq!(cache.group(&Json::Null)?, None);
    let shown = format!("{cache:?}");
    let finished = cache.finish()?;
    assert_eq!(finished.file, None);
    assert_eq!(
        pyjson::dumps(&finished.reuse.to_json())?,
        r#"{"retained": 0, "local_hits": 0, "discharged": 2, "input": "disabled", "retained_groups": 0, "discharged_groups": 1}"#
    );
    assert!(shown.starts_with("ObligationCache"));

    let secret = [0xa7; 32];
    let cache = ObligationCache::open(&secret, &Json::Null, CacheFile::Missing)?;
    let shown = format!("{cache:?}");
    assert!(
        !shown.contains("167, 167") && !shown.contains("key"),
        "{shown}"
    );
    Ok(())
}

#[test]
#[ignore = "needs python3 on PATH"]
fn fixture_is_current() {
    let status = Command::new("python3")
        .args(["-I", GENERATOR, "--check"])
        .status()
        .expect("python3 runs");
    assert!(status.success());
}
