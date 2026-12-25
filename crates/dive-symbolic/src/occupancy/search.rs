//! Exact search over population vectors.
//!
//! A population vector says how many owners hold each status. Owners are
//! anonymous, so one vector stands for a whole orbit of labeled states: the
//! multinomial number of ways to hand its counts out. The search walks the
//! vectors breadth first and adds those orbit sizes up, which gives the
//! distinct and generated counts of the labeled search exactly.
//!
//! Ported from `scripts/symbolic/occupancy.py` (`shift`, `witness`,
//! `search`).

use std::collections::HashMap;

use num_bigint::BigUint;
use num_traits::Zero as _;

use super::source::{STATUS_LIMIT, Source};
use crate::error::{Error, StopReason};
use crate::limits::Limits;
use crate::pyjson::Json;
use crate::report::{Count, Ending, Row};
use crate::witness::{StateValues, Trace};

/// The owners an exact search admits. Proofs on supports have no such
/// bound.
pub const OWNER_LIMIT: usize = 8192;

/// The status entries a counterexample may hold: its states times its
/// owners.
pub const WITNESS_LIMIT: usize = 100_000;

/// Frontier entries between two polls of the cancel hook.
const POLL: usize = 4096;

/// How many owners hold each status.
type Population = [u32; STATUS_LIMIT];

fn stopped(reason: &str) -> Error {
    Error::Stopped(StopReason::Budget(reason.to_owned()))
}

fn bug(what: &str) -> Error {
    Error::Bug(format!("occupancy search: {what}"))
}

/// A move as it is kept for every vector: statuses are below
/// [`STATUS_LIMIT`].
fn step_of(from: usize, to: usize) -> Result<(u8, u8), Error> {
    match (u8::try_from(from), u8::try_from(to)) {
        (Ok(from), Ok(to)) => Ok((from, to)),
        _ => Err(bug("move outside the status domain")),
    }
}

/// The vectors seen so far: for each key the move that first reached it,
/// and for an initial vector its status.
struct Seen {
    parents: HashMap<u128, Option<(u8, u8)>>,
    roots: HashMap<u128, usize>,
    limit: u64,
}

impl Seen {
    fn full(&self) -> bool {
        u64::try_from(self.parents.len()).is_ok_and(|seen| seen == self.limit)
    }
}

/// Searches at most `max_orbits` population vectors.
///
/// A complete search returns the success row: `verdict`, `distinct`,
/// `generated`, both again as decimal strings, `depth`, `occupancies` and
/// `invariants`. A violation returns `verdict`, `depth` and `ending` with a
/// labeled counterexample candidate in which each move is made by the
/// first owner that holds the status. The caller validates the candidate
/// and adds the envelope.
///
/// ```
/// use std::sync::Arc;
/// use dive_symbolic::input::{Constant, InputFormat, SymbolicInput};
/// use dive_symbolic::occupancy::{search, source};
/// use dive_symbolic::Limits;
///
/// let analysis = dive_sema::analyze_source(
///     "Machines.tla",
///     "---- MODULE Machines ----\n\
///      CONSTANT Ids\n\
///      VARIABLE mode\n\
///      TypeInvariant == mode \\in [Ids -> {\"off\",\"on\"}]\n\
///      Init == mode = [i \\in Ids |-> \"off\"]\n\
///      Next == \\E i \\in Ids : mode' = [mode EXCEPT ![i] = \"on\"]\n\
///      ====\n",
///     &dive_sema::Options::default(),
/// );
/// let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
/// let body = |name: &str| ir.root_def(name).map(|def| ir.def(def).body).ok_or(name.to_owned());
/// let ids = serde_json::json!({"set": [{"model": "a"}, {"model": "b"}]});
/// let input = SymbolicInput {
///     assumptions: Vec::new(),
///     check_deadlock: false,
///     constants: vec![Constant::Value(ids)],
///     action_constraints: Vec::new(),
///     constraints: Vec::new(),
///     explicit_deadlock: false,
///     format: InputFormat::Safety,
///     init: body("Init")?,
///     invariants: vec![("TypeInvariant".to_owned(), body("TypeInvariant")?).into()],
///     next: body("Next")?,
///     overrides: Default::default(),
///     profile: dive_symbolic::input::Profile::Tlc,
///     specification: None,
///     init_properties: Vec::new(),
///     step_properties: None,
///     temporal: Vec::new(),
///     symmetry: None,
///     ir,
/// };
/// let model = source::admit(&input, "TypeInvariant")?;
/// let (row, trace) = search::search(&model, 1_000_000, &Limits::default())?;
/// assert!(trace.is_none());
/// assert_eq!(
///     row.dumps()?,
///     r#"{"verdict": "success", "distinct": 4, "generated": 9, "distinct_decimal": "4", "generated_decimal": "9", "depth": 3, "occupancies": 3, "invariants": ["TypeInvariant"]}"#
/// );
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
///
/// # Errors
///
/// [`Error::Refusal`] `exact search owner count exceeds 8192`;
/// [`Error::Stopped`] with `occupancy limit` when the search needs more
/// than `max_orbits` vectors, with
/// `concrete witness exceeds 100000 status entries`, or when the cancel
/// hook of `limits` fires.
pub fn search(
    source: &Source,
    max_orbits: u64,
    limits: &Limits,
) -> Result<(Row, Option<Trace>), Error> {
    let owners = source.owners().len();
    let statuses = source.statuses().len();
    if owners > OWNER_LIMIT {
        return Err(Error::refusal("exact search owner count exceeds 8192"));
    }
    if statuses == 0 || statuses > STATUS_LIMIT {
        return Err(bug("status domain"));
    }
    let total = u32::try_from(owners).map_err(|_| bug("owner count"))?;
    // Each count fits in one digit. The last status follows from the fixed
    // total.
    let width = total.bit_width().max(1);
    let mut strides = [0_u128; STATUS_LIMIT];
    for (digit, stride) in (0_u32..).zip(&mut strides[..statuses - 1]) {
        *stride = 1 << (width * digit);
    }
    let mut seen = Seen {
        parents: HashMap::new(),
        roots: HashMap::new(),
        limit: max_orbits,
    };
    let mut frontier = seed(source, &mut seen, &strides, total)?;

    let mut distinct = BigUint::zero();
    let mut generated = BigUint::from(source.initial().len());
    let mut depth = 0_u64;
    while !frontier.is_empty() {
        depth += 1;
        let mut following = Vec::new();
        for (position, (key, population, weight)) in frontier.iter().enumerate() {
            if position % POLL == 0 {
                limits.check()?;
            }
            let mask = population
                .iter()
                .enumerate()
                .filter(|(_, count)| **count != 0)
                .fold(0_usize, |mask, (status, _)| mask | 1 << status);
            if let Some(ending) = source.violation(mask) {
                let mut row = Row::new();
                row.insert("verdict", ending.verdict())
                    .insert("depth", depth)
                    .insert("ending", ending.to_json());
                let trace = witness(source, &seen, &strides, *key, ending)?;
                return Ok((row, Some(trace)));
            }
            distinct += weight;
            let mut degree = 0_u64;
            for step in source.moves(mask) {
                let (Some(from), Some(to)) = (step.source, step.target) else {
                    degree += step.count;
                    continue;
                };
                let (Some(&leaving), Some(&arriving)) = (population.get(from), population.get(to))
                else {
                    return Err(bug("move outside the status domain"));
                };
                degree += step.count * u64::from(leaving);
                if from == to {
                    continue;
                }
                // The source is occupied, so the subtraction stays at or
                // above zero.
                let next_key = key - strides[from] + strides[to];
                if !seen.parents.contains_key(&next_key) {
                    if seen.full() {
                        return Err(stopped("occupancy limit"));
                    }
                    seen.parents.insert(next_key, Some(step_of(from, to)?));
                    let mut successor = *population;
                    successor[from] -= 1;
                    successor[to] += 1;
                    // The multinomial orbit size changes by
                    // c_source / (c_target + 1).
                    let next_weight = weight * leaving / (arriving + 1);
                    following.push((next_key, successor, next_weight));
                }
            }
            generated += weight * degree;
        }
        frontier = following;
    }

    let row = success(source, &distinct, &generated, depth, seen.parents.len());
    Ok((row, None))
}

/// The initial vectors: every owner in one initial status.
fn seed(
    source: &Source,
    seen: &mut Seen,
    strides: &[u128; STATUS_LIMIT],
    total: u32,
) -> Result<Vec<(u128, Population, BigUint)>, Error> {
    let mut frontier = Vec::new();
    for &status in source.initial() {
        let stride = *strides.get(status).ok_or_else(|| bug("initial status"))?;
        let key = u128::from(total) * stride;
        if !seen.parents.contains_key(&key) {
            if seen.full() {
                return Err(stopped("occupancy limit"));
            }
            seen.parents.insert(key, None);
            seen.roots.insert(key, status);
            let mut population = [0; STATUS_LIMIT];
            population[status] = total;
            frontier.push((key, population, BigUint::from(1_u8)));
        }
    }
    Ok(frontier)
}

/// The row of a complete search.
fn success(
    source: &Source,
    distinct: &BigUint,
    generated: &BigUint,
    depth: u64,
    occupancies: usize,
) -> Row {
    let mut row = Row::new();
    row.insert("verdict", "success")
        .insert("distinct", Count(distinct.clone()))
        .insert("generated", Count(generated.clone()))
        .insert("distinct_decimal", distinct.to_string())
        .insert("generated_decimal", generated.to_string())
        .insert("depth", depth)
        .insert("occupancies", occupancies)
        .insert(
            "invariants",
            Json::Array(
                source
                    .invariants()
                    .iter()
                    .map(|name| Json::from(name.as_str()))
                    .collect(),
            ),
        );
    row
}

/// The labeled path to the vector `end`: the moves that first reached it,
/// each made by the owner with the lowest index that holds the status.
fn witness(
    source: &Source,
    seen: &Seen,
    strides: &[u128; STATUS_LIMIT],
    end: u128,
    ending: &Ending,
) -> Result<Trace, Error> {
    let mut moves = Vec::new();
    let mut key = end;
    loop {
        match seen.parents.get(&key) {
            Some(Some((from, to))) => {
                let (from, to) = (usize::from(*from), usize::from(*to));
                moves.push((from, to));
                key = key + strides[from] - strides[to];
            }
            Some(None) => break,
            None => return Err(bug("vector without a parent")),
        }
    }
    let owners = source.owners();
    if (moves.len() + 1).saturating_mul(owners.len().max(1)) > WITNESS_LIMIT {
        return Err(stopped("concrete witness exceeds 100000 status entries"));
    }
    let root = *seen.roots.get(&key).ok_or_else(|| bug("unrooted vector"))?;
    let mut concrete = vec![root; owners.len()];
    let state = |concrete: &[usize]| -> Result<StateValues, Error> {
        let mut entries = Vec::with_capacity(owners.len());
        for (owner, status) in owners.iter().zip(concrete) {
            let status = source
                .statuses()
                .get(*status)
                .ok_or_else(|| bug("status outside the domain"))?;
            entries.push(Json::Array(vec![
                Json::object([("model", Json::from(owner.as_str()))]),
                Json::from(status.as_str()),
            ]));
        }
        let table = Json::object([("fcn", Json::Array(entries))]);
        Ok([(source.name().to_owned(), table)].into_iter().collect())
    };
    let mut states = vec![state(&concrete)?];
    for (from, to) in moves.into_iter().rev() {
        let owner = concrete
            .iter()
            .position(|status| *status == from)
            .ok_or_else(|| bug("move from an empty status"))?;
        concrete[owner] = to;
        states.push(state(&concrete)?);
    }
    Ok(Trace {
        variables: vec![source.name().to_owned()],
        states,
        ending: ending.clone(),
    })
}
