//! What dd 0.6.0 on CUDD 3.0.0 reports for a set of functions, replayed
//! without CUDD: node counts, supports, exact counts, `pick`, the assignments
//! and cubes of `pick_iter`, both content identities of the Python checker and
//! the node order of its predicate encoder.
//!
//! `fixtures/cudd-pins.json` is a frozen record of those answers;
//! its generator was removed with the Python engine.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::collections::HashMap;
use std::fmt::Write as _;

use dive_bdd::{BddError, BddManager, BddNode, Config, NativeManager, Var};
use num_bigint::BigUint;
use serde::Deserialize;
use serde_json::Value;
use sha2::{Digest, Sha256};

const PINS: &str = include_str!("fixtures/cudd-pins.json");
const TINY: &str = include_str!("../../../scripts/symbolic/fixtures/replay-tiny.json");

#[derive(Deserialize)]
struct Pins {
    max_cubes: usize,
    groups: Vec<Group>,
}

#[derive(Deserialize)]
struct Group {
    name: String,
    order: Vec<String>,
    ops: Vec<Vec<Value>>,
    cases: Vec<Case>,
    source_sha256: Option<String>,
}

#[derive(Deserialize)]
struct Case {
    name: String,
    f: usize,
    care: Vec<u32>,
    dag_size: usize,
    support: Vec<u32>,
    count: String,
    pick: Option<String>,
    models: Option<String>,
    cubes: Option<Cubes>,
    sequence: Option<String>,
    receipt: String,
    cache: String,
    predicate: String,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Cubes {
    Listed(Vec<String>),
    Hashed { count: usize, hash: String },
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(2 * bytes.len());
    for byte in bytes {
        // Writing to a String cannot fail.
        let _ = write!(out, "{byte:02x}");
    }
    out
}

/// The generator's `sha`: the first 64 bits of the SHA-256 of the lines.
fn line_hash(lines: &[String]) -> String {
    hex(&Sha256::digest(lines.join("\n").as_bytes())[..8])
}

fn level(value: &Value) -> Var {
    let index = value.as_u64().expect("a level");
    Var::new(u32::try_from(index).expect("a level"))
}

/// Run a group's program: one function per op.
fn build<M: BddManager>(m: &mut M, ops: &[Vec<Value>]) -> Result<Vec<M::Bdd>, BddError> {
    let mut built: Vec<M::Bdd> = Vec::with_capacity(ops.len());
    for op in ops {
        let arg = |position: usize| -> &M::Bdd {
            let index = op[position].as_u64().expect("an earlier op");
            &built[usize::try_from(index).expect("an earlier op")]
        };
        let f = match op[0].as_str().expect("an op name") {
            "T" => m.constant(true),
            "v" => m.var(level(&op[1]))?,
            "!" => m.not(arg(1))?,
            "&" => m.and(arg(1), arg(2))?,
            "|" => m.or(arg(1), arg(2))?,
            "^" => m.xor(arg(1), arg(2))?,
            "=" => m.equiv(arg(1), arg(2))?,
            "?" => m.ite(arg(1), arg(2), arg(3))?,
            "E" => {
                let levels = op[2].as_array().expect("levels");
                let vars: Vec<Var> = levels.iter().map(level).collect();
                m.exist(arg(1), &vars)?
            }
            "R" => {
                let pairs = op[2].as_array().expect("pairs");
                let pairs: Vec<(Var, Var)> = pairs
                    .iter()
                    .map(|pair| (level(&pair[0]), level(&pair[1])))
                    .collect();
                m.rename(arg(1), &pairs)?
            }
            other => panic!("unknown op {other}"),
        };
        built.push(f);
    }
    Ok(built)
}

/// The cubes dd's `pick_iter` expands, in its order: the paths of `f` to
/// true, low branch first, written over `care` with `-` for a skipped level.
fn dd_cubes<M: BddManager>(m: &M, f: &M::Bdd, care: &[Var]) -> Result<Vec<String>, BddError> {
    fn walk<M: BddManager>(
        m: &M,
        f: &M::Bdd,
        care: &[Var],
        cube: &mut Vec<u8>,
        out: &mut Vec<String>,
    ) -> Result<(), BddError> {
        match m.node(f)? {
            BddNode::Terminal(false) => {}
            BddNode::Terminal(true) => out.push(String::from_utf8_lossy(cube).into_owned()),
            BddNode::Inner { var, low, high } => {
                let position = care.binary_search(&var).expect("support within care");
                for (value, child) in [(b'0', low), (b'1', high)] {
                    cube[position] = value;
                    walk(m, &child, care, cube, out)?;
                }
                cube[position] = b'-';
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    walk(m, f, care, &mut vec![b'-'; care.len()], &mut out)?;
    Ok(out)
}

/// The assignments of `cube`, counting up over its skipped levels with the
/// top one most significant. dd counts over them in Python's set order, so
/// this is dd's order exactly when a cube skips at most one level.
fn expand(cube: &str) -> Vec<String> {
    let free: Vec<usize> = cube.match_indices('-').map(|(at, _)| at).collect();
    (0..1usize << free.len())
        .map(|number| {
            let mut bytes = cube.as_bytes().to_vec();
            for (rank, &at) in free.iter().rev().enumerate() {
                bytes[at] = if number >> rank & 1 == 1 { b'1' } else { b'0' };
            }
            String::from_utf8_lossy(&bytes).into_owned()
        })
        .collect()
}

/// The node identity of `obligation_receipt.py` (`separator` false) and of
/// `verified_obligations.boolean_identity` (`separator` true): SHA-256 of
/// `T` for true, of `N` and the identity of the complement for a complemented
/// edge, and of `B`, the variable name, a zero byte if `separator`, and the
/// identities of the low and high children for a regular node.
fn identity<M: BddManager>(
    m: &mut M,
    f: &M::Bdd,
    separator: bool,
    memo: &mut HashMap<M::Bdd, [u8; 32]>,
) -> Result<[u8; 32], BddError> {
    if let Some(known) = memo.get(f) {
        return Ok(*known);
    }
    let mut data = Vec::new();
    if m.is_complemented(f)? {
        let regular = m.not(f)?;
        data.push(b'N');
        data.extend(identity(m, &regular, separator, memo)?);
    } else {
        match m.node(f)? {
            BddNode::Terminal(_) => data.push(b'T'),
            BddNode::Inner { var, low, high } => {
                data.push(b'B');
                data.extend(m.var_name(var).expect("declared").bytes());
                if separator {
                    data.push(0);
                }
                data.extend(identity(m, &low, separator, memo)?);
                data.extend(identity(m, &high, separator, memo)?);
            }
        }
    }
    let digest: [u8; 32] = Sha256::digest(&data).into();
    memo.insert(f.clone(), digest);
    Ok(digest)
}

fn text(assignment: &[(Var, bool)]) -> String {
    assignment
        .iter()
        .map(|&(_, value)| if value { '1' } else { '0' })
        .collect()
}

fn check_group<M: BddManager>(group: &Group, max_cubes: usize) -> Result<(), BddError> {
    let mut m = M::from_order(group.order.iter().cloned(), Config::default())?;
    let functions = build(&mut m, &group.ops)?;
    let all: Vec<Var> = (0..group.order.len())
        .map(|index| Var::new(u32::try_from(index).expect("a level")))
        .collect();
    let (mut receipts, mut caches) = (HashMap::new(), HashMap::new());

    for case in &group.cases {
        let at = format!("{}/{}", group.name, case.name);
        let f = &functions[case.f];
        let care: Vec<Var> = case.care.iter().map(|&index| Var::new(index)).collect();
        assert!(care.is_sorted(), "{at}");

        assert_eq!(m.dag_size(f)?, case.dag_size, "{at}: dag_size");
        let support: Vec<u32> = m.support(f)?.iter().map(|var| var.index()).collect();
        assert_eq!(support, case.support, "{at}: support");
        let count: BigUint = case.count.parse().expect("count");
        assert_eq!(m.sat_count(f, &care)?, count, "{at}: count");

        let pick = m.pick(f, &care)?;
        assert_eq!(pick.as_deref().map(text), case.pick, "{at}: pick");
        if let Some(assignment) = &pick {
            let assigned = assignment.iter().map(|&(var, _)| var);
            assert!(assigned.eq(care.iter().copied()), "{at}: pick variables");
        }

        if let (Some(models), Some(cubes)) = (&case.models, &case.cubes) {
            // The same assignments as dd, here in lexicographic order.
            let ours: Vec<String> = m.pick_iter(f, &care)?.map(|a| text(&a)).collect();
            assert!(ours.is_sorted(), "{at}: pick_iter order");
            assert_eq!(&line_hash(&ours), models, "{at}: pick_iter assignments");
            assert_eq!(ours.first(), case.pick.as_ref(), "{at}: first of pick_iter");

            // dd's own order: cube after cube.
            let paths = dd_cubes(&m, f, &care)?;
            match cubes {
                Cubes::Listed(listed) => {
                    assert!(listed.len() <= max_cubes, "{at}");
                    assert_eq!(&paths, listed, "{at}: cubes");
                }
                Cubes::Hashed { count, hash } => {
                    assert_eq!(paths.len(), *count, "{at}: cubes");
                    assert_eq!(&line_hash(&paths), hash, "{at}: cubes");
                }
            }
            let sequence: Vec<String> = paths.iter().flat_map(|cube| expand(cube)).collect();
            if let Some(expected) = &case.sequence {
                assert_eq!(&line_hash(&sequence), expected, "{at}: dd order");
            }
            let mut sorted = sequence;
            sorted.sort_unstable();
            assert_eq!(sorted, ours, "{at}: cubes cover pick_iter");
        }

        let receipt = identity(&mut m, f, false, &mut receipts)?;
        assert_eq!(hex(&receipt), case.receipt, "{at}: receipt identity");
        let cache = identity(&mut m, f, true, &mut caches)?;
        assert_eq!(hex(&cache), case.cache, "{at}: cache identity");

        let exported = m.export_nodes(&all, &[f])?;
        assert_eq!(exported.nodes.len() + 1, case.dag_size, "{at}");
        let json = exported.to_json()?;
        assert_eq!(line_hash(&[json]), case.predicate, "{at}: node order");
    }
    Ok(())
}

fn pins<M: BddManager>() -> Result<(), BddError> {
    let pins: Pins = serde_json::from_str(PINS).expect("fixture");
    assert_eq!(pins.groups.len(), 7);
    for group in &pins.groups {
        if let Some(source) = &group.source_sha256 {
            assert_eq!(group.name, "replay-tiny");
            assert_eq!(&hex(&Sha256::digest(TINY.as_bytes())), source);
        }
        check_group::<M>(group, pins.max_cubes)?;
    }
    Ok(())
}

#[test]
fn native_matches_cudd() -> Result<(), BddError> {
    pins::<NativeManager>()
}

/// dd's `pick_iter` is not lexicographic: it lists one path's assignments
/// before the next path's, and a level both paths skip varies inside each.
#[test]
fn dd_order_differs_from_lexicographic() -> Result<(), BddError> {
    let mut m = NativeManager::from_order(["b0", "b1", "b2"], Config::default())?;
    let care = [Var::new(0), Var::new(1), Var::new(2)];
    let (b1, b2) = (m.var(care[1])?, m.var(care[2])?);
    let f = m.xor(&b1, &b2)?;
    let cubes = dd_cubes(&m, &f, &care)?;
    assert_eq!(cubes, ["-01", "-10"]);
    let dd: Vec<String> = cubes.iter().flat_map(|cube| expand(cube)).collect();
    assert_eq!(dd, ["001", "101", "010", "110"]);
    let ours: Vec<String> = m.pick_iter(&f, &care)?.map(|a| text(&a)).collect();
    assert_eq!(ours, ["001", "010", "101", "110"]);
    Ok(())
}
