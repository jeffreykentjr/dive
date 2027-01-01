//! Every operation against explicit truth tables over at most 12 variables.
//!
//! A random program builds a pool of functions. The same program runs on
//! plain truth tables; afterwards each diagram must denote its table, and the
//! read-only queries (count, support, picks, size, transfer format) must agree
//! with what the table says.

#![allow(
    clippy::many_single_char_names,
    reason = "f, g, a, b are the conventional names for Boolean functions"
)]

use std::collections::HashMap;
use std::rc::Rc;

use dive_bdd::{BddError, BddManager, BddNode, Config, ImageAction, NativeManager, Var};
use num_bigint::BigUint;
use proptest::prelude::*;

type Table = Vec<bool>;

#[derive(Clone, Debug)]
enum Op {
    Var(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Xor(usize, usize),
    Equiv(usize, usize),
    Ite(usize, usize, usize),
    Exist(usize, u16),
    AndExists(usize, usize, u16),
    Rename(usize, Vec<(usize, usize)>),
    Compose(usize, Vec<(usize, usize)>),
    Cube(Vec<(usize, bool)>),
}

fn op() -> impl Strategy<Value = Op> {
    let i = || 0usize..1024;
    prop_oneof![
        4 => i().prop_map(Op::Var),
        1 => i().prop_map(Op::Not),
        3 => (i(), i()).prop_map(|(a, b)| Op::And(a, b)),
        3 => (i(), i()).prop_map(|(a, b)| Op::Or(a, b)),
        2 => (i(), i()).prop_map(|(a, b)| Op::Xor(a, b)),
        2 => (i(), i()).prop_map(|(a, b)| Op::Equiv(a, b)),
        2 => (i(), i(), i()).prop_map(|(a, b, c)| Op::Ite(a, b, c)),
        2 => (i(), any::<u16>()).prop_map(|(a, mask)| Op::Exist(a, mask)),
        3 => (i(), i(), any::<u16>()).prop_map(|(a, b, mask)| Op::AndExists(a, b, mask)),
        3 => (i(), prop::collection::vec((i(), i()), 1..5)).prop_map(|(a, p)| Op::Rename(a, p)),
        3 => (i(), prop::collection::vec((i(), i()), 1..4)).prop_map(|(a, p)| Op::Compose(a, p)),
        1 => prop::collection::vec((i(), any::<bool>()), 0..5).prop_map(Op::Cube),
    ]
}

/// Keep the first pair for each source variable.
fn distinct(pairs: &[(usize, usize)], n: usize) -> Vec<(usize, usize)> {
    let mut seen = vec![false; n];
    pairs
        .iter()
        .map(|&(from, to)| (from % n, to))
        .filter(|&(from, _)| !std::mem::replace(&mut seen[from], true))
        .collect()
}

fn mask_vars(mask: u16, n: usize) -> Vec<usize> {
    (0..n).filter(|&v| mask >> v & 1 == 1).collect()
}

fn bit(assignment: usize, var: usize) -> bool {
    assignment >> var & 1 == 1
}

fn with_bit(assignment: usize, var: usize, value: bool) -> usize {
    (assignment & !(1 << var)) | (usize::from(value) << var)
}

fn exist_table(table: &Table, vars: &[usize]) -> Table {
    let mut out = table.clone();
    for &var in vars {
        out = (0..out.len())
            .map(|a| out[a] || out[a ^ (1 << var)])
            .collect();
    }
    out
}

/// The program on truth tables. Entry `a` of a table is the value under the
/// assignment whose bit `v` is the value of variable `v`.
fn reference(n: usize, ops: &[Op]) -> Vec<Table> {
    let size = 1usize << n;
    let mut pool: Vec<Table> = vec![vec![false; size], vec![true; size]];
    for op in ops {
        let get = |index: &usize| &pool[index % pool.len()];
        let zip = |a: &usize, b: &usize, f: fn(bool, bool) -> bool| -> Table {
            get(a).iter().zip(get(b)).map(|(&x, &y)| f(x, y)).collect()
        };
        let next: Table = match op {
            Op::Var(v) => (0..size).map(|a| bit(a, v % n)).collect(),
            Op::Not(a) => get(a).iter().map(|&x| !x).collect(),
            Op::And(a, b) => zip(a, b, |x, y| x && y),
            Op::Or(a, b) => zip(a, b, |x, y| x || y),
            Op::Xor(a, b) => zip(a, b, |x, y| x != y),
            Op::Equiv(a, b) => zip(a, b, |x, y| x == y),
            Op::Ite(a, b, c) => (0..size)
                .map(|i| if get(a)[i] { get(b)[i] } else { get(c)[i] })
                .collect(),
            Op::Exist(a, mask) => exist_table(get(a), &mask_vars(*mask, n)),
            Op::AndExists(a, b, mask) => {
                exist_table(&zip(a, b, |x, y| x && y), &mask_vars(*mask, n))
            }
            Op::Rename(a, pairs) => {
                let pairs = distinct(pairs, n);
                (0..size)
                    .map(|i| {
                        let source = pairs
                            .iter()
                            .fold(i, |s, &(from, to)| with_bit(s, from, bit(i, to % n)));
                        get(a)[source]
                    })
                    .collect()
            }
            Op::Compose(a, pairs) => {
                let pairs = distinct(pairs, n);
                (0..size)
                    .map(|i| {
                        let source = pairs
                            .iter()
                            .fold(i, |s, &(var, g)| with_bit(s, var, get(&g)[i]));
                        get(a)[source]
                    })
                    .collect()
            }
            Op::Cube(literals) => (0..size)
                .map(|i| literals.iter().all(|&(v, value)| bit(i, v % n) == value))
                .collect(),
        };
        pool.push(next);
    }
    pool
}

fn var(index: usize) -> Var {
    Var::new(u32::try_from(index).unwrap_or(u32::MAX))
}

fn manager<M: BddManager>(n: usize) -> Result<M, BddError> {
    let config = Config::default()
        .with_node_budget(1 << 16)
        .with_image_thread_steps(0);
    M::from_order((0..n).map(|i| format!("v{i}")), config)
}

/// The program on a back end.
fn build<M: BddManager>(m: &mut M, n: usize, ops: &[Op]) -> Result<Vec<M::Bdd>, BddError> {
    let mut pool = vec![m.constant(false), m.constant(true)];
    for op in ops {
        let get = |index: &usize| pool[index % pool.len()].clone();
        let vars = |mask: &u16| mask_vars(*mask, n).into_iter().map(var).collect::<Vec<_>>();
        let next = match op {
            Op::Var(v) => m.var(var(v % n))?,
            Op::Not(a) => m.not(&get(a))?,
            Op::And(a, b) => m.and(&get(a), &get(b))?,
            Op::Or(a, b) => m.or(&get(a), &get(b))?,
            Op::Xor(a, b) => m.xor(&get(a), &get(b))?,
            Op::Equiv(a, b) => m.equiv(&get(a), &get(b))?,
            Op::Ite(a, b, c) => m.ite(&get(a), &get(b), &get(c))?,
            Op::Exist(a, mask) => m.exist(&get(a), &vars(mask))?,
            Op::AndExists(a, b, mask) => m.and_exists(&get(a), &get(b), &vars(mask))?,
            Op::Rename(a, pairs) => {
                let pairs: Vec<_> = distinct(pairs, n)
                    .into_iter()
                    .map(|(from, to)| (var(from), var(to % n)))
                    .collect();
                m.rename(&get(a), &pairs)?
            }
            Op::Compose(a, pairs) => {
                let pairs: Vec<_> = distinct(pairs, n)
                    .into_iter()
                    .map(|(v, g)| (var(v), get(&g)))
                    .collect();
                m.compose(&get(a), &pairs)?
            }
            Op::Cube(literals) => {
                let literals: Vec<_> = literals.iter().map(|&(v, b)| (var(v % n), b)).collect();
                m.cube(&literals)?
            }
        };
        pool.push(next);
    }
    Ok(pool)
}

/// The truth table a diagram denotes, read through `node`.
fn table_of<M: BddManager>(
    m: &M,
    f: &M::Bdd,
    n: usize,
    memo: &mut HashMap<M::Bdd, Rc<Table>>,
) -> Result<Rc<Table>, BddError> {
    if let Some(table) = memo.get(f) {
        return Ok(Rc::clone(table));
    }
    let table = match m.node(f)? {
        BddNode::Terminal(value) => vec![value; 1 << n],
        BddNode::Inner { var, low, high } => {
            let (low, high) = (table_of(m, &low, n, memo)?, table_of(m, &high, n, memo)?);
            (0..1usize << n)
                .map(|a| {
                    if bit(a, var.index() as usize) {
                        high[a]
                    } else {
                        low[a]
                    }
                })
                .collect()
        }
    };
    let table = Rc::new(table);
    memo.insert(f.clone(), Rc::clone(&table));
    Ok(table)
}

/// Satisfying assignments in `pick_iter` order: variable 0 most significant,
/// false before true.
fn models(table: &Table, n: usize) -> Vec<Vec<(Var, bool)>> {
    let mut all: Vec<Vec<(Var, bool)>> = (0..table.len())
        .filter(|&a| table[a])
        .map(|a| (0..n).map(|v| (var(v), bit(a, v))).collect())
        .collect();
    all.sort();
    all
}

fn check<M: BddManager>(n: usize, ops: &[Op], threaded: bool) -> Result<(), BddError> {
    let expected = reference(n, ops);
    let mut m = manager::<M>(n)?;
    if threaded {
        // An image on two threads first: the in-house engine then runs
        // everything that follows on the node store that threads share.
        let step = || ImageAction {
            guard: m.constant(true),
            parts: Vec::new(),
        };
        let all = m.constant(true);
        assert_eq!(m.image(&all, &[step(), step()], 2)?, all);
    }
    let pool = build(&mut m, n, ops)?;
    let all: Vec<Var> = (0..n).map(var).collect();
    let mut memo = HashMap::new();
    let mut by_table: HashMap<&Table, &M::Bdd> = HashMap::new();

    for (index, (f, table)) in pool.iter().zip(&expected).enumerate() {
        assert_eq!(&*table_of(&m, f, n, &mut memo)?, table, "function {index}");
        // Canonical: one handle per function.
        assert_eq!(*by_table.entry(table).or_insert(f), f, "function {index}");
        assert_eq!(m.is_true(f), table.iter().all(|&x| x));
        assert_eq!(m.is_false(f), table.iter().all(|&x| !x));
        assert_eq!(m.is_complemented(f)?, !table[table.len() - 1]);

        let count = table.iter().filter(|&&x| x).count();
        assert_eq!(m.sat_count(f, &all)?, BigUint::from(count));

        let support: Vec<Var> = (0..n)
            .filter(|&v| (0..table.len()).any(|a| table[a] != table[a ^ (1 << v)]))
            .map(var)
            .collect();
        assert_eq!(m.support(f)?, support);
        // Counting over the support alone divides out the free variables.
        assert_eq!(
            m.sat_count(f, &support)?,
            BigUint::from(count >> (n - support.len()))
        );
        if let Some(&dropped) = support.first() {
            let rest: Vec<Var> = all.iter().copied().filter(|&v| v != dropped).collect();
            let outside = BddError::VariableOutsideDomain(dropped);
            assert_eq!(m.sat_count(f, &rest), Err(outside.clone()));
            assert_eq!(m.pick(f, &rest), Err(outside));
        }

        let models = models(table, n);
        assert_eq!(m.pick(f, &all)?, models.first().cloned());
        let limit = if n <= 7 { usize::MAX } else { 48 };
        let picked: Vec<_> = m.pick_iter(f, &all)?.take(limit).collect();
        assert_eq!(picked[..], models[..picked.len()]);
        assert_eq!(picked.len(), models.len().min(limit));

        let size = m.dag_size(f)?;
        assert_eq!(m.dag_size_within(f, size)?, Some(size));
        assert_eq!(m.dag_size_within(f, size - 1)?, None);
        let exported = m.export_nodes(&all, &[f])?;
        assert_eq!(exported.nodes.len() + 1, size);
        assert_eq!(m.import_nodes(&all, &exported)?, vec![f.clone()]);
    }

    // The whole pool as one shared node list, and back.
    let roots: Vec<&M::Bdd> = pool.iter().collect();
    let exported = m.export_nodes(&all, &roots)?;
    assert_eq!(m.import_nodes(&all, &exported)?, pool);

    // Collection keeps every function that still has a handle.
    m.collect_garbage();
    let mut memo = HashMap::new();
    for (f, table) in pool.iter().zip(&expected) {
        assert_eq!(&*table_of(&m, f, n, &mut memo)?, table);
    }
    assert_eq!(build(&mut m, n, ops)?, pool);
    Ok(())
}

fn program() -> impl Strategy<Value = (usize, Vec<Op>)> {
    (1usize..=12, prop::collection::vec(op(), 1..28))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn native_matches_truth_tables((n, ops) in program(), threaded in any::<bool>()) {
        prop_assert_eq!(check::<NativeManager>(n, &ops, threaded), Ok(()));
    }
}
