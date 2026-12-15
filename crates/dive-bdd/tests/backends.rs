//! Behavior a back end must have: exact wide counts, the CUDD-written
//! predicate fixture, node budgets, cancellation, collection and deep orders.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]
#![allow(
    clippy::many_single_char_names,
    reason = "f, g, a, b are the conventional names for Boolean functions"
)]

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use dive_bdd::{
    BddError, BddManager, Config, ImageAction, ImagePart, NativeManager, PREDICATE_FORMAT,
    PredicateNode, PredicateNodes, Var,
};
use num_bigint::BigUint;

/// A frozen record of the Python checker's predicate encoder; its generator was removed with the Python engine.
const FIXTURE: &str = include_str!("fixtures/cudd-predicates.json");

fn var(index: usize) -> Var {
    Var::new(u32::try_from(index).expect("small index"))
}

fn config() -> Config {
    Config::default()
        .with_image_thread_steps(0)
        .with_node_budget(1 << 18)
}

fn numbered<M: BddManager>(count: usize, config: Config) -> M {
    M::from_order((0..count).map(|i| format!("v{i}")), config).expect("manager")
}

fn pow2(exponent: u32) -> BigUint {
    BigUint::from(1u8) << exponent
}

/// `x_i = x_(2k-1-i)` for `i < k`: about `3 * 2^k` nodes in the natural order.
fn mirrored<M: BddManager>(m: &mut M, k: usize) -> Result<M::Bdd, BddError> {
    let mut f = m.constant(true);
    for i in 0..k {
        let (a, b) = (m.var(var(i))?, m.var(var(2 * k - 1 - i))?);
        let same = m.equiv(&a, &b)?;
        f = m.and(&f, &same)?;
    }
    Ok(f)
}

fn wide_counts<M: BddManager>() -> Result<(), BddError> {
    let mut m: M = numbered(200, config());
    let all: Vec<Var> = (0..200).map(var).collect();
    let (a, b) = (m.var(var(0))?, m.var(var(199))?);
    let either = m.or(&a, &b)?;
    assert_eq!(m.sat_count(&either, &all)?, pow2(198) * 3u8);
    assert_eq!(m.sat_count(&either, &[var(0), var(199)])?, 3u8.into());

    let mut parity = m.constant(false);
    for &v in &all {
        let x = m.var(v)?;
        parity = m.xor(&parity, &x)?;
    }
    assert_eq!(m.sat_count(&parity, &all)?, pow2(199));
    assert_eq!(m.dag_size(&parity)?, 201);
    assert_eq!(m.support(&parity)?, all);

    let literals: Vec<_> = (0..200).step_by(3).map(|i| (var(i), i % 2 == 0)).collect();
    let cube = m.cube(&literals)?;
    assert_eq!(m.sat_count(&cube, &all)?, pow2(200 - 67));
    let not_cube = m.not(&cube)?;
    assert_eq!(m.sat_count(&not_cube, &all)?, pow2(200) - pow2(200 - 67));
    assert_eq!(m.sat_count(&m.constant(true), &all)?, pow2(200));
    assert_eq!(m.sat_count(&m.constant(false), &all)?, 0u8.into());
    assert_eq!(m.sat_count(&m.constant(true), &[])?, 1u8.into());
    Ok(())
}

/// The fixture was written by `induction.encode` on CUDD. Importing and
/// re-exporting must reproduce each document byte for byte, with CUDD's node
/// count and the Python checker's exact state count.
fn cudd_fixture<M: BddManager>() -> Result<(), BddError> {
    let doc: serde_json::Value = serde_json::from_str(FIXTURE).expect("fixture is JSON");
    let strings = |key: &str| -> Vec<String> {
        let items = doc[key].as_array().expect("array");
        items
            .iter()
            .map(|name| name.as_str().expect("string").to_owned())
            .collect()
    };
    let mut m = M::from_order(strings("order"), config())?;
    let bits: Vec<Var> = strings("variables")
        .iter()
        .map(|name| m.var_by_name(name).expect("declared"))
        .collect();
    assert!(bits.iter().all(|bit| bit.index() % 2 == 0));

    for case in doc["cases"].as_array().expect("cases") {
        let name = case["name"].as_str().expect("name");
        let predicate = &case["predicate"];
        assert_eq!(predicate["format"], PREDICATE_FORMAT);
        let int = |value: &serde_json::Value| value.as_i64().expect("integer");
        let nodes = predicate["nodes"].as_array().expect("nodes");
        let read = PredicateNodes {
            nodes: nodes
                .iter()
                .map(|node| PredicateNode {
                    bit: u32::try_from(int(&node[0])).expect("bit"),
                    low: int(&node[1]),
                    high: int(&node[2]),
                })
                .collect(),
            roots: vec![int(&predicate["root"])],
        };
        let f = m.import_nodes(&bits, &read)?.pop().expect("one root");
        let size = usize::try_from(case["dag_size"].as_u64().expect("size")).expect("size");
        assert_eq!(m.dag_size(&f)?, size, "{name}");
        let count: BigUint = case["count"]
            .as_str()
            .expect("count")
            .parse()
            .expect("count");
        assert_eq!(m.sat_count(&f, &bits)?, count, "{name}");
        let written = m.export_nodes(&bits, &[&f])?;
        assert_eq!(written, read, "{name}");
        let json = written.to_json()?;
        assert!(
            FIXTURE.contains(&format!("\"predicate\":{json}}}")),
            "{name}"
        );
    }
    Ok(())
}

fn rejects_malformed_predicates<M: BddManager>() -> Result<(), BddError> {
    let mut m: M = numbered(2, config());
    let bits = [var(0), var(1)];
    let node = |bit, low, high| PredicateNode { bit, low, high };
    let cases = [
        (vec![node(2, -1, 1)], 2, "unknown predicate bit"),
        (vec![node(0, -1, 1)], 3, "invalid predicate edge"),
        (vec![node(0, -1, 1)], 0, "invalid predicate edge"),
        (vec![node(0, 2, 1)], 2, "invalid predicate edge"),
    ];
    for (nodes, root, reason) in cases {
        let predicate = PredicateNodes {
            nodes,
            roots: vec![root],
        };
        assert_eq!(
            m.import_nodes(&bits, &predicate),
            Err(BddError::InvalidPredicate(reason))
        );
    }
    // Unordered and unreduced lists are accepted, as the Python decoder does.
    let unordered = PredicateNodes {
        nodes: vec![node(0, -1, 1), node(1, 2, 2), node(1, -1, 3)],
        roots: vec![4, 3],
    };
    let (a, b) = (m.var(var(0))?, m.var(var(1))?);
    assert_eq!(m.import_nodes(&bits, &unordered)?, vec![m.and(&a, &b)?, a]);
    let two_roots = m.export_nodes(&bits, &[&b, &b])?;
    assert_eq!(
        two_roots.to_json(),
        Err(BddError::InvalidPredicate(
            "the predicate document holds exactly one root"
        ))
    );
    Ok(())
}

fn node_budget<M: BddManager>() -> Result<(), BddError> {
    let budget = 2000;
    let mut m: M = numbered(
        32,
        Config::default()
            .with_image_thread_steps(0)
            .with_node_budget(budget),
    );
    // 3 * 2^16 nodes cannot fit.
    assert_eq!(
        mirrored(&mut m, 16),
        Err(BddError::NodeBudgetExceeded { budget })
    );
    assert!(m.stats().nodes <= budget);
    // The manager stays usable and exact.
    let small = mirrored(&mut m, 4)?;
    let all: Vec<Var> = (0..8).map(var).collect();
    assert_eq!(m.sat_count(&small, &all)?, 16u8.into());
    Ok(())
}

/// Garbage does not count against the budget: far more nodes are created
/// than the budget holds, but never that many at once.
fn budget_reclaims_garbage<M: BddManager>() -> Result<(), BddError> {
    let limits = Config::default()
        .with_image_thread_steps(0)
        .with_node_budget(6000)
        .with_cache_log2(12);
    let mut m: M = numbered(16, limits);
    let all: Vec<Var> = (0..16).map(var).collect();
    let keep = mirrored(&mut m, 8)?;
    for round in 1..200 {
        let mut f = mirrored(&mut m, 8)?;
        for i in 0..8 {
            if (round >> i) & 1 == 1 {
                // A deep variable changes the diagram all the way up.
                let x = m.var(var(8 + i))?;
                f = m.xor(&f, &x)?;
            }
        }
        assert_eq!(m.sat_count(&f, &all)?, pow2(15), "round {round}");
    }
    assert!(m.stats().gc_runs > 0);
    assert_eq!(m.sat_count(&keep, &all)?, pow2(8));
    assert_eq!(m.dag_size(&keep)?, 765);
    m.collect_garbage();
    assert_eq!(mirrored(&mut m, 8)?, keep);
    Ok(())
}

fn cancellation<M: BddManager>() -> Result<(), BddError> {
    let flag = Arc::new(AtomicBool::new(false));
    let seen = Arc::clone(&flag);
    let hook = Arc::new(move || seen.load(Ordering::Relaxed));
    let mut m: M = numbered(24, config().with_cancel(hook));
    let small = mirrored(&mut m, 2)?;
    flag.store(true, Ordering::Relaxed);
    assert_eq!(mirrored(&mut m, 12), Err(BddError::Canceled));
    flag.store(false, Ordering::Relaxed);
    assert_eq!(mirrored(&mut m, 2)?, small);
    let all: Vec<Var> = (0..24).map(var).collect();
    let large = mirrored(&mut m, 12)?;
    assert_eq!(m.sat_count(&large, &all)?, pow2(12));
    Ok(())
}

fn argument_errors<M: BddManager>() -> Result<(), BddError> {
    assert!(matches!(
        M::from_order(["a", "b", "a"], config()),
        Err(BddError::DuplicateVariable(name)) if name == "a"
    ));
    let mut m = M::from_order(["a", "b"], config())?;
    let mut other = M::from_order(["a", "b"], config())?;
    assert_eq!(m.var_count(), 2);
    assert_eq!(m.var_name(var(1)), Some("b"));
    assert_eq!(m.var_name(var(2)), None);
    assert_eq!(m.var_by_name("b"), Some(var(1)));
    assert_eq!(m.var_by_name("c"), None);
    assert_eq!(m.level_of_var(var(1)), Some(1));
    assert_eq!(m.level_of_var(var(2)), None);

    let unknown = Err(BddError::UnknownVariable(var(2)));
    let a = m.var(var(0))?;
    assert_eq!(m.var(var(2)), unknown);
    assert_eq!(m.exist(&a, &[var(2)]), unknown);
    assert_eq!(m.and_exists(&a, &a, &[var(2)]), unknown);
    assert_eq!(m.rename(&a, &[(var(0), var(2))]), unknown);
    assert_eq!(m.cube(&[(var(2), true)]), unknown);
    assert_eq!(
        m.sat_count(&a, &[var(2)]),
        Err(BddError::UnknownVariable(var(2)))
    );
    assert!(matches!(
        m.rename(&a, &[(var(0), var(1)), (var(0), var(0))]),
        Err(BddError::DuplicateVariable(name)) if name == "a"
    ));
    assert!(matches!(
        m.compose(&a, &[(var(0), a.clone()), (var(0), a.clone())]),
        Err(BddError::DuplicateVariable(name)) if name == "a"
    ));

    let foreign = other.var(var(0))?;
    assert_ne!(a, foreign);
    assert_eq!(m.and(&a, &foreign), Err(BddError::ForeignHandle));
    assert_eq!(m.not(&foreign), Err(BddError::ForeignHandle));
    assert_eq!(m.dag_size(&foreign), Err(BddError::ForeignHandle));

    let clash = m.cube(&[(var(0), true), (var(0), false)])?;
    assert!(m.is_false(&clash));
    let empty = m.cube(&[])?;
    assert!(m.is_true(&empty));
    Ok(())
}

/// 1,024 state bits, current and next interleaved: 2,048 levels.
fn deep_order<M: BddManager>() -> Result<(), BddError> {
    const BITS: usize = 1024;
    let names = (0..BITS).flat_map(|i| [format!("b{i}"), format!("b{i}_next")]);
    let mut m = M::from_order(names, config())?;
    let current: Vec<Var> = (0..BITS).map(|i| var(2 * i)).collect();
    let next: Vec<Var> = (0..BITS).map(|i| var(2 * i + 1)).collect();
    let back: Vec<(Var, Var)> = next.iter().copied().zip(current.iter().copied()).collect();

    // Every bit flips: built from the deepest bit up, linear in size.
    let mut flip = m.constant(true);
    let mut zero = Vec::new();
    for i in (0..BITS).rev() {
        let (x, y) = (m.var(current[i])?, m.var(next[i])?);
        let differ = m.xor(&x, &y)?;
        flip = m.and(&differ, &flip)?;
        zero.push((current[i], false));
    }
    // Three nodes a bit; the deepest pair shares one through a complement edge.
    assert_eq!(m.dag_size(&flip)?, 3 * BITS);
    let start = m.cube(&zero)?;
    let stepped = m.and_exists(&start, &flip, &current)?;
    let image = m.rename(&stepped, &back)?;
    let ones: Vec<_> = current.iter().map(|&v| (v, true)).collect();
    assert_eq!(image, m.cube(&ones)?);
    assert_eq!(m.pick(&image, &current)?, Some(ones));

    // A chain through every level, and a substitution along all of it.
    let mut parity = m.constant(false);
    for &v in current.iter().rev() {
        let x = m.var(v)?;
        parity = m.xor(&x, &parity)?;
    }
    assert_eq!(m.sat_count(&parity, &current)?, pow2(1023));
    let primed: Vec<_> = current.iter().copied().zip(next.iter().copied()).collect();
    let moved = m.rename(&parity, &primed)?;
    assert_eq!(m.support(&moved)?, next);
    let last = m.var(current[BITS - 1])?;
    let negated = m.not(&last)?;
    let composed = m.compose(&parity, &[(current[BITS - 1], negated)])?;
    assert_eq!(composed, m.not(&parity)?);
    let swap = [
        (current[0], current[BITS - 1]),
        (current[BITS - 1], current[0]),
    ];
    assert_eq!(m.rename(&parity, &swap)?, parity);
    let chosen = m.ite(&parity, &image, &start)?;
    assert_eq!(m.sat_count(&chosen, &current)?, 1u8.into());
    assert_eq!(m.exist(&parity, &current[..BITS - 1])?, m.constant(true));
    assert_eq!(m.export_nodes(&current, &[&parity])?.nodes.len(), BITS);
    assert_eq!(m.pick_iter(&parity, &current)?.take(3).count(), 3);
    Ok(())
}

/// One part that sets bit `target` to `value`, a function of current bits.
fn assign<M: BddManager>(
    m: &mut M,
    target: usize,
    value: &M::Bdd,
) -> Result<ImagePart<M::Bdd>, BddError> {
    let next = m.var(var(2 * target + 1))?;
    Ok(ImagePart {
        relation: m.equiv(&next, value)?,
        quantify: vec![var(2 * target)],
        rename: vec![(var(2 * target + 1), var(2 * target))],
    })
}

/// `BddManager::image` by its definition, one operation at a time.
fn image_by_definition<M: BddManager>(
    m: &mut M,
    states: &M::Bdd,
    actions: &[ImageAction<M::Bdd>],
) -> Result<M::Bdd, BddError> {
    let mut result = m.constant(false);
    for action in actions {
        let mut image = m.and(states, &action.guard)?;
        for part in &action.parts {
            let product = m.and_exists(&image, &part.relation, &part.quantify)?;
            image = m.rename(&product, &part.rename)?;
        }
        result = m.or(&result, &image)?;
    }
    Ok(result)
}

/// Images on one and several threads, and of clustered actions, equal the
/// definition on every layer of a search that collects garbage constantly.
fn images<M: BddManager>() -> Result<(), BddError> {
    const BITS: usize = 6;
    let mut m: M = numbered(2 * BITS, config().with_gc_threshold(16));
    let bit = |m: &mut M, index: usize| m.var(var(2 * (index % BITS)));
    let mut actions = Vec::new();
    for i in 0..BITS {
        // Flip bit i when its neighbor is set.
        let (own, guard) = (bit(&mut m, i)?, bit(&mut m, i + 1)?);
        let flipped = m.not(&own)?;
        actions.push(ImageAction {
            guard,
            parts: vec![assign(&mut m, i, &flipped)?],
        });
    }
    // Two parts that do not interact: clustering joins them.
    let (b0, b3) = (bit(&mut m, 0)?, bit(&mut m, 3)?);
    let (n0, n3) = (m.not(&b0)?, m.not(&b3)?);
    actions.push(ImageAction {
        guard: m.constant(true),
        parts: vec![assign(&mut m, 0, &n0)?, assign(&mut m, 3, &n3)?],
    });
    // The second part reads what the first wrote: it must stay a second step.
    let (b1, b2) = (bit(&mut m, 1)?, bit(&mut m, 2)?);
    actions.push(ImageAction {
        guard: m.or(&b1, &b2)?,
        parts: vec![assign(&mut m, 1, &b2)?, assign(&mut m, 2, &b1)?],
    });
    // A renaming that does not keep the order: bit 5's next value lands on
    // bit 0, above everything else in the result.
    let next5 = m.var(var(11))?;
    actions.push(ImageAction {
        guard: m.constant(true),
        parts: vec![ImagePart {
            relation: m.equiv(&next5, &b0)?,
            quantify: vec![var(0)],
            rename: vec![(var(11), var(0))],
        }],
    });
    let clustered = m.cluster(&actions, 1 << 10)?;
    assert_eq!(clustered[BITS].parts.len(), 1);
    assert_eq!(clustered[BITS + 1].parts.len(), 2);
    assert!(clustered.iter().all(|action| m.is_true(&action.guard)));

    let literals: Vec<(Var, bool)> = (0..BITS).map(|i| (var(2 * i), i == 0)).collect();
    let mut reached = m.cube(&literals)?;
    let mut frontier = reached.clone();
    let mut layers = 0;
    while !m.is_false(&frontier) {
        let expected = image_by_definition(&mut m, &frontier, &actions)?;
        for threads in [1, 2, 3, 16] {
            assert_eq!(m.image(&frontier, &actions, threads)?, expected);
            assert_eq!(m.image(&frontier, &clustered, threads)?, expected);
        }
        let unseen = m.not(&reached)?;
        frontier = m.and(&expected, &unseen)?;
        reached = m.or(&reached, &frontier)?;
        layers += 1;
    }
    assert!(layers > 3);
    let current: Vec<Var> = (0..BITS).map(|i| var(2 * i)).collect();
    assert!(m.sat_count(&reached, &current)? > 8u8.into());
    assert!(m.stats().gc_runs > 0);
    Ok(())
}

/// A manager that computed images of one set of actions on several threads
/// computes those of another set afterwards, even when the first set's nodes
/// have been reclaimed and their places taken.
fn images_of_replaced_actions<M: BddManager>() -> Result<(), BddError> {
    let mut m: M = numbered(8, config().with_gc_threshold(16));
    let states = m.constant(true);
    for round in 0..4usize {
        let mut actions = Vec::new();
        for target in 0..4 {
            let source = m.var(var(2 * ((target + round) % 4)))?;
            let value = if round % 2 == 0 {
                source
            } else {
                m.not(&source)?
            };
            actions.push(ImageAction {
                guard: m.var(var(2 * ((target + 1) % 4)))?,
                parts: vec![assign(&mut m, target, &value)?],
            });
        }
        let expected = image_by_definition(&mut m, &states, &actions)?;
        assert_eq!(m.image(&states, &actions, 3)?, expected, "round {round}");
        drop(actions);
        m.collect_garbage();
    }
    Ok(())
}

/// The node budget bounds what a manager holds however many threads compute
/// its images: a budget too small for one thread is not met by spreading the
/// nodes over several.
fn image_budget<M: BddManager>() {
    const BITS: usize = 20;
    // Two images of a set of about 3 * 2^10 nodes under twenty actions that
    // each flip one bit; the count of the last image and the nodes held.
    let attempt = |budget: usize, threads: usize| {
        let limits = Config::default()
            .with_image_thread_steps(0)
            .with_node_budget(budget)
            .with_gc_threshold(16);
        let mut m: M = numbered(2 * BITS, limits);
        let mut images = || {
            let mut states = m.constant(true);
            for i in 0..BITS / 2 {
                let (a, b) = (m.var(var(2 * i))?, m.var(var(2 * (BITS - 1 - i)))?);
                let same = m.equiv(&a, &b)?;
                states = m.and(&states, &same)?;
            }
            let mut actions = Vec::new();
            for target in 0..BITS {
                let bit = m.var(var(2 * target))?;
                let flipped = m.not(&bit)?;
                actions.push(ImageAction {
                    guard: m.constant(true),
                    parts: vec![assign(&mut m, target, &flipped)?],
                });
            }
            let once = m.image(&states, &actions, threads)?;
            let twice = m.image(&once, &actions, threads)?;
            let current: Vec<Var> = (0..BITS).map(|i| var(2 * i)).collect();
            m.sat_count(&twice, &current)
        };
        let outcome = images();
        (outcome, m.stats().nodes)
    };

    let mut enough = 1 << 8;
    while attempt(enough, 1).0.is_err() {
        enough *= 2;
        assert!(enough < 1 << 24);
    }
    let expected = attempt(enough, 1).0;
    assert!(expected.is_ok());
    let short = enough / 2;
    for threads in [1, 2, 8] {
        let (outcome, nodes) = attempt(short, threads);
        assert!(nodes <= short, "{nodes} nodes held at {threads} threads");
        if threads == 8 {
            assert_eq!(outcome, Err(BddError::NodeBudgetExceeded { budget: short }));
        } else {
            assert!(outcome.is_err() || outcome == expected);
        }
        for factor in [1, 2, 4, 32] {
            let (outcome, nodes) = attempt(enough * factor, threads);
            assert_eq!(outcome, expected, "{threads} threads, {factor} times");
            assert!(
                nodes <= enough * factor,
                "{nodes} nodes at {threads} threads"
            );
        }
    }
}

/// An image on several threads ends at every node budget, the smallest
/// included, when the manager is as full as the budget allows.
fn image_ends_when_full<M: BddManager>() -> Result<(), BddError> {
    for budget in [0usize, 1, 2, 3, 7, 8, 9, 15, 16, 17, 64] {
        for threads in [1, 2, 5] {
            let mut m: M = numbered(
                64,
                Config::default()
                    .with_image_thread_steps(0)
                    .with_node_budget(budget),
            );
            let held = (0..budget)
                .map(|index| m.var(var(index)))
                .collect::<Result<Vec<_>, _>>()?;
            assert_eq!(m.stats().nodes, budget);
            let states = held.first().cloned().unwrap_or_else(|| m.constant(true));
            let step = || ImageAction {
                guard: m.constant(true),
                parts: Vec::new(),
            };
            let actions = [step(), step(), step()];
            assert_eq!(
                m.image(&states, &actions, threads)?,
                states,
                "budget {budget}, {threads} threads"
            );
        }
    }
    Ok(())
}

/// What an operation after an image does within the node budget does not
/// depend on how many threads the image ran on: threads leave no claim on
/// the manager's room behind.
fn image_threads_leave_no_claim<M: BddManager>() -> Result<(), BddError> {
    const VARS: usize = 128;
    let mut held_nodes = Vec::new();
    for threads in [1, 8, VARS - 1] {
        let mut m: M = numbered(
            VARS,
            Config::default()
                .with_image_thread_steps(0)
                .with_node_budget(6_000),
        );
        let vars = (0..VARS)
            .map(|index| m.var(var(index)))
            .collect::<Result<Vec<_>, _>>()?;
        let last = &vars[VARS - 1];
        let actions: Vec<ImageAction<M::Bdd>> = vars[..VARS - 1]
            .iter()
            .map(|guard| ImageAction {
                guard: guard.clone(),
                parts: Vec::new(),
            })
            .collect();
        let image = m.image(last, &actions, threads)?;
        // Hold what the image made: every conjunction and a tree of unions.
        let mut held = Vec::new();
        for guard in &vars[..VARS - 1] {
            held.push(m.and(last, guard)?);
        }
        let mut layer = held.clone();
        while layer.len() > 1 {
            let mut next = Vec::new();
            for pair in layer.chunks(2) {
                next.push(match pair {
                    [a, b] => m.or(a, b)?,
                    _ => pair[0].clone(),
                });
            }
            held.extend(next.iter().cloned());
            layer = next;
        }
        assert_eq!(layer[0], image);
        // New nodes, all kept, far below the budget.
        for i in 0..60 {
            for j in i + 1..60 {
                held.push(m.and(&vars[i], &vars[j])?);
            }
        }
        held_nodes.push(m.stats().nodes);
    }
    assert!(held_nodes.windows(2).all(|pair| pair[0] == pair[1]));
    assert!(held_nodes[0] < 3_000);
    Ok(())
}

/// `or` over `i < count` of `x[first + i] and x[second + i]`.
fn pairs<M: BddManager>(
    m: &mut M,
    count: usize,
    first: usize,
    second: usize,
) -> Result<M::Bdd, BddError> {
    let mut all = m.constant(false);
    for i in 0..count {
        let (a, b) = (m.var(var(first + i))?, m.var(var(second + i))?);
        let both = m.and(&a, &b)?;
        all = m.or(&all, &both)?;
    }
    Ok(all)
}

/// On this image, whatever fits the node budget on one thread fits it on
/// several, although the threads need every quantification cube from the start: a
/// heavy first action, then sixteen light ones with a cube of their own each.
/// An image that fails leaves the same nodes behind at every thread count.
fn image_fits_as_on_one_thread<M: BddManager>() -> Result<(), BddError> {
    let attempt = |budget: usize, threads: usize| -> Result<(bool, usize), BddError> {
        let mut m: M = numbered(
            96,
            Config::default()
                .with_image_thread_steps(0)
                .with_node_budget(budget),
        );
        let fits = {
            let states = pairs(&mut m, 5, 0, 16)?;
            let guard = pairs(&mut m, 5, 8, 24)?;
            let mut actions = vec![ImageAction {
                guard,
                parts: vec![ImagePart {
                    relation: m.constant(true),
                    quantify: (0..32).map(var).collect(),
                    rename: Vec::new(),
                }],
            }];
            for k in 0..16 {
                actions.push(ImageAction {
                    guard: m.constant(true),
                    parts: vec![ImagePart {
                        relation: m.constant(true),
                        quantify: (32..80).chain([80 + k]).map(var).collect(),
                        rename: Vec::new(),
                    }],
                });
            }
            match m.image(&states, &actions, threads) {
                Ok(image) => {
                    assert!(m.is_true(&image));
                    true
                }
                Err(BddError::NodeBudgetExceeded { .. }) => false,
                Err(error) => return Err(error),
            }
        };
        m.collect_garbage();
        Ok((fits, m.stats().nodes))
    };
    let mut fitted = 0;
    let budgets: Vec<usize> = (1_800..=3_200).step_by(100).collect();
    for &budget in &budgets {
        let one = attempt(budget, 1)?;
        fitted += usize::from(one.0);
        for threads in [2, 4] {
            let several = attempt(budget, threads)?;
            assert!(several.0 || !one.0, "budget {budget}, {threads} threads");
            if several.0 == one.0 {
                assert_eq!(several.1, one.1, "budget {budget}, {threads} threads");
            }
        }
    }
    // The sweep crosses the smallest budget that fits on one thread.
    assert!(0 < fitted && fitted < budgets.len(), "{fitted} fitted");
    Ok(())
}

/// An image on several threads keeps nothing alive that the caller has
/// dropped: afterwards the manager holds what it holds after the same image
/// on one thread, and has the same room for what comes next.
fn image_threads_keep_no_action<M: BddManager>() -> Result<(), BddError> {
    let attempt = |budget: usize, threads: usize| -> Result<(usize, bool), BddError> {
        let mut m: M = numbered(
            64,
            Config::default()
                .with_image_thread_steps(0)
                .with_node_budget(budget),
        );
        {
            let (g1, g2) = (pairs(&mut m, 7, 0, 16)?, pairs(&mut m, 7, 8, 24)?);
            let actions = [g1, g2].map(|guard| ImageAction {
                guard,
                parts: Vec::new(),
            });
            let empty = m.constant(false);
            assert_eq!(m.image(&empty, &actions, threads)?, empty);
        }
        m.collect_garbage();
        let left = m.stats().nodes;
        let next = pairs(&mut m, 7, 32, 48).and_then(|a| Ok((a, pairs(&mut m, 7, 40, 56)?)));
        match next {
            Ok(_) => Ok((left, true)),
            Err(BddError::NodeBudgetExceeded { .. }) => Ok((left, false)),
            Err(error) => Err(error),
        }
    };
    let mut fitted = 0;
    let budgets: Vec<usize> = (500..=1_100).step_by(50).collect();
    for &budget in &budgets {
        let Ok(one) = attempt(budget, 1) else {
            // The actions themselves do not fit.
            continue;
        };
        assert_eq!(one.0, 0);
        fitted += usize::from(one.1);
        for threads in [2, 8] {
            assert_eq!(
                attempt(budget, threads)?,
                one,
                "budget {budget}, {threads} threads"
            );
        }
    }
    assert!(0 < fitted && fitted < budgets.len(), "{fitted} fitted");
    Ok(())
}

/// A memory estimate plans the collection threshold and the cache; explicit
/// settings win, and results do not depend on either.
fn memory_estimate<M: BddManager>() -> Result<(), BddError> {
    let mut sizes = Vec::new();
    for config in [
        Config::default().with_image_thread_steps(0),
        Config::default()
            .with_image_thread_steps(0)
            .with_memory_estimate(1 << 20),
        Config::default()
            .with_image_thread_steps(0)
            .with_memory_estimate(1 << 30)
            .with_gc_threshold(64)
            .with_cache_log2(12),
    ] {
        let mut m: M = numbered(24, config.with_node_budget(1 << 16));
        let f = mirrored(&mut m, 10)?;
        sizes.push(m.dag_size(&f)?);
    }
    assert!(sizes.windows(2).all(|pair| pair[0] == pair[1]));
    Ok(())
}

fn on_stack(bytes: usize, test: fn() -> Result<(), BddError>) {
    let outcome = std::thread::Builder::new()
        .stack_size(bytes)
        .spawn(test)
        .expect("spawn")
        .join()
        .expect("no panic");
    assert_eq!(outcome, Ok(()));
}

macro_rules! backend_tests {
    ($module:ident, $manager:ty, $deep_stack:expr) => {
        mod $module {
            use super::*;

            #[test]
            fn wide_counts_are_exact() {
                assert_eq!(wide_counts::<$manager>(), Ok(()));
            }

            #[test]
            fn cudd_predicates_round_trip() {
                assert_eq!(cudd_fixture::<$manager>(), Ok(()));
            }

            #[test]
            fn malformed_predicates_are_rejected() {
                assert_eq!(rejects_malformed_predicates::<$manager>(), Ok(()));
            }

            #[test]
            fn node_budget_is_enforced() {
                assert_eq!(node_budget::<$manager>(), Ok(()));
            }

            #[test]
            fn node_budget_ignores_garbage() {
                assert_eq!(budget_reclaims_garbage::<$manager>(), Ok(()));
            }

            #[test]
            fn cancellation_stops_and_recovers() {
                assert_eq!(cancellation::<$manager>(), Ok(()));
            }

            #[test]
            fn argument_errors_are_reported() {
                assert_eq!(argument_errors::<$manager>(), Ok(()));
            }

            #[test]
            fn images_equal_their_definition() {
                assert_eq!(images::<$manager>(), Ok(()));
            }

            #[test]
            fn image_threads_share_the_node_budget() {
                image_budget::<$manager>();
            }

            #[test]
            fn images_end_when_the_manager_is_full() {
                assert_eq!(image_ends_when_full::<$manager>(), Ok(()));
            }

            #[test]
            fn image_threads_leave_no_claim_behind() {
                assert_eq!(image_threads_leave_no_claim::<$manager>(), Ok(()));
            }

            #[test]
            fn images_fit_the_budget_as_on_one_thread() {
                assert_eq!(image_fits_as_on_one_thread::<$manager>(), Ok(()));
            }

            #[test]
            fn image_threads_keep_no_dropped_action() {
                assert_eq!(image_threads_keep_no_action::<$manager>(), Ok(()));
            }

            #[test]
            fn images_follow_replaced_actions() {
                assert_eq!(images_of_replaced_actions::<$manager>(), Ok(()));
            }

            #[test]
            fn memory_estimate_changes_no_result() {
                assert_eq!(memory_estimate::<$manager>(), Ok(()));
            }

            #[test]
            fn two_thousand_levels_fit_the_stack() {
                on_stack($deep_stack, deep_order::<$manager>);
            }
        }
    };
}

// The in-house engine keeps its work on the heap: a 64 KiB stack is enough.
backend_tests!(native, NativeManager, 64 << 10);

/// The in-house engine polls the hook inside one long operation.
#[test]
fn native_cancels_inside_an_operation() -> Result<(), BddError> {
    let armed = Arc::new(AtomicBool::new(false));
    let polls = Arc::new(AtomicUsize::new(0));
    let (is_armed, count) = (Arc::clone(&armed), Arc::clone(&polls));
    let hook = Arc::new(move || {
        is_armed.load(Ordering::Relaxed) && count.fetch_add(1, Ordering::Relaxed) >= 2
    });
    let mut m: NativeManager = numbered(
        40,
        Config::default()
            .with_image_thread_steps(0)
            .with_cancel(hook),
    );
    // Two halves whose conjunction is far larger than either.
    let mut halves = [m.constant(true), m.constant(true)];
    for i in 0..14 {
        let (a, b) = (m.var(var(i))?, m.var(var(39 - i))?);
        let same = m.equiv(&a, &b)?;
        halves[i % 2] = m.and(&halves[i % 2], &same)?;
    }
    let before = m.stats().nodes;
    armed.store(true, Ordering::Relaxed);
    assert_eq!(m.and(&halves[0], &halves[1]), Err(BddError::Canceled));
    // Two polls let the operation run on; the third stopped it part-way.
    assert_eq!(polls.load(Ordering::Relaxed), 3);
    assert!(m.stats().nodes > before);
    armed.store(false, Ordering::Relaxed);
    let all: Vec<Var> = (0..40).map(var).collect();
    let whole = m.and(&halves[0], &halves[1])?;
    assert_eq!(m.sat_count(&whole, &all)?, pow2(26));
    Ok(())
}

/// Collection returns the in-house arena to exactly the live diagram.
#[test]
fn native_collection_is_exact() -> Result<(), BddError> {
    let mut m: NativeManager = numbered(20, Config::default().with_image_thread_steps(0));
    let keep = mirrored(&mut m, 6)?;
    let size = m.dag_size(&keep)? - 1;
    drop(mirrored(&mut m, 10)?);
    assert!(m.stats().nodes > 3 << 10);
    m.collect_garbage();
    assert_eq!(m.stats().nodes, size);
    assert!(m.stats().peak_nodes > 3 << 10);
    let copy = keep.clone();
    drop(keep);
    m.collect_garbage();
    assert_eq!(m.stats().nodes, size);
    drop(copy);
    m.collect_garbage();
    assert_eq!(m.stats().nodes, 0);
    Ok(())
}
