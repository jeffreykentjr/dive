"""The bdd_race workload on CUDD through dd, for reference timings.

    python crates/dive-bdd/examples/bdd_race.py --model permutation --size 10

Needs the dd package built with CUDD (dd 0.6.0). The manager is configured as the
symbolic checker configures it; the models and the search are those of
bdd_race.rs, so `count` and `reached_nodes` must match its output.
"""

import argparse
import json
import resource
import time

from dd import cudd


def manager(bits):
    b = cudd.BDD(memory_estimate=512 << 20)
    b.configure(reordering=False)
    for i in range(bits):
        b.declare(f"b{i}", f"b{i}_next")
    return b


def assignment(b, updates):
    relation = b.true
    for bit, value in updates:
        relation &= b.var(f"b{bit}_next").equiv(value)
    return relation, [f"b{bit}" for bit, _ in updates], {f"b{bit}_next": f"b{bit}" for bit, _ in updates}


def permutation(slots):
    width = max(1, (slots - 1).bit_length())
    b = manager(slots * width)
    initial = b.cube({f"b{bit}": bool((bit // width) >> (bit % width) & 1) for bit in range(slots * width)})
    actions = []
    for slot in range(slots - 1):
        updates = []
        for i in range(width):
            left, right = slot * width + i, (slot + 1) * width + i
            updates.append((left, b.var(f"b{right}")))
            updates.append((right, b.var(f"b{left}")))
        actions.append((b.true, [assignment(b, updates)]))
    return b, [f"b{bit}" for bit in range(slots * width)], initial, actions


def philosophers(count):
    b = manager(2 * count)

    def state(who, value):
        return b.cube({f"b{2 * who}": bool(value & 1), f"b{2 * who + 1}": bool(value & 2)})

    def assign(who, value):
        low = b.true if value & 1 else b.false
        high = b.true if value & 2 else b.false
        return assignment(b, [(2 * who, low), (2 * who + 1, high)])

    actions = []
    for who in range(count):
        left, right = (who - 1) % count, (who + 1) % count
        actions.append((state(who, 0) & ~state(left, 2), [assign(who, 1)]))
        actions.append((state(who, 1) & state(right, 0), [assign(who, 2)]))
        actions.append((state(who, 2), [assign(who, 0)]))
    initial = b.cube({f"b{bit}": False for bit in range(2 * count)})
    return b, [f"b{bit}" for bit in range(2 * count)], initial, actions


def image(b, states, guard, updates):
    result = states & guard
    for relation, old, rename in updates:
        result = b.let(rename, cudd.and_exists(result, relation, old))
    return result


def state_count(b, variables, root):
    """finite_relation.FiniteRelation.state_count without the float shortcut."""
    width = len(variables)
    positions = {name: i for i, name in enumerate(sorted(variables, key=b.level_of_var))}
    memo = {b.true: (width, 1)}

    def below(edge, start):
        level, count = memo[~edge if edge.negated else edge]
        if edge.negated:
            count = (1 << (width - level)) - count
        return count << (level - start)

    stack = [~root if root.negated else root]
    while stack:
        node = stack[-1]
        if node in memo:
            stack.pop()
            continue
        low, high = node.low, node.high
        missing = [c for c in (~e if e.negated else e for e in (low, high)) if c not in memo]
        if missing:
            stack.extend(missing)
            continue
        level = positions[node.var]
        memo[node] = (level, below(low, level + 1) + below(high, level + 1))
        stack.pop()
    return below(root, 0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--model", default="permutation")
    parser.add_argument("--size", type=int, default=8)
    args = parser.parse_args()

    start = time.perf_counter()
    b, variables, initial, actions = {"permutation": permutation, "philosophers": philosophers}[args.model](args.size)
    reached = frontier = initial
    levels = images = 0
    while frontier != b.false:
        successors = b.false
        for guard, updates in actions:
            successors |= image(b, frontier, guard, updates)
            images += 1
        frontier = successors & ~reached
        reached |= frontier
        levels += 1
    count = state_count(b, variables, reached)
    seconds = time.perf_counter() - start
    print(json.dumps({
        "backend": "cudd",
        "model": args.model,
        "size": args.size,
        "seconds": round(seconds, 3),
        "levels": levels,
        "images": images,
        "count": str(count),
        "reached_nodes": reached.dag_size,
        "peak_nodes": b.statistics()["peak_nodes"],
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }, separators=(",", ":")))


main()
