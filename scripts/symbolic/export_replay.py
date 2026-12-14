#!/usr/bin/env python3
"""Export the symbolic engine's reachability problem as a backend-neutral replay fixture.

The engine binds the model and runs its own check. The fixture then holds the
bound diagrams, the layer schedule and the engine's results, so a harness with
no TLA+ knowledge can redo the fixed point on another decision-diagram package.
"""

import argparse
from array import array
import gzip
import itertools
import json
from pathlib import Path
import resource
import sys
import time

from dd import cudd

import engine
from finite_relation import equal
import replay_reference
from worker_process import run_helper

CHUNK = 1 << 16


def bind(args):
    """Select the representation exactly as `engine.check_revisions` does for a fresh check."""
    exported = run_helper([args.exporter, args.module, args.config], "Dive frontend", None)
    engine.require(exported.returncode == 0, "Dive frontend: " + exported.stderr.strip())
    doc = json.loads(exported.stdout)
    estimate = 512 << 20
    try:
        model = engine.bind_source_model(doc, args.type_invariant, cudd.BDD(memory_estimate=estimate),
                                         args.order_by_path, args.single_partition, None)
        return model, "bits", estimate
    except engine.Unsupported:
        layout = [expr for name, expr in doc["invariants"] if name == args.type_invariant]
        if args.order_by_path or args.single_partition or len(layout) != 1:
            raise
        from finite_values import FiniteValueModel, whole_record_layout
        if not whole_record_layout(doc, layout[0]):
            raise
        return FiniteValueModel(doc, layout[0]), "whole-values", 1 << 30


def watch_sources(model):
    """Record the node count of each distinct diagram the engine expands."""
    sizes = []
    last = [None]
    image = model.image

    def observed(states, *rest):
        if states != last[0]:
            last[0] = states
            sizes.append(states.dag_size)
        return image(states, *rest)

    model.image = observed
    return sizes


def check(name, kind, holds, when="layer"):
    return dict(name=name, kind=kind, when=when, holds=holds)


def bits_problem(model, run):
    row, trace = model.check(None) if run else (None, None)
    b = model.b
    # The fixture has no check for a recorded partial operator.
    engine.require(model.no_partials(), "replay fixture with a partial operator that can fail")
    checks = []
    if model.invalid_sources != b.false:
        checks.append(check("assignment outside finite layout", "encoding",
                            ~(model.constraint & model.invalid_sources)))
    checks.extend(check(name, "invariant", prop) for name, prop in model.properties)
    if model.doc["check_deadlock"]:
        checks.append(check("deadlock", "deadlock", ~model.constraint | model.any(g for g, _ in model.actions)))
    if not model.symmetry:
        count = [[]]
    elif isinstance(model, engine.PermutedModel):
        count = [[b.var(name).equiv(value) for name, value in rename.items()]
                 for rename in model.permutations.values()]
    else:
        roles = range(len(model.roles))
        count = [[model.conjunction(equal(b.var(x), b.var(y)) for t, u in enumerate(perm) if t != u
                                    for x, y in zip(model.roles[t], model.roles[u]))]
                 for perm in itertools.permutations(roles)]
    problem = dict(
        current=model.variables, initial=model.initial, constraint=model.constraint,
        initial_generated=model.initial_generated, checks=checks, count=count,
        actions=[dict(guard=guard, count_guard=guard, partitions=parts) for guard, parts in model.actions],
        retain_layers=True,
    )
    return problem, row, trace


def whole_problem(model, run):
    b = model.b
    if run:
        # Take the very diagrams the engine's search builds for itself.
        captured = {}
        for method in ("initial_states", "successor_obligations"):
            def capture(*args, original=getattr(model, method), method=method):
                captured[method] = original(*args)
                return captured[method]
            setattr(model, method, capture)
        row, trace = model.check(None)
        initial = captured["initial_states"]
        actions, (invalid, *deadlock) = captured["successor_obligations"]
    else:
        row = trace = None
        initial = model.initial_states(b.true)
        actions, (invalid, *deadlock) = model.successor_obligations()
    checks = [check(invalid[0], "encoding", invalid[1])]
    checks.extend(check(name, "invariant", model.predicate(expr, {})) for name, expr in model.doc["invariants"])
    checks.extend(check(name, "deadlock", holds) for name, holds in deadlock)
    problem = dict(
        current=model.variables, initial=initial, constraint=b.true,
        initial_generated=model.state_count(initial), checks=checks, count=[[]],
        actions=[dict(guard=guard, count_guard=guard, partitions=parts) for guard, parts in actions],
        retain_layers=True,
    )
    return problem, row, trace


def ring_problem(ring, run):
    """The source-pinned EWD998 benchmark: one relation per action, invariant on the closure."""
    row = ring.check() if run else None
    problem = dict(
        current=ring.variables, initial=ring.initial, constraint=ring.b.true,
        initial_generated=ring.state_count(ring.initial), count=[[]],
        checks=[check("invariant", "invariant", ring.invariant(ring.values), "final")],
        actions=[dict(guard=ring.b.true, count_guard=action.witness,
                      partitions=[(action.relation, list(action.to_next), action.to_current)])
                 for action in ring.actions],
        retain_layers=False,
    )
    if run:
        row = dict(verdict="success", distinct=row["distinct"], generated=row["generated"],
                   depth=row["depth"], reachable_bdd_nodes=row["final_bdd_nodes"])
    return problem, row, None


class Encoder:
    """Shared node list with complement edges; reference 1 is TRUE and node k has reference k + 2."""

    def __init__(self, b):
        self.ids = {int(b.true): 1}
        self.nodes = array("q")

    def ref(self, root):
        ids, nodes = self.ids, self.nodes
        stack = [~root if root.negated else root]
        while stack:
            node = stack[-1]
            if int(node) in ids:
                stack.pop()
                continue
            low, high = node.low, node.high
            children = [~edge if edge.negated else edge for edge in (low, high)]
            missing = [child for child in children if int(child) not in ids]
            if missing:
                stack.extend(missing)
                continue
            nodes.extend((node.level, *(-ids[int(edge) & ~1] if edge.negated else ids[int(edge)]
                                        for edge in (low, high))))
            ids[int(node)] = len(nodes) // 3 + 1
            stack.pop()
        value = ids[int(root) & ~1]
        return -value if root.negated else value


def encode(b, problem):
    current = problem["current"]
    levels = {name: b.level_of_var(name) for name in current}
    levels.update((name + "_next", b.level_of_var(name + "_next")) for name in current)
    assert sorted(levels.values()) == list(range(2 * len(current))), "unexpected manager variables"
    encoder = Encoder(b)
    partitions = {}

    def partition(part):
        relation, quantify, rename = part
        key = (encoder.ref(relation), tuple(sorted(levels[name] for name in quantify)),
               tuple(sorted((levels[source], levels[target]) for source, target in rename.items())))
        return partitions.setdefault(key, len(partitions))

    document = dict(
        levels=len(levels),
        variables=[dict(name=name, current=levels[name], next=levels[name + "_next"]) for name in current],
        initial=encoder.ref(problem["initial"]),
        constraint=encoder.ref(problem["constraint"]),
        initial_generated=str(problem["initial_generated"]),
        actions=[
            dict(guard=encoder.ref(action["guard"]), count_guard=encoder.ref(action["count_guard"]),
                 partitions=[partition(part) for part in action["partitions"]])
            for action in problem["actions"]
        ],
        checks=[dict(item, holds=encoder.ref(item["holds"])) for item in problem["checks"]],
        count=dict(permutations=[[encoder.ref(equation) for equation in equations]
                                 for equations in problem["count"]]),
    )
    document["partitions"] = [
        dict(relation=relation, quantify=list(quantify), rename=[list(pair) for pair in rename])
        for relation, quantify, rename in partitions
    ]
    return document, encoder.nodes


def write(path, document, nodes):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "wt", encoding="ascii") as stream:
        stream.write(json.dumps(document, separators=(",", ":"))[:-1] + ',"nodes":[')
        for start in range(0, len(nodes), 3 * CHUNK):
            part = nodes[start:start + 3 * CHUNK]
            stream.write(("," if start else "") + ",".join(
                f"[{part[i]},{part[i + 1]},{part[i + 2]}]" for i in range(0, len(part), 3)))
        stream.write("]}\n")


def export(args):
    started = time.monotonic()
    if args.ewd998_nodes:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "perf/scale"))
        import ewd998
        ewd998.admit(args.module, args.config)
        model, encoding, estimate = ewd998.Ring(args.ewd998_nodes), "ewd998-ring", 2**30
        build = ring_problem
    else:
        model, encoding, estimate = bind(args)
        build = bits_problem if encoding == "bits" else whole_problem
    bound = time.monotonic()
    observed = watch_sources(model)
    problem, row, trace = build(model, not args.skip_engine_check)
    checked = time.monotonic()
    engine_rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    del model.image
    b = model.b

    # The fixture's schedule supplies the per-layer numbers. It must reproduce
    # the engine's run on the engine's own diagrams before anything is written.
    result = replay_reference.fixpoint(b, problem)
    keys = (("verdict", "distinct", "generated", "depth", "reachable_bdd_nodes")
            if result["verdict"] == "success" else ("verdict", "check", "depth"))
    expected = {key: result[key] for key in keys}
    if row is not None:
        if trace is None:
            engine_result = {key: row[key] for key in keys}
        else:
            ending = row["ending"]
            engine_result = dict(verdict="violation", check=ending.get("name", ending["kind"]), depth=row["depth"])
        assert expected == engine_result, (expected, engine_result)
        assert [layer["source_nodes"] for layer in result["iterations"]] == observed, "the engine expanded other sources"

    document, nodes = encode(b, problem)
    expected["iterations"] = result["iterations"]
    for key in ("distinct", "generated"):
        if key in expected:
            expected[key] = str(expected[key])
    fixture = dict(
        format=replay_reference.FORMAT,
        model=dict(
            module=args.module.name, config=args.config.name, encoding=encoding,
            order_by_path=args.order_by_path, single_partition=args.single_partition,
            **({"ring_nodes": args.ewd998_nodes} if args.ewd998_nodes else {}),
        ),
        engine=dict(
            package="dd 0.6.0 on CUDD 3.0.0", memory_estimate=estimate, reordering=False,
            bind_seconds=round(bound - started, 6),
            **({} if row is None else {"check_seconds": round(checked - bound, 6), "peak_rss_kib": engine_rss}),
        ),
        schedule=dict(layers="breadth-first", source="reached-if-fewer-nodes-else-frontier",
                      image="guard-then-partitions-in-order", union="actions-in-order",
                      retain_layers=problem["retain_layers"]),
        **document,
        expected=expected,
    )
    write(args.output, fixture, nodes)
    print(json.dumps(dict(
        fixture=str(args.output), bytes=args.output.stat().st_size, encoding=encoding,
        variables=len(problem["current"]), actions=len(document["actions"]),
        partitions=len(document["partitions"]), nodes=len(nodes) // 3,
        engine=fixture["engine"], export_seconds=round(time.monotonic() - checked, 6),
        **{k: v for k, v in expected.items() if k != "iterations"},
        layers=len(expected["iterations"]),
    )), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path, help="TLA+ module, or the EWD998 source directory with --ewd998-nodes")
    parser.add_argument("config", type=Path, help="configuration, or the CommunityModules directory with --ewd998-nodes")
    parser.add_argument("--output", "-o", type=Path, required=True, help="fixture path; a .gz suffix compresses it")
    parser.add_argument("--type-invariant", default="TypeInvariant")
    parser.add_argument("--exporter", default="target/release/examples/symbolic_input")
    parser.add_argument("--order-by-path", action="store_true")
    parser.add_argument("--single-partition", action="store_true")
    parser.add_argument("--ewd998-nodes", type=int, choices=(2, 3, 4, 5),
                        help="export scripts/perf/scale/ewd998.py at this ring size")
    parser.add_argument("--skip-engine-check", action="store_true",
                        help="bind only; take the expected results from the fixture's own schedule")
    export(parser.parse_args())


if __name__ == "__main__":
    main()
