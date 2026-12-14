#!/usr/bin/env python3
"""Exact finite path layers and k-induction over one source-bound relation."""

import argparse
import gc
import hashlib
import json
from pathlib import Path
import sys
import time

from dd import cudd
from engine import SourceModel, Unsupported, require, validate_finding
from induction import write_atomic
from property_proof import PropertyModel
from worker_process import Stopped, limit_memory, profiled, run_helper


def digest(data):
    return hashlib.sha256(data).hexdigest()


OUTSIDE_LAYOUT = "symbolic path source emits outside the finite layout"


class PathModel(SourceModel):
    """Track action-layout escapes on their exact source guards.

    Without a layout invariant the layout is read from Init on the first
    trial and grown by the recorded escapes afterwards, as a property proof
    infers it.
    """

    def __init__(self, doc, type_invariant, manager, inferred=None):
        self.infer_layout = type_invariant is None
        self.inferred = inferred
        self.escapes = {}
        self.layout_domain = None
        super().__init__(doc, type_invariant, manager)

    value_layout = PropertyModel.value_layout
    same_shape = PropertyModel.same_shape
    escape_key = PropertyModel.escape_key
    grow_layout = PropertyModel.grow_layout

    @property
    def structural_sequences(self):
        return self.infer_layout

    def layout_types(self, name):
        if not self.infer_layout:
            return super().layout_types(name)
        if self.inferred is not None:
            return self.inferred
        # An Init that is a conjunction of x \in S and x \subseteq S bounds
        # every initial state as a type invariant does. Otherwise the layout
        # is read from the values Init assigns.
        try:
            return self.infer_types(self.doc["init"])
        except (ValueError, KeyError, IndexError, TypeError):
            # Every refusal of the reader, as the Rust engine reads them.
            return PropertyModel.initial_layout(self)

    def layout_escape(self, path, outside, guard, reason):
        if guard is None:
            super().layout_escape(path, outside, guard, reason)
        elif not self.infer_layout:
            self.invalid_sources |= guard & self.any(outside.values())
        else:
            PropertyModel.record_escapes(self, path, outside, guard)


def image(model, layer):
    admitted = layer & model.constraint
    require(admitted & model.invalid_sources == model.b.false, OUTSIDE_LAYOUT)
    return model.any(model.image(admitted, guard, parts) for guard, parts in model.actions)


def deadlocked(model):
    # Admitted states no action leaves, when deadlock is checked; as in
    # SourceModel.violations.
    if not model.doc["check_deadlock"]:
        return None
    return model.constraint & ~model.any(guard for guard, _ in model.actions)


def induction_step(model, length):
    dead = deadlocked(model)
    safe = model.conjunction(term for _, term in model.properties)
    if dead is not None:
        safe &= ~dead
    legal = model.conjunction(~model.encoding(bits, index)
                              for bits, choices in model.layout.values() if choices
                              for index, key in enumerate(choices) if model.padding(key))
    legal &= model.canonical_sequences()
    # The invariants are read in every legal state and every state the chain reaches.
    model.check_invariant_partials(legal)
    frontier = legal & safe
    for depth in range(1, length + 1):
        # Every admitted state of the chain takes TLC's actions.
        model.check_action_partials(frontier & model.constraint)
        frontier = image(model, frontier)
        model.check_invariant_partials(frontier)
        if depth < length:
            frontier &= safe
    bad = frontier & ~safe
    result = dict(bound=length, base="unsat", step="unsat")
    if bad != model.b.false:
        result["step"] = "sat"
        result["final_assignment"] = model.decode(model.b.pick(bad, care_vars=set(model.variables)))
    return result


def solve(model, bounds, induction):
    layers = [model.initial]
    completed = []
    timings = []
    dead = deadlocked(model)
    for depth in range(max(max(bounds), induction or 0) + 1):
        started = time.monotonic()
        if depth:
            # Keeping the full exact-depth image preserves explicit stuttering
            # and revisits. Only admitted source states can take another step.
            layers.append(image(model, layers[-1]))
        layer = layers[-1]
        # TLC fails on a partial operator in a state's invariants before it
        # judges them.
        model.check_invariant_partials(layer)
        for name, safe in model.properties:
            bad = layer & ~safe
            if bad != model.b.false:
                row, trace = model.failure(layers, bad, dict(kind="invariant", name=name), reused=False)
                row.update(path_depth=depth, completed_bounds=completed, model_proved=False)
                return row, trace, timings
        # Every admitted state of the layer, the last one too, takes TLC's actions.
        model.check_action_partials(layer & model.constraint)
        if dead is not None and layer & dead != model.b.false and model.invariant_partials:
            # TLC reads a successor's invariants while it still expands the
            # layer, so an evaluation error there and the deadlock come in
            # its search order, which is not ported.
            admitted = layer & model.constraint
            successors = model.any(model.image(admitted, guard, parts) for guard, parts in model.actions)
            model.check_invariant_partials(successors)
        if dead is not None and layer & dead != model.b.false:
            row, trace = model.failure(layers, layer & dead, dict(kind="deadlock"), reused=False)
            row.update(path_depth=depth, completed_bounds=completed, model_proved=False)
            return row, trace, timings
        if depth in bounds:
            admitted = model.state_count(layer & model.constraint)
            completed.append(dict(path_bound=depth, admitted_states=admitted,
                                  bad_prefix="unsat", executions="sat" if admitted else "unsat"))
        timings.append(round(time.monotonic() - started, 9))
    verdict = "bounded-safe" if completed[-1]["admitted_states"] else "executions-too-short"
    row = dict(verdict=verdict, completed_bounds=completed, model_proved=False)
    if induction:
        step = induction_step(model, induction)
        row.update(induction=step, model_proved=step["step"] == "unsat")
        row["verdict"] = "inductive-safety" if row["model_proved"] else "induction-inconclusive"
    return row, None, timings


def check(args, raw, manager, source_digests, exporter_digest):
    doc = json.loads(raw)
    require(doc["symmetry"] is None, "symbolic paths with SYMMETRY")
    require(not doc["explicit_deadlock"], "symbolic paths with explicit CHECK_DEADLOCK TRUE")
    require(doc["invariants"], "symbolic paths require a configured invariant")
    bounds = sorted(set(args.path_bound))
    type_invariant = args.type_invariant
    if type_invariant is None and any(name == "TypeInvariant" for name, _ in doc["invariants"]):
        type_invariant = "TypeInvariant"
    binding = dict(format="dive-symbolic-path-receipt-v1", input_sha256=digest(raw.encode()),
                   exporter_sha256=exporter_digest, source_sha256=source_digests,
                   type_invariant=type_invariant,
                   bounds=bounds, k_induction=args.k_induction)
    expect = None
    if args.verify_path_receipt:
        with Path(args.verify_path_receipt).open() as stream:
            expect = json.load(stream)
        require(isinstance(expect, dict) and expect.get("binding") == binding,
                "path receipt does not match the bound query")
    # The first layout binds in the caller's manager and every later one in
    # a new manager, so a fallback starts afresh, as the Rust engine does.
    binds = 0

    def fresh():
        nonlocal manager, binds
        if binds:
            manager = cudd.BDD(memory_estimate=512 << 20)
        binds += 1
        return manager

    solved = None
    if type_invariant is not None:
        started = time.monotonic()
        model = PathModel(doc, type_invariant, fresh())
        actions, construction = len(model.actions), time.monotonic() - started
        started = time.monotonic()
        solved = solve(model, set(bounds), args.k_induction)
        layout = "invariant:" + type_invariant
    else:
        # A configured invariant that declares one finite bound for every
        # state variable is the layout, in configuration order; one that
        # does not bind is passed over. A source outside the chosen layout
        # hands the check to an inferred layout.
        for name, _ in doc["invariants"]:
            started = time.monotonic()
            try:
                model = PathModel(doc, name, fresh())
            except (Unsupported, OSError, ValueError, KeyError, IndexError, TypeError, RecursionError):
                continue
            actions, construction = len(model.actions), time.monotonic() - started
            started = time.monotonic()
            try:
                solved = solve(model, set(bounds), args.k_induction)
            except Unsupported as error:
                if str(error) != OUTSIDE_LAYOUT:
                    raise
                break
            layout = "invariant:" + name
            break
    if solved is None:
        layout = "inferred"
        inferred = None
        for trial in range(8):
            started = time.monotonic()
            model = PathModel(doc, None, fresh() if trial == 0 else manager, inferred)
            # Build relation partitions once for all depth images and the induction step.
            actions = len(model.actions)
            construction = time.monotonic() - started
            started = time.monotonic()
            try:
                solved = solve(model, set(bounds), args.k_induction)
                break
            except Unsupported as error:
                # The layers before an escaping admitted source are exact; a
                # trial over an inferred layout grows it by the escapes instead.
                if not model.infer_layout or str(error) != OUTSIDE_LAYOUT or not model.escapes:
                    raise
                inferred = model.grow_layout()
        else:
            names = ", ".join(sorted(model.escapes))
            raise ValueError(f"cannot certify inferred finite layout: enabled assignment leaves bounds for {names}")
    row, trace, timings = solved
    checking = time.monotonic() - started
    receipt = dict(binding=binding, result=row.copy())
    if expect is not None:
        require(receipt == expect and trace is None, "path receipt differs from freshly checked obligations")
        row["receipt_rechecked"] = True
    if trace:
        validate_finding(args, args.module, args.config, row, trace, True)
    if args.write_path_receipt and trace is None:
        write_atomic(Path(args.write_path_receipt), (json.dumps(receipt, sort_keys=True) + "\n").encode())
    row.update(strategy="symbolic-path", query=binding, layout=layout, state_bits=len(model.variables),
               relation_actions=actions, active_properties=[name for name, _ in model.properties],
               relation_build_seconds=construction, depth_seconds=timings, query_seconds=checking)
    print(json.dumps(profiled(row)), flush=True)
    return 11 if trace else 0


def main(args):
    limit_memory(args.max_memory)
    sources = [Path(args.module), Path(args.config)]
    source_digests = [digest(path.read_bytes()) for path in sources]
    exported = run_helper([args.exporter, args.module, args.config], "Dive frontend", args.max_memory)
    require(exported.returncode == 0, "Dive frontend: " + exported.stderr.strip())
    require([digest(path.read_bytes()) for path in sources] == source_digests,
            "source or CFG changed during binding")
    manager = cudd.BDD(memory_estimate=512 << 20)
    try:
        status = check(args, exported.stdout, manager, source_digests, digest(Path(args.exporter).read_bytes()))
    except Unsupported as error:
        print(json.dumps(profiled(dict(verdict="unsupported", reason=str(error)))), flush=True)
        status = 2
    finally:
        gc.collect()
    return status


if __name__ == "__main__":
    try:
        sys.exit(main(argparse.Namespace(**json.loads(sys.argv[1]))))
    except (MemoryError, Stopped) as error:
        print(json.dumps(profiled(dict(verdict="stopped", reason=str(error) or "memory exhausted"))), flush=True)
        sys.exit(4)
    except (Unsupported, OSError, ValueError, KeyError, IndexError, TypeError, RecursionError) as error:
        print(json.dumps(profiled(dict(verdict="unsupported", reason=str(error)))), flush=True)
        sys.exit(2)
