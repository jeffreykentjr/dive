#!/usr/bin/env python3
"""Print the Python engine's probe stream for one request. README.md defines the protocol.

    probe.py REQUEST.json [--dive PATH] [--mutate NAME] [--dump-seq N --dump-dir DIR]

The engine's own drivers run unchanged. Each model class is replaced by a
subclass that reports at the pipeline checkpoints, the exporter is replaced by
the request's documents, and printed rows become `result` or `refusal` events.
"""

import argparse
import builtins
import gc
import hashlib
import json
import linecache
from pathlib import Path
import queue
import sys
import threading
from types import SimpleNamespace

ENGINE_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ENGINE_DIR))

from dd import cudd  # noqa: E402
import bounded_path  # noqa: E402
import check_named_induction  # noqa: E402
import engine  # noqa: E402
import finite_values  # noqa: E402
import property_proof  # noqa: E402
import worker_process  # noqa: E402

EXPORTER = "probe:exporter"
MUTATIONS = ("order-by-path", "single-partition", "swap-next")
FIRST_KIND = {"source": "source", "permuted": "source", "whole": "source",
              "property": "property", "path": "path", "induction": "induction"}


def plain(value):
    """Tuples as lists, so that a Python sort key or finite value is JSON."""
    if isinstance(value, (tuple, list)):
        return [plain(item) for item in value]
    if isinstance(value, frozenset):
        return [plain(item) for item in sorted(value, key=finite_values.order)]
    return value


def classify(error):
    """`named` for a refusal the engine words itself, `accidental` for a Python exception text."""
    if isinstance(error, (engine.Unsupported, worker_process.Stopped, MemoryError)):
        return "named"
    last = error.__traceback__
    while last is not None and last.tb_next is not None:
        last = last.tb_next
    if last is not None:
        filename = last.tb_frame.f_code.co_filename
        line = linecache.getline(filename, last.tb_lineno).strip()
        if Path(filename).parent == ENGINE_DIR and line.startswith("raise "):
            return "named"
    return "accidental"


class Stream:
    def __init__(self, request, folder, out, dive, mutation, dump_seq, dump_dir):
        self.request = request
        self.folder = folder
        self.out = out
        self.dive = dive
        self.mutation = mutation
        self.dump_seq = dump_seq
        self.dump_dir = dump_dir
        self.seq = 0
        self.first_kind = FIRST_KIND[request["kind"]]
        self.ctx = dict(entry=request["entry"], kind=self.first_kind, revision=0, attempt=0, trial=0)
        self.stage = "input"
        self.pending = None
        self.exports = 0
        self.refining = False
        self.refine_revision = -1
        self.requests = 0
        self.child = None
        self.sweeping = None
        self.sweep_layers = []
        self.certified = 0
        self.escapes = []
        self.path_model = None
        self.path_mode = None
        self.path_depth = 0
        self.managers = {}
        self.collected = []
        self.main_thread = threading.current_thread()

    # Identity of a Boolean function: content hash, node count and support.

    def digest(self, node):
        manager = node.bdd
        _, memo = self.managers.setdefault(id(manager), (manager, {}))
        true = manager.true

        def regular(edge):
            return ~edge if edge.negated else edge

        def edge_digest(edge):
            inner = memo[regular(edge)]
            return hashlib.sha256(b"N" + inner).digest() if edge.negated else inner

        stack = [regular(node)]
        while stack:
            current = stack[-1]
            if current in memo:
                stack.pop()
            elif current == true:
                memo[current] = hashlib.sha256(b"T").digest()
                stack.pop()
            else:
                low, high = current.low, current.high
                missing = [child for child in (regular(low), regular(high)) if child not in memo]
                if missing:
                    stack.extend(missing)
                else:
                    memo[current] = hashlib.sha256(
                        b"B" + current.var.encode("ascii") + edge_digest(low) + edge_digest(high)).digest()
                    stack.pop()
        return edge_digest(node)

    def bdd(self, node):
        manager = node.bdd
        if node == manager.true:
            return "T"
        if node == manager.false:
            return "F"
        self.collected.append(node)
        return {"hash": self.digest(node).hex(), "nodes": node.dag_size,
                "support": sorted(node.support, key=manager.level_of_var)}

    def bits(self, mapping):
        """A bit-to-function map in the order of Python's string comparison of the bit names."""
        return [[name, self.bdd(mapping[name])] for name in sorted(mapping)]

    def value(self, value):
        if isinstance(value, cudd.Function):
            return {"bdd": self.bdd(value)}
        if isinstance(value, engine.Members):
            return {"members": [[repr(k), self.bdd(v)] for k, v in value.items()],
                    "enumeration": value.enumeration.name}
        if isinstance(value, engine.Atom):
            return {"atom": [[repr(k), self.bdd(v)] for k, v in value.items()]}
        if isinstance(value, engine.Function):
            return {"function": [[repr(k), self.value(v)] for k, v in value.items()]}
        if isinstance(value, engine.FunctionSpace):
            return {"function_space": [self.value(value.domain), self.value(value.codomain)]}
        if isinstance(value, engine.PowerSet):
            return {"powerset": self.value(value.domain)}
        if isinstance(value, engine.Sequence):
            return {"sequence": [{"atom": [[repr(k), self.bdd(v)] for k, v in value.length.items()]},
                                 [self.value(slot) for slot in value.slots]]}
        if isinstance(value, engine.SeqSpace):
            return {"seq_space": [value.capacity, self.value(value.element)]}
        if isinstance(value, engine.RecordSpace):
            return {"record_space": [[repr(k), self.value(v)] for k, v in value.fields]}
        if isinstance(value, property_proof.IntegerUpdate):
            return {"integer_update": [value.relative, value.value]}
        return {"python": repr(value)}

    def nodes(self, node):
        """The diagram as a node list: 1 is TRUE, a negative reference is a complemented edge."""
        manager = node.bdd
        ids = {manager.true: 1}
        rows = []

        def reference(edge):
            regular = ~edge if edge.negated else edge
            return -ids[regular] if edge.negated else ids[regular]

        stack = [~node if node.negated else node]
        while stack:
            current = stack[-1]
            if current in ids:
                stack.pop()
                continue
            low, high = current.low, current.high
            missing = [child for child in (~low if low.negated else low, high) if child not in ids]
            if missing:
                stack.extend(reversed(missing))
                continue
            rows.append([current.var, reference(low), reference(high)])
            ids[current] = len(rows) + 1
            stack.pop()
        return {"hash": self.digest(node).hex(), "nodes": rows, "root": reference(node)}

    def emit(self, stage, index=None, note=None, **fields):
        event = {"seq": self.seq, "stage": stage}
        if index is not None:
            event["index"] = index
        event.update(self.ctx)
        event.update(fields)
        if note:
            event["note"] = note
        self.out.write(json.dumps(event) + "\n")
        self.out.flush()
        if self.seq == self.dump_seq:
            folder = Path(self.dump_dir)
            folder.mkdir(parents=True, exist_ok=True)
            for number, node in enumerate(self.collected):
                (folder / f"{number}.json").write_text(json.dumps(self.nodes(node)) + "\n")
        self.collected.clear()
        self.seq += 1

    # Session framing.

    def export(self):
        """Serve the next revision's document in place of the exporter."""
        if self.refining:
            self.ctx.update(revision=self.refine_revision, trial=0)
        else:
            self.ctx.update(revision=self.exports, attempt=0, trial=0)
        self.exports += 1
        self.announce(self.first_kind)
        self.certified = 0
        raw = (self.folder / self.request["revisions"][self.ctx["revision"]]["document"]).read_bytes()
        self.emit("input", sha256=hashlib.sha256(raw).hexdigest(), bytes=len(raw),
                  options=self.request.get("options", {}))
        self.stage = "constants"
        text = raw.decode()
        if self.mutation == "swap-next":
            text = swap_next(text)
        return SimpleNamespace(returncode=0, stdout=text, stderr="")

    def helper(self, command, label, memory_limited, **options):
        if command[0] == EXPORTER:
            return self.export()
        if "validate-trace" in command:
            if self.dive:
                return worker_process.run_helper(command, label, memory_limited, **options)
            return SimpleNamespace(returncode=0, stdout='{"result": "valid"}', stderr="")
        raise RuntimeError(f"probe: unexpected helper {command[:2]}")

    def failed(self, error):
        """Remember where an attempt stopped. The next bind or printed row says what became of it."""
        if getattr(error, "probe_seen", False):
            return
        error.probe_seen = True
        cause, members = "refusal", None
        if isinstance(error, engine.Grow):
            cause, members = "grow", [repr(item) for item in sorted(error.args[0], key=repr)]
        elif isinstance(error, engine.ChangedRelation):
            cause = "changed-relation"
        elif isinstance(error, engine.NeedsValuePermutation):
            cause = "value-permutation"
        reason = str(error)
        if isinstance(error, engine.Unsupported) or type(error) is ValueError or isinstance(
                error, (worker_process.Stopped, engine.Grow, engine.ChangedRelation)):
            pass
        elif not isinstance(error, (ValueError, KeyError, IndexError, TypeError, OSError, RecursionError, MemoryError)):
            reason = f"{type(error).__name__}: {error}"
        self.pending = {"at": self.stage, "class": classify(error), "cause": cause, "reason": reason,
                        "members": members}

    def announce(self, kind):
        """Say what became of a stopped attempt, in the envelope of the attempt that follows it."""
        pending, self.pending = self.pending, None
        self.ctx["kind"] = kind
        if pending is not None and pending["cause"] == "grow":
            self.emit("grow", at=pending["at"], members=pending["members"])
        elif pending is not None:
            cause = pending["cause"]
            if cause == "refusal":
                cause = {"whole": "whole-values", "path": "layout-choice"}.get(kind, "restart")
            self.emit("retry", cause=cause, at=pending["at"], reason=pending["reason"],
                      **{"class": pending["class"]})
        return pending is not None

    def begin_bind(self, kind, inferred=None):
        if kind in ("property", "path"):
            self.ctx["trial"] = 0 if inferred is None else self.ctx["trial"] + 1
        stopped = "layer"
        if kind == "path" and inferred is not None:
            # The last path trial stopped at a source outside its layout, in
            # its layers or in its induction step; the next one binds over the
            # layout grown by its escapes.
            if self.pending is not None:
                stopped = self.pending["at"]
            self.pending = None
            escaped = getattr(self.path_model, "escapes", {})
            self.escapes = [[name, sorted(map(repr, keys))] for name, keys in escaped.items()]
        if not self.announce(kind) and kind in ("property", "path") and inferred is not None:
            at = stopped if kind == "path" else self.stage
            self.emit("retry", cause="layout-growth", at=at, escapes=self.escapes)
        self.stage = "constants"

    def refuse(self, verdict, reason, row=None):
        pending, self.pending = self.pending, None
        at = pending["at"] if pending else self.stage
        kind = pending["class"] if pending else "named"
        note = None
        marker = "; symbolic source valuation "
        if self.ctx["kind"] == "induction" and marker in reason:
            # The valuation is whichever state the BDD package picks.
            note, reason = {"reason": reason}, reason.split(marker)[0]
        extra = {key: value for key, value in (row or {}).items() if key not in ("verdict", "reason")}
        self.emit("refusal", note=note, at=at, verdict=verdict, reason=reason,
                  **{"class": kind}, **({"row": extra} if extra else {}))

    def row(self, row):
        """A row the engine printed."""
        if isinstance(row, dict) and row.get("verdict") in ("unsupported", "error", "stopped"):
            self.refuse(row["verdict"], row.get("reason", ""), row)
            return
        self.pending = None
        trace = row.pop("trace", None) if isinstance(row, dict) else None
        self.stage = "result"
        self.emit("result", row=row)
        for index, state in enumerate(trace["states"] if trace else ()):
            self.emit("trace", index, values=state["values"])

    def printed(self, *values, **_options):
        text = values[0]
        if threading.current_thread() is not self.main_thread:
            self.child.replies.put(text + "\n")
        else:
            row = json.loads(text)
            if isinstance(row, dict):
                # The profile is the checker's envelope (dive-api adds it);
                # the engine rows the Rust probe sees carry none.
                row.pop("profile", None)
            self.row(row)

    def layers(self, layers):
        reached = None
        for depth, layer in enumerate(layers):
            reached = layer if reached is None else reached | layer
            self.emit("layer", depth, frontier=self.bdd(layer), reached=self.bdd(reached))

    def variables(self, model, roles=()):
        slots = {name: [role, slot] for role, names in enumerate(roles) for slot, name in enumerate(names)}
        for index, name in enumerate(model.variables):
            self.emit("variables", index, name=name, level=model.b.level_of_var(name),
                      next_level=model.b.level_of_var(name + "_next"), group=model.groups[name],
                      role=slots.get(name))

    def relations(self, parts):
        return [{"relation": self.bdd(relation), "quantify": list(old),
                 "rename": [[primed, name] for primed, name in rename.items()]}
                for relation, old, rename in parts]

    def bound(self, model):
        """The merged action list and its image relations, once a bit-level model is complete."""
        self.stage = "effects"
        for index, (guard, update) in enumerate(model.action_effects):
            self.emit("effects", index, guard=self.bdd(guard), update=self.bits(dict(update)))
        if self.ctx["kind"] == "property":
            self.escapes = [[name, sorted(map(repr, keys))] for name, keys in model.escapes.items()]
        if self.ctx["kind"] != "induction":
            self.stage = "partitions"
            for index, (update, parts) in enumerate(model.effect_parts.items()):
                users = [i for i, (_, other) in enumerate(model.action_effects) if other == update]
                self.emit("partitions", index, effects=users, parts=self.relations(parts))
        if self.ctx["kind"] == "permuted":
            for index, (perm, rename) in enumerate(model.permutations.items()):
                self.emit("permutations", index, permutation=list(perm), rename=self.bits(rename))
        self.stage = {"property": "support", "induction": "result"}.get(self.ctx["kind"], "layer")


S = None


def swap_next(text):
    """Planted mutation: exchange the first two disjuncts of Next."""
    doc = json.loads(text)
    exprs, defs = doc["ir"]["exprs"], doc["ir"]["defs"]
    index = doc["next"]
    while True:
        tag, data = engine.unpack(exprs[index]["expr"])
        if tag == "Def":
            index = defs[data]["body"]
        elif tag == "Junction" and data["kind"] == "Or" and len(data["items"]) > 1:
            data["items"][0], data["items"][1] = data["items"][1], data["items"][0]
            return json.dumps(doc)
        else:
            raise SystemExit("probe: swap-next needs a Next that is a disjunction")


class Probed:
    """Checkpoints of SourceModel.__init__ and its searches, for every bit-level model class."""

    probe_kind = "source"

    def __init__(self, *args, **kwargs):
        inferred = None
        if self.probe_kind == "property" and len(args) > 4:
            inferred = args[4]
        elif self.probe_kind == "path" and len(args) > 3:
            inferred = args[3]
        S.begin_bind(self.probe_kind, inferred)
        if self.probe_kind == "path":
            S.path_model = self  # its escapes open the next trial
        self.p_binding = True
        self.p_depth = 0
        self.p_assumed = 0
        self.p_constants = False
        self.p_spec = False
        self.p_witnesses = 0
        self.p_path = []
        self.p_binders = []
        self.p_layers = None
        self.eval = self.p_eval
        try:
            super().__init__(*args, **kwargs)
        except BaseException as error:
            S.failed(error)
            raise
        finally:
            self.p_binding = False
            self.__dict__.pop("eval", None)
            self.__dict__.pop("conjunction", None)
        S.bound(self)

    def p_flush_constants(self):
        if not self.p_constants:
            self.p_constants = True
            S.emit("constants", constants=[S.value(v) for v in self.constants],
                   overrides=[[index, S.value(v)] for index, v in self.overrides.items()])

    def p_eval(self, i, env, assigned):
        """Installed on the instance while assumptions are evaluated."""
        if self.p_depth:
            return type(self).eval(self, i, env, assigned)
        self.p_flush_constants()
        S.stage = "assume"
        self.p_depth += 1
        try:
            result = type(self).eval(self, i, env, assigned)
        finally:
            self.p_depth -= 1
        S.emit("assume", self.p_assumed, name=self.doc["assumptions"][self.p_assumed][0], value=S.value(result))
        self.p_assumed += 1
        return result

    def p_leave_assumptions(self):
        self.p_flush_constants()
        self.__dict__.pop("eval", None)

    def check_specification(self, name):
        self.p_leave_assumptions()
        S.stage = "spec"
        super().check_specification(name)
        self.p_spec = True
        S.emit("spec", name=name)

    def layout_types(self, name):
        self.p_leave_assumptions()
        if not self.p_spec:
            self.p_spec = True
            S.emit("spec", name=None)
        S.stage = "layout.types"
        return super().layout_types(name)

    def allocate(self, types, group_atoms, order_by_path, table_order, state_bit_limit):
        S.emit("layout.types", types=[[name, S.value(bound)] for name, bound in types.items()],
               atoms=[repr(atom) for atom in group_atoms],
               whole_domains=[[[repr(k) for k in path], S.value(domain)]
                              for path, domain in self.whole_domains.items()])
        S.stage = "layout.leaves"
        keys = {}

        def spy(items, *, key=None, reverse=False):
            # The leaf order is the engine's own sort key, read as it is used.
            if getattr(key, "__name__", "") != "sort_key":
                return builtins.sorted(items, key=key, reverse=reverse)

            def recording(leaf):
                keys[leaf[0]] = key(leaf)
                return keys[leaf[0]]

            return builtins.sorted(items, key=recording)

        engine.sorted = spy
        try:
            super().allocate(types, group_atoms, order_by_path, table_order, state_bit_limit)
        finally:
            del engine.sorted
        roles = {name: role for role, names in enumerate(self.roles) for name in names}
        for index, (path, (fields, choices)) in enumerate(self.layout.items()):
            bits = [field.var for field in fields]
            S.emit("layout.leaves", index, path=[repr(k) for k in path], bits=bits,
                   choices=None if choices is None else [repr(c) for c in choices],
                   group=self.groups[bits[0]], role=roles.get(bits[0], -1), note={"sort_key": plain(keys[path])})
        S.stage = "variables"
        S.variables(self, self.roles)
        S.stage = "init"

    def build_initial(self, expr):
        S.stage = "init"
        super().build_initial(expr)
        S.emit("init", initial=S.bdd(self.initial), generated=self.initial_generated,
               missing=sorted(repr(item) for item in self.initial_missing))
        S.stage = "constraint"
        self.conjunction = self.p_conjunction

    def p_conjunction(self, terms):
        """Installed on the instance until the configured constraint has been conjoined."""
        if self.p_depth:
            return type(self).conjunction(self, terms)
        self.p_depth += 1
        try:
            result = type(self).conjunction(self, terms)
        finally:
            self.p_depth -= 1
        del self.__dict__["conjunction"]
        S.emit("constraint", constraint=S.bdd(result))
        S.stage = "property"
        return result

    def branches(self, i, env, init, guard, assigned, *, action_conjunct=False):
        walk = super().branches(i, env, init, guard, assigned, action_conjunct=action_conjunct)
        if not self.p_binding:
            return walk
        return self.p_walk(walk, i, not init and S.stage == "property")

    def p_walk(self, walk, i, top):
        if top:
            for index, (name, predicate) in enumerate(self.properties):
                S.emit("property", index, name=name, predicate=S.bdd(predicate))
            S.stage = "witness"
        self.p_path.append(i)
        try:
            yield from walk
        finally:
            self.p_path.pop()
        if top:
            S.stage = "effects"

    def bindings(self, q, env, assigned, *, multiple=False, known_domains=None):
        found = super().bindings(q, env, assigned, multiple=multiple, known_domains=known_domains)
        if not self.p_binding or S.stage != "witness":
            return found
        return self.p_bindings(found)

    def p_bindings(self, found):
        for item in found:
            self.p_binders.append(item[0])
            try:
                yield item
            finally:
                self.p_binders.pop()

    def encode(self, assigned, guard=None):
        bits = super().encode(assigned, guard)
        if self.p_binding and guard is not None and S.stage == "witness":
            change = {name: value for name, value in bits.items() if value != self.b.var(name)}
            names = []
            for i in self.p_path:
                tag, data = self.node(i)
                if tag == "Def":
                    names.append(self.ir["defs"][data]["name"])
                elif tag == "Apply" and "Def" in data["callee"]:
                    names.append(self.ir["defs"][data["callee"]["Def"]]["name"])
            S.emit("witness", self.p_witnesses, guard=S.bdd(guard), assigned=list(assigned),
                   change=S.bits(change),
                   note={"exprs": list(self.p_path), "operators": names,
                         "binders": [repr(key) for key in self.p_binders]})
            self.p_witnesses += 1
        return bits

    def check(self, previous=None, collect_cycles=False):
        S.stage = "layer"
        self.p_layers = None
        try:
            row, trace = super().check(previous, collect_cycles)
        except BaseException as error:
            S.failed(error)
            raise
        layers = self.p_layers
        if layers is None:
            layers = self.complete[1] if self.complete is not None else []
        S.layers(layers)
        S.stage = "result"
        return row, trace

    def recheck_refined(self, previous, keep_layers=False):
        S.stage = "layer"
        try:
            result = super().recheck_refined(previous, keep_layers)
        except BaseException as error:
            S.failed(error)
            raise
        if getattr(self, "refined_result", None) is not None:
            reached, depth, _, _ = self.refined_result
            S.emit("closure", reached=S.bdd(reached), depth=depth)
        S.stage = "result"
        return result

    def failure(self, layers, target, ending, reused):
        self.p_layers = list(layers)
        return super().failure(layers, target, ending, reused)

    def witness(self, layers, target, ending):
        if S.sweeping is not None:
            S.sweep_layers = list(layers)
        return super().witness(layers, target, ending)

    def violations(self, states):
        found = super().violations(states)
        if S.sweeping is None or S.sweeping["violated"]:
            return found
        S.emit("sweep", S.sweeping["count"], reached=S.bdd(states))
        S.sweeping["count"] += 1
        return self.p_watch(found)

    @staticmethod
    def p_watch(found):
        for item in found:
            S.sweeping["violated"] = True
            yield item


class ProbedSource(Probed, engine.SourceModel):
    probe_kind = "source"


class ProbedPermuted(Probed, engine.PermutedModel):
    probe_kind = "permuted"


class ProbedProperty(Probed, property_proof.PropertyModel):
    probe_kind = "property"


class ProbedInduction(Probed, check_named_induction.InductionModel):
    probe_kind = "induction"


class ProbedPath(Probed, bounded_path.PathModel):
    probe_kind = "path"


class ProbedWhole(finite_values.FiniteValueModel):
    def __init__(self, document, layout_expr):
        S.begin_bind("whole")
        S.stage = "whole.alphabets"
        self.p_updates = []
        self.p_layers = None
        try:
            super().__init__(document, layout_expr)
        except BaseException as error:
            S.failed(error)
            raise
        for position, index in enumerate(sorted(self.domains)):
            S.emit("whole.alphabets", position, variable=self.names[index],
                   bits=[bit.var for bit in self.bits[index]],
                   values=[plain(finite_values.order(value)) for value in self.domains[index]])
        S.stage = "variables"
        S.variables(self)
        S.stage = "init"

    def recheck_invariants(self, document, layout_expr):
        # A kept whole-value closure may answer the next revision without a new model.
        S.begin_bind("whole")
        S.stage = "whole.checks"
        return super().recheck_invariants(document, layout_expr)

    def initial_states(self, fixed):
        result = super().initial_states(fixed)
        if S.stage == "init":
            S.emit("init", initial=S.bdd(result))
            S.stage = "effects"
        return result

    def partitions(self, updates, single_partition):
        self.p_updates.append(dict(updates))
        return super().partitions(updates, single_partition)

    def successor_obligations(self):
        self.p_updates = []
        actions, checks = super().successor_obligations()
        if S.stage == "effects":
            for index, ((guard, _), update) in enumerate(zip(actions, self.p_updates, strict=True)):
                S.emit("effects", index, guard=S.bdd(guard), update=S.bits(update))
            S.stage = "partitions"
            for index, (_, parts) in enumerate(actions):
                S.emit("partitions", index, effects=[index], parts=S.relations(parts))
            S.emit("whole.checks", checks=[[name, S.bdd(test)] for name, test in checks])
            S.stage = "layer"
        return actions, checks

    def state_count(self, root):
        # check_values keeps its layers in a local list; read it from the caller's frame.
        frame = sys._getframe(1)
        if frame.f_code.co_name == "check_values" and "layers" in frame.f_locals:
            self.p_layers = frame.f_locals["layers"]
        return super().state_count(root)

    def witness(self, layers, target, ending):
        self.p_layers = list(layers)
        return super().witness(layers, target, ending)

    def check(self, previous, *, retain=False):
        self.p_layers = None
        try:
            row, trace = super().check(previous, retain=retain)
        except BaseException as error:
            S.failed(error)
            raise
        S.layers(self.p_layers or [])
        S.stage = "result"
        return row, trace


class Child:
    """The refinement worker process, run as a thread so that its model reports to this stream."""

    def __init__(self, command, **_options):
        self.requests = queue.Queue()
        self.replies = queue.Queue()
        self.status = None
        self.stdin = SimpleNamespace(write=self.requests.put, flush=lambda: None,
                                     close=lambda: self.requests.put(None))
        self.stdout = SimpleNamespace(readline=self.replies.get, close=lambda: None)
        self.thread = threading.Thread(target=self.main, args=(command[-1],))
        self.thread.start()

    def __iter__(self):
        while (line := self.requests.get()) is not None:
            yield line

    def main(self, options):
        S.child = self
        sys.argv = ["engine.py", options]
        sys.stdin = self
        try:
            status = engine.main()
        except BaseException:  # the engine's own handler lets only interpreter exits through
            status = 3
        self.status = 11 if status == 1 else status
        self.replies.put("")

    def wait(self):
        self.thread.join()
        gc.enable()
        return self.status


def install():
    """Route every driver through the probed classes and this process's stream."""
    engine.SourceModel = ProbedSource
    engine.PermutedModel = ProbedPermuted
    property_proof.PropertyModel = ProbedProperty
    check_named_induction.InductionModel = ProbedInduction
    bounded_path.PathModel = ProbedPath
    finite_values.FiniteValueModel = ProbedWhole
    for module in (engine, property_proof, bounded_path):
        module.run_helper = S.helper
        module.print = S.printed

    run = engine.run

    def probed_run(args):
        try:
            return run(args)
        except BaseException as error:
            S.failed(error)
            raise

    engine.run = probed_run

    # Set-domain refinement: one request is one attempt of the current revision.
    engine.subprocess = SimpleNamespace(Popen=Child, PIPE=None)
    refine_one, request = engine.refine_one, engine.RefinementWorker.request

    def probed_refine_one(*args):
        S.refine_revision += 1
        S.requests = 0
        return refine_one(*args)

    def probed_request(self, module, config, learned):
        S.ctx["attempt"] = S.requests
        S.requests += 1
        return request(self, module, config, learned)

    engine.refine_one = probed_refine_one
    engine.RefinementWorker.request = probed_request

    # Property proof: support, each induction check and each closure sweep.
    support, certify, closure = property_proof.support, property_proof.certify, property_proof.closure

    def probed_support(model):
        relevant = support(model)
        S.emit("support", bits=sorted(relevant, key=model.b.level_of_var))
        S.stage = "certify"
        return relevant

    def probed_certify(model, states, checked):
        failed, actions = certify(model, states, checked)
        S.emit("certify", S.certified, candidate=S.bdd(states), checked=len(checked), failed=failed,
               obligations=None if actions is None else len(actions))
        S.certified += 1
        return failed, actions

    def probed_closure(model, relevant):
        S.sweeping = {"count": 0, "violated": False}
        S.sweep_layers = []
        S.stage = "sweep"
        try:
            states, trace, rounds = closure(model, relevant)
        except BaseException as error:
            S.failed(error)
            raise
        finally:
            S.sweeping = None
        if trace is not None:
            S.layers(S.sweep_layers)
        S.stage = "result"
        return states, trace, rounds

    bind_property = property_proof.bind_property

    def probed_bind_property(*args):
        try:
            return bind_property(*args)
        except BaseException as error:
            if not getattr(error, "probe_seen", False):
                # The trial loop gave up on the escapes of its last layout.
                S.failed(error)
            raise

    property_proof.bind_property = probed_bind_property
    property_proof.support = probed_support
    property_proof.certify = probed_certify
    property_proof.closure = probed_closure

    # Symbolic path: the exact-depth layers and the induction chain.
    solve, image, induction_step = bounded_path.solve, bounded_path.image, bounded_path.induction_step

    def probed_image(model, layer):
        result = image(model, layer)
        S.path_depth += 1
        solving = S.path_mode == "solve"
        S.emit("layer" if solving else "induction", S.path_depth - (not solving), frontier=S.bdd(result))
        return result

    def probed_solve(model, bounds, induction):
        S.path_mode, S.path_depth = "solve", 0
        S.stage = "layer"
        S.emit("layer", 0, frontier=S.bdd(model.initial))
        try:
            answer = solve(model, bounds, induction)
        except BaseException as error:
            # A trial that stops stays at the stage it stopped in, so that the
            # growth retry and a refusal ending the trial loop name it.
            S.failed(error)
            raise
        S.stage = "result"
        return answer

    def probed_induction_step(model, length):
        S.path_mode, S.path_depth = "induction", 0
        S.stage = "induction"
        return induction_step(model, length)

    bounded_path.solve = probed_solve
    bounded_path.image = probed_image
    bounded_path.induction_step = probed_induction_step


def run_engine(request, options, mutation):
    """engine.py's entry point with check.py's argument defaults: search, recheck, refinement, property proof."""
    first, *later = request["revisions"]
    prop = options.get("property")
    args = dict(
        module=first["module"], config=first["config"],
        type_invariant=options.get("type_invariant", None if prop else "TypeInvariant"),
        exporter=EXPORTER, dive=S.dive or "probe:dive",
        order_by_path=options.get("order_by_path", False) or mutation == "order-by-path",
        single_partition=options.get("single_partition", False) or mutation == "single-partition",
        refine_domains=options.get("refine_domains", False),
        prove_inductive=options.get("prove_inductive", False),
        write_predicate=None, verify_predicate=None, property_proof=prop, trace=None,
        recheck=[[revision["module"], revision["config"]] for revision in later],
        time_limit=None, max_memory=None, workers=1,
    )
    S.refining = args["refine_domains"]
    stdin = sys.stdin
    sys.argv = ["engine.py", json.dumps(args)]
    try:
        return engine.main()
    finally:
        sys.stdin = stdin


def run_path(request, options):
    first = request["revisions"][0]
    raw = S.export().stdout
    args = argparse.Namespace(
        module=first["module"], config=first["config"], type_invariant=options.get("type_invariant"),
        path_bound=options["path_bound"], k_induction=options.get("k_induction"),
        verify_path_receipt=None, write_path_receipt=None, dive=S.dive or "probe:dive", exporter=EXPORTER,
        trace=None, max_memory=None,
    )
    manager = cudd.BDD(memory_estimate=512 << 20)
    try:
        # The receipt binding names files the probe does not read.
        status = bounded_path.check(args, raw, manager, options.get("source_sha256", []),
                                    options.get("exporter_sha256", ""))
    except (MemoryError, worker_process.Stopped) as error:
        S.failed(error)
        S.refuse("stopped", str(error) or "memory exhausted")
        return 4
    except (engine.Unsupported, OSError, ValueError, KeyError, IndexError, TypeError, RecursionError) as error:
        S.failed(error)
        S.refuse("unsupported", str(error))
        return 2
    finally:
        gc.collect()
    return 1 if status == 11 else status


def run_induction(request, options):
    document = json.loads(S.export().stdout)
    manager = cudd.BDD(memory_estimate=512 << 20)
    try:
        result, _ = check_named_induction.verify(
            document, options["layout"], options["candidate"], options["property"], manager)
    except (engine.Unsupported, OSError, ValueError, MemoryError) as error:
        S.failed(error)
        S.refuse("inconclusive", str(error))
        return 2
    finally:
        gc.collect()
    S.row({"result": "proved", **result})
    return 0


def main():
    global S
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("request", type=Path)
    parser.add_argument("--dive", help="validate witnesses with this dive instead of accepting them")
    parser.add_argument("--mutate", choices=MUTATIONS, help="plant a difference (harness self-test)")
    parser.add_argument("--dump-seq", type=int, help="write the diagrams of this event as node lists")
    parser.add_argument("--dump-dir", type=Path)
    args = parser.parse_args()
    request = json.loads(args.request.read_text())
    options = request.get("options", {})
    # The checkpoints add frames to the engine's recursion; keep its depth available.
    sys.setrecursionlimit(2 * sys.getrecursionlimit())
    threading.stack_size(256 << 20)
    S = Stream(request, args.request.resolve().parent, sys.stdout, args.dive, args.mutate, args.dump_seq, args.dump_dir)
    install()
    kind = request["kind"]
    if kind == "path":
        status = run_path(request, options)
    elif kind == "induction":
        status = run_induction(request, options)
    else:
        status = run_engine(request, options, args.mutate)
    S.emit("end", exit=status)
    return 0


if __name__ == "__main__":
    sys.exit(main())
