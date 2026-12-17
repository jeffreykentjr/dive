#!/usr/bin/env python3
"""Compile Dive's bound safety IR to CUDD using finite types declared in the source."""

import argparse
from collections import Counter
from contextlib import suppress
from dataclasses import dataclass
from enum import Enum, auto
from functools import cached_property
import gc
import itertools
import json
import math
import operator
from pathlib import Path
import subprocess
import sys
import tempfile
import time

try:
    from dd import cudd
except ImportError:
    print(json.dumps(dict(verdict="unsupported", reason="install dd==0.6.0 with its CUDD extension")))
    sys.exit(2)
from finite_relation import FiniteRelation
from worker_process import Stopped, limit_memory, profiled, replay_options, run_helper
import induction


class Unsupported(ValueError):
    """The finite fragment or this layout cannot represent the program."""


class Grow(Exception):
    """The current finite coordinate system is missing reachable set members."""


class ChangedRelation(Exception):
    """Rebind the edited model in a fresh manager using its surviving coordinates."""


# The env key of the slots (and "@") bound outside `e'` to a value of the
# current state; `e'` refuses to read them with STALE_PRIME.
STALE = "prime-stale"
STALE_PRIME = "prime of an operator argument or LET value bound outside it"


# The env key of the frame a LET operator's or LAMBDA's frame is enclosed by:
# the frame it was created in, whose names (up > 0) its body reads.
PARENT = "parent-frame"

# The env keys of the number of the update that bound "@", and of the mark on
# the frame of a LET operator or LAMBDA applied under another update than the
# one it was written in: TLC reads @ in such a body as the caller's, where
# TLA+ reads the enclosing update's, so the TLC profile refuses AT_HIDDEN.
AT_UPDATE = "at-update"
AT_HIDDEN_KEY = "at-hidden"
AT_HIDDEN = "@ in a LET operator or LAMBDA applied under another EXCEPT update"


def frame_up(env, up):
    """The frame `up` frames out of env, or None past the outermost one."""
    for _ in range(up):
        env = env.get(PARENT)
        if env is None:
            return None
    return env


def frame_depth(env):
    """How many frames enclose env: the IR depth of its definition."""
    depth = 0
    while PARENT in env:
        env = env[PARENT]
        depth += 1
    return depth


def at_frame(env):
    """The frame whose @ an @ in env stands for: env inside an update, or for a
    LET operator or LAMBDA written inside one, the frame of that update.
    Refuses AT_HIDDEN through the frame of one applied under another update."""
    while env is not None:
        if "@" in env:
            return env
        require(not env.get(AT_HIDDEN_KEY), AT_HIDDEN)
        env = env.get(PARENT)
    return None


def at_update(env):
    """The number of the update whose @ an @ in env stands for in both TLA+ and
    TLC: None outside every update and past a frame where the two differ."""
    while env is not None:
        if "@" in env:
            return env[AT_UPDATE]
        if env.get(AT_HIDDEN_KEY):
            return None
        env = env.get(PARENT)
    return None


def mark_stale(env, slot, stale):
    """Record in `env` whether `slot` holds a current-state value `e'` must not read."""
    marks = env.get(STALE, frozenset())
    marks = marks | {slot} if stale else marks - {slot}
    if marks:
        env[STALE] = marks
    else:
        env.pop(STALE, None)


def require(condition, message):
    if not condition:
        raise Unsupported(message)


# Every JSON reader holds the integers up to 2**53 exactly; beyond, a value
# integer is written {"int": "<digits>"} (dive_trace::value_json).
EXACT_INTEGER = 2**53
# The default profile holds every integer of magnitude below 2**ENGINE_BITS;
# its decimal text (at most 1234 digits) stays inside int()'s 4300-digit limit.
ENGINE_BITS = 4096  # Revisit when #1588 removes this engine (#1687).


def exact_integer(value):
    """The trace value form of the integer `value`."""
    return value if abs(value) <= EXACT_INTEGER else {"int": str(value)}


def natural_divide(x, y):
    """Naturals.Divide on TLC's 32-bit integers: Java's truncating division,
    decremented only when the quotient is negative and inexact, and wrapping
    on -2**31 \\div -1."""
    quotient = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
    if quotient < 0 and quotient * y != x:
        quotient -= 1
    return -(2**31) if quotient == 2**31 else quotient


def read_integer(value):
    """The integer of a trace value form (a bare integer or {"int": digits}), or None."""
    if type(value) is int:
        return value
    if isinstance(value, dict) and set(value) == {"int"}:
        text = value["int"]
        digits = text[1:] if isinstance(text, str) and text.startswith("-") else text
        # Canonical digits only: no leading zero, and not -0.
        require(isinstance(digits, str) and digits.isascii() and digits.isdigit()
                and (digits == "0" or not digits.startswith("0")) and text != "-0", "malformed exact integer")
        # int() refuses more than 4300 digits. No profile admits such a value,
        # so it stands for one just outside every profile's range.
        if len(digits) > 4300:
            return -(2**ENGINE_BITS) if text.startswith("-") else 2**ENGINE_BITS
        return int(text)
    return None


# Atom alternatives and set membership have Boolean characteristic functions.
# Different wrappers keep function domain, set equality and scalar equality distinct.
class Atom(dict):
    pass


class Enumeration(Enum):
    # Certify the raw enumeration used by Init membership, independently of
    # the characteristic function. Reducible sets (literals and intervals)
    # also perform eager set operations with other reducible sets.
    UNPROVED = auto()
    UNIQUE = auto()
    REDUCIBLE = auto()


class Members(dict):
    def __init__(self, items=(), *, enumeration=Enumeration.UNPROVED):
        super().__init__(items)
        self.enumeration = enumeration


class Function(dict):
    pass


@dataclass
class FunctionSpace:
    domain: Members
    codomain: object


@dataclass
class PowerSet:
    domain: Members


@dataclass(eq=False)
class Sequence:
    """A sequence read from a structural layout: its length, an integer Atom,
    and the value at positions 1, 2, ..., which holds where the length reaches
    it. Every position up to the longest length has a value."""
    length: Atom
    slots: list


@dataclass
class SeqSpace:
    """The layout of a sequence field of an inferred layout: lengths up to
    capacity, each position over element. A position past the length holds
    the first element alternative, so each sequence has one encoding."""
    capacity: int
    element: Members


@dataclass
class RecordSpace:
    """`[f : S, ...]` with a field set of functions, sets or such records.

    Its members are records whose fields are not all scalars: functions on
    their field names, `("string", f)` keys in field-name order.
    """
    fields: list


def merged_keys(a, b):
    """Keys of both mappings in a defined order: those of a, then the new ones of b."""
    return [*a, *(k for k in b if k not in a)]


def unpack(expr):
    if isinstance(expr, str):
        return expr, None
    return next(iter(expr.items()))


class NeedsValuePermutation(Unsupported):
    """A scalar value or a group action cannot be represented by swapping simple indices."""


def require_index_permutation(condition, reason):
    if not condition:
        raise NeedsValuePermutation(reason)


# The most contexts one lazy LET value is read under before the reading is
# refused: a chain of definitions that each split the next one's context
# doubles them at every level.
LAZY_READINGS = 1024
LAZY_READINGS_REASON = "a LET value read under too many contexts"


class Lazy:
    """A LET value definition read at each use, under that use's context, as
    TLC reads it: its body, the scope where the LET stands, and the readings
    so far by use context, so that a chain of definitions that each use the
    one before is read once per context, not once per path."""

    def __init__(self, body, scope):
        self.body = body
        self.scope = scope
        self.memo = {}
        self.readings = 0


# The refusal of a function index live on a spare layout code.
SPARE_INDEX = "function index on a spare layout code"


class SourceModel(FiniteRelation):
    cluster_record_fields = False
    # How many times a partial operator's failing alternative was met, refused
    # or recorded (reached): let_scope reads a LET value whose eager reading
    # moves it where it is used instead.
    partials_met = 0
    # One log per Lazy reading in progress, innermost last: the partial
    # operator states recorded inside it, joined by (table, reason), which a
    # repeat of the reading replays.
    partial_logs = ()
    # An inferred layout keeps a field of sequences as its length and
    # positions (SeqSpace) under a dialect that sets this, rather than as
    # whole tuple alternatives.
    structural_sequences = False
    # While the right side of an assignment is read, its path condition: the
    # states in which Core evaluates it. None elsewhere, where every state counts.
    choose_guard = None
    # Whether a partial operator that fails while the constraints, the
    # invariants or Next are read is recorded on its states, for a check
    # against every state the route reasons about (check_partials), instead
    # of refused at once (reached). A symmetry proof, which compares the
    # relation on every legal state, says no.
    defers_partials = True
    # Which formula is being read for such a dialect: "invariants",
    # "actions" or None.
    deferring = None

    def __init__(self, doc, type_invariant, manager=None, order_by_path=False, single_partition=False,
                 learned=None, table_order="inner", state_bit_limit=512, defer_escapes=False):
        require(doc["format"] == "dive-symbolic-input-v3" and doc.get("profile") in ("tlc", "dive"),
                "incompatible bound IR exporter")
        self.doc = doc
        self.ir = doc["ir"]
        self.layout_name = None
        self.b = cudd.BDD(memory_estimate=512 << 20) if manager is None else manager
        self.b.configure(reordering=False)
        self.variables = []
        self.groups = {}
        self.layout = {}
        self.constants = [self.literal(v) for v in doc["constants"]]
        self.overrides = {int(i): self.literal(v) for i, v in doc["overrides"].items()}
        self.names = [self.ir["decls"][d]["name"] for d in self.ir["vars"]]
        require(len(set(self.names)) == len(self.names), "ambiguous state variable names")
        self.state = {}
        self.record_paths = set()
        self.reading_init = True
        self.priming = False
        self.stale_reads = 0
        self.updates = 0
        for index, (name, expr) in enumerate(doc["assumptions"], 1):
            # Only ground operators implemented by this interpreter can discharge
            # an assumption. A false or unevaluable premise never yields Holds.
            holds = self.boolean(self.eval(expr, {}, {})) == self.b.true
            require(holds, f"ASSUME {name or index} did not evaluate to TRUE")
        if doc["specification"] is not None:
            self.check_specification(doc["specification"])
        types = self.layout_types(type_invariant)
        atoms = ()
        self.symmetry = doc["symmetry"] is not None
        if self.symmetry:
            declaration = doc["symmetry"]
            atoms = tuple(declaration["atoms"])
            indices = tuple(range(len(atoms)))
            require_index_permutation(
                1 < len(atoms) <= 6
                and {indices, *map(tuple, declaration["maps"])} == set(itertools.permutations(indices)),
                "expected a full finite permutation group",
            )
        self.refining = learned is not None
        # An action's escape from the layout records its sources for a
        # checker that refuses only a reached one; symmetry proofs read the
        # effects as exact.
        self.defer_escapes = defer_escapes and not self.symmetry
        self.whole_domains = {}
        self.missing = {}
        self.initial_missing = set()
        if self.refining:
            for name, typ in list(types.items()):
                if isinstance(typ, PowerSet) and len(typ.domain) > 256:
                    require_index_permutation(not self.symmetry, "wide set-domain refinement with symmetry")
                    path = (name,)
                    self.whole_domains[path] = typ.domain
                    types[name] = PowerSet(Members(
                        (k, bit) for k, bit in typ.domain.items() if (path, k) in learned
                    ))
        self.types = types
        self.allocate(types, atoms, order_by_path, table_order, state_bit_limit)

        # TLC counts every enabled Init witness before symmetry or duplicate
        # elimination. BFS retains their union; induction checks the same union.
        self.invalid_sources = self.b.false
        self.initial = self.b.false
        self.initial_generated = 0
        self.build_initial(doc["init"])
        require(self.initial != self.b.false, "empty Init")
        if self.initial_missing:
            raise Grow(self.initial_missing)
        self.reading_init = False
        # The current states in which a constraint, an invariant or an action
        # reaches a partial operator's failing alternative, by refusal. TLC
        # reads the constraints of every state it reaches, before its
        # invariants, so theirs are recorded with the invariants', first.
        self.invariant_partials = {}
        self.action_partials = {}
        self.constraint = self.b.true
        try:
            self.deferring = "invariants" if self.defers_partials else None
            self.constraint = self.conjunction(self.boolean(self.eval(expr, {}, {})) for expr in doc["constraints"])
            self.properties = [(name, self.boolean(self.eval(expr, {}, {}))) for name, expr in doc["invariants"]]
            self.deferring = "actions" if self.defers_partials else None
            updates = []
            for index, (guard, assigns) in enumerate(self.branches(doc["next"], {}, False, self.b.true, {})):
                if self.refining and index and index % 64 == 0:
                    gc.collect()
                require(index < 100000, "transition exceeds 100000 expanded action witnesses")
                change = {n: v for n, v in self.encode(assigns, guard).items() if v != self.b.var(n)}
                if guard != self.b.false:
                    updates.append((guard, change))
        except NeedsValuePermutation:
            raise
        except Unsupported:
            # A refusal while the formulas are read names a recorded partial
            # operator that Init already meets instead: Core's evaluation error.
            self.check_partials(self.initial, self.initial & self.constraint)
            raise
        self.deferring = None
        if self.symmetry:
            self.check_equivariance(updates)
        # Disjoint witnesses with identical effect can share an image while
        # retaining exact generated multiplicity on every concrete source.
        merged = {}
        for guard, change in updates:
            group = merged.setdefault(tuple(sorted(change.items())), [])
            for i, other in enumerate(group):
                if (guard & other) == self.b.false:
                    group[i] |= guard
                    break
            else:
                group.append(guard)
        self.action_effects = [(guard, frozenset(change)) for change, guards in merged.items() for guard in guards]
        self.effects = Counter(self.action_effects)
        self.single_partition = single_partition

    def build_initial(self, expr):
        for index, (guard, assignments) in enumerate(self.branches(expr, {}, True, self.b.true, {})):
            require(index < 100000, "Init exceeds 100000 expanded witnesses")
            require(guard in (self.b.true, self.b.false), "nonconstant Init guard")
            if guard == self.b.false:
                continue
            bits = self.encode(assignments)
            require(all(v in (self.b.true, self.b.false) for v in bits.values()), "nonground Init")
            self.record_initial(self.b.cube({name: value == self.b.true for name, value in bits.items()}))

    def record_initial(self, cube):
        self.initial |= cube
        self.initial_generated += 1

    @cached_property
    def effect_parts(self):
        """Build image relations only when a search needs them."""
        updates = dict.fromkeys(update for _, update in self.effects)
        return {update: self.partitions(dict(sorted(update)), self.single_partition) for update in updates}

    @cached_property
    def actions(self):
        return [(guard, self.effect_parts[update]) for guard, update in self.action_effects]

    def check_specification(self, name):
        # The implicit stutter in [Next]_v preserves every state invariant
        # only when v contains all state variables. Bind INIT/NEXT directly
        # or admit the common two-conjunct SPECIFICATION with this property.
        # TLC resolves the name in the root module's context, which also holds
        # the definitions an unnamed INSTANCE imports under their own names.
        context = self.ir["modules"][self.ir["root"]]["context"]
        found = [s["Def"] for n, s in context if n == name and isinstance(s, dict) and "Def" in s]
        matching = [self.ir["defs"][d] for d in found[:1] if self.ir["defs"][d]["scope"] == "TopLevel"]
        require(len(matching) == 1, "ambiguous specification definition")
        # Fairness constrains infinite behaviors only: the states reachable in
        # any number of steps, and so every invariant answer, are those of
        # Init /\ [][Next]_v. Trailing fairness conjuncts are set aside.
        decided = {}  # definitions already decided, walked once

        def fairness(i, depth=0):
            tag, x = self.node(i)
            if depth > 64:
                return False
            if tag in ("Wf", "Sf"):
                return True
            if (tag == "Quant" and x["kind"] == "Forall") or tag == "Label":
                return fairness(x["body"], depth + 1)
            if tag == "Junction" and x["kind"] == "And":
                return all(fairness(item, depth + 1) for item in x["items"])
            callee = x if tag == "Def" else x["callee"].get("Def") if tag == "Apply" and isinstance(x["callee"], dict) else None
            if callee is None:
                return False
            if callee not in decided:
                d = self.ir["defs"][callee]
                decided[callee] = not d["std"] and fairness(d["body"], depth + 1)
            return decided[callee]

        def always_conjunct(i, depth=0):
            tag, x = self.node(i)
            if tag != "Junction" or x["kind"] != "And":
                return None
            items = x["items"]
            while len(items) > 2 and fairness(items[-1]):
                items = items[:-1]
            if len(items) != 2:
                return None
            if depth < 64 and fairness(items[1]):
                found = always_conjunct(items[0], depth + 1)
                return items[1] if found is None else found
            return items[1]

        always = always_conjunct(matching[0]["body"])
        require(always is not None, "expected Init and a stuttering Next action")
        tag, always = self.node(always)
        require(tag == "Always", "expected always-action specification")
        tag, box = self.node(always)
        require(tag == "StepBox" and box["action"] == self.doc["next"], "unsupported stuttering action")

        def variables(i):
            tag, x = self.node(i)
            if tag == "Tuple":
                return {v for child in x for v in variables(child)}
            if tag == "Def" and x not in self.overrides:
                body, _ = self.call(tag, x, {}, {})
                return variables(body)
            require(tag == "Var" and not x["primed"], "unsupported stuttering subscript")
            return {x["var"]}

        require(variables(box["sub"]) == set(range(len(self.names))), "stuttering subscript omits variables")

    def layout_expression(self, name):
        decls = [expr for prop, expr in self.doc["invariants"] if prop == name]
        require(len(decls) == 1, "expected a configured finite layout invariant named " + name)
        return decls[0]

    def layout_types(self, name):
        """The layout of the invariant `name`; without one, of TypeInvariant when it is configured,
        else of the first configured invariant whose bounds read (#1820)."""
        if name is None and any(prop == "TypeInvariant" for prop, _ in self.doc["invariants"]):
            name = "TypeInvariant"
        if name is not None:
            return self.infer_types(self.layout_expression(name))
        for prop, expr in self.doc["invariants"]:
            try:
                types = self.infer_types(expr)
            except (Unsupported, ValueError, KeyError, IndexError, TypeError, RecursionError):
                continue
            self.layout_name = prop
            return types
        raise Unsupported("expected a configured finite layout invariant named TypeInvariant")

    def infer_types(self, role):
        """Read finite bounds from a conjunction of state-variable type declarations."""
        found = {}

        def visit(expr):
            tag, x = self.node(expr)
            if tag == "Def":
                body, env = self.call(tag, x, {}, {})
                require(not env, "parameterized layout")
                visit(body)
            elif tag == "Junction" and x["kind"] == "And":
                for item in x["items"]:
                    visit(item)
            else:
                require(
                    tag == "Builtin" and x["op"] in ("In", "Subseteq"), "expected a finite type declaration"
                )
                lhs, rhs = x["args"]
                tag, var = self.node(lhs)
                require(tag == "Var" and not var["primed"], "expected a state variable in layout")
                name = self.names[var["var"]]
                require(name not in found, "duplicate type declaration " + name)
                bound = self.bound_over(rhs, found)
                found[name] = PowerSet(bound) if x["op"] == "Subseteq" else bound

        visit(role)
        return self.complete_layout(found)

    def bound_over(self, rhs, found):
        """A layout bound, joined over the earlier bounds of the variables it reads (#1638)."""
        reads = []
        while True:
            try:
                return self.dependent_bound(rhs, found, reads) if reads else self.eval(rhs, {}, {})
            except Unsupported as error:
                prefix = "unbound state read in Init or layout: "
                reason = str(error)
                if not reason.startswith(prefix):
                    raise
                name = reason[len(prefix):]
                if name not in found or name in reads:
                    raise
                reads.append(name)

    def dependent_bound(self, rhs, found, reads):
        domains = []
        for name in reads:
            try:
                domains.append(self.static_set(found[name]))
            except Unsupported:
                raise Unsupported("layout bound reads " + name + " outside a constant set of scalars") from None
        require(math.prod(map(len, domains)) <= 100000, "layout bound reads more than 100000 states")
        joined = None
        for keys in itertools.product(*domains):
            value = self.ground_bound(self.eval(rhs, {}, {name: self.atom(k) for name, k in zip(reads, keys)}))
            joined = value if joined is None else self.join_layout(joined, value)
        return Members() if joined is None else joined

    def ground_bound(self, value):
        if isinstance(value, Members):
            items = []
            for k, present in value.items():
                if present == self.b.true:
                    items.append((k, present))
                else:
                    require(present == self.b.false, "state-dependent layout bound with a nonconstant member")
            return Members(items)
        if isinstance(value, FunctionSpace):
            return FunctionSpace(self.ground_bound(value.domain), self.ground_bound(value.codomain))
        if isinstance(value, PowerSet):
            return PowerSet(self.ground_bound(value.domain))
        raise Unsupported("state-dependent layout bound of an unsupported kind")

    def sequence_space(self, domain):
        # Every alternative a sequence and the elements of one kind: lengths
        # up to the longest, each position over the elements in first-seen
        # order. None otherwise, and for no alternatives.
        if not domain:
            return None
        capacity, element = 0, Members()
        for key in domain:
            if not (isinstance(key, tuple) and key[0] == "tuple"):
                return None
            capacity = max(capacity, len(key[1]))
            for item in key[1]:
                element.setdefault(item, next(iter(domain.values())))
        try:
            self.comparable(element)
        except Unsupported:
            return None
        return SeqSpace(capacity, element)

    def as_space(self, value):
        if isinstance(value, SeqSpace):
            return value.capacity, value.element
        if isinstance(value, Members) and not value:
            return 0, Members()
        if isinstance(value, Members):
            space = self.sequence_space(value)
            return (space.capacity, space.element) if space is not None else None
        return None

    def join_layout(self, left, right):
        # One join for every model, as Rust has one `property::infer::join_layout`
        # that the declared layout uses too.
        if isinstance(left, SeqSpace) or isinstance(right, SeqSpace):
            a, b = self.as_space(left), self.as_space(right)
            require(a is not None and b is not None, "inconsistent shapes in inferred layout")
            element = self.join_layout(a[1], b[1])
            try:
                self.comparable(element)
            except Unsupported:
                raise Unsupported("inconsistent shapes in inferred layout") from None
            return SeqSpace(max(a[0], b[0]), element)
        require(type(left) is type(right), "inconsistent shapes in inferred layout")
        if isinstance(left, RecordSpace):
            require([k for k, _ in left.fields] == [k for k, _ in right.fields],
                    "changing record fields in inferred layout")
            return RecordSpace([(k, self.join_layout(a, b)) for (k, a), (_, b) in zip(left.fields, right.fields)])
        if isinstance(left, FunctionSpace):
            require(left.domain == right.domain, "changing function domain in inferred layout")
            return FunctionSpace(left.domain, self.join_layout(left.codomain, right.codomain))
        if isinstance(left, PowerSet):
            return PowerSet(self.join_layout(left.domain, right.domain))
        return Members(left | right)

    def complete_layout(self, found):
        require(found.keys() == set(self.names), "need one finite bound for every state variable")
        return found

    def allocate(self, types, group_atoms, order_by_path, table_order, state_bit_limit):
        """Place bits of paths sharing the most common inner index near one another."""
        leaves = []
        domains = Counter()
        permuted = set(group_atoms)

        def indices(domain):
            keys = set(self.static_set(domain))
            require_index_permutation(not keys & permuted or permuted <= keys, "asymmetric finite index domain")
            return sorted(keys, key=repr)

        # Check the size while traversing the proposed type. Nested functions
        # can expand overwhelmingly before the first BDD variable is allocated.
        planned_bits = 0
        fields_visited = 0

        def describe(bound, path, inner_domain):
            nonlocal planned_bits, fields_visited
            fields_visited += 1
            require(fields_visited <= 16384, "finite layout exceeds 16384 fields")
            if isinstance(bound, FunctionSpace):
                keys = indices(bound.domain)
                for k in keys:
                    describe(bound.codomain, (*path, k), tuple(keys))
                return
            if isinstance(bound, RecordSpace):
                keys = tuple(k for k, _ in bound.fields)
                for k, field in bound.fields:
                    describe(field, (*path, k), keys)
                return
            if isinstance(bound, PowerSet):
                keys = indices(bound.domain)
                planned_bits += len(keys)
                require(planned_bits <= state_bit_limit, f"finite layout exceeds {state_bit_limit} state bits at {path[0]} ({planned_bits} bits so far)")
                for k in keys:
                    leaves.append(((*path, k), None))
                domains[tuple(keys)] += len(keys)
                return
            if isinstance(bound, SeqSpace):
                require(not permuted, "value-permutation symmetry with a structural sequence layout")
                scalar(tuple(("int", n) for n in range(bound.capacity + 1)), (*path, ("int", 0)), inner_domain)
                if bound.capacity:
                    element = tuple(self.static_set(bound.element))
                    for position in range(1, bound.capacity + 1):
                        scalar(element, (*path, ("int", position)), inner_domain)
                return
            scalar(tuple(self.static_set(bound)), path, inner_domain)

        def scalar(choices, path, inner_domain):
            nonlocal planned_bits
            require(choices, "empty scalar domain")
            require_index_permutation(not set(choices) & permuted, "permuted atoms in a scalar field")
            planned_bits += max(1, (len(choices) - 1).bit_length())
            require(planned_bits <= state_bit_limit, f"finite layout exceeds {state_bit_limit} state bits at {path[0]} ({planned_bits} bits so far)")
            domains[inner_domain] += 1
            leaves.append((path, choices))

        for name in self.names:
            describe(types[name], (name,), ())
        clusters = max((d for d in domains if d), key=domains.get, default=())
        atoms = tuple(sorted(group_atoms))

        # In a sparse network, messages often contain the same participants
        # that index other local-state fields. Keep related bits near one
        # another instead of separating the entire network from its endpoints.
        if self.whole_domains:
            axes = [domain for domain in domains if domain and all(isinstance(k, str) for k in domain)]
            clusters = max(axes, key=domains.get, default=())

        # Several labeled tables can describe one object at the same pair of
        # indices, e.g. snapshots[t][k] and written[t][k]. Keep those fields
        # together inside the existing primary group. Require the same entire
        # outer domain across tables so coincidentally shared keys cannot
        # associate unrelated layouts. Refined domains have their own order.
        outer_domains = {}
        if table_order and clusters and not atoms and not self.refining and not order_by_path:
            for name, bound in types.items():
                if isinstance(bound, FunctionSpace) and isinstance(bound.codomain, (FunctionSpace, PowerSet)):
                    inner = tuple(indices(bound.codomain.domain))
                    outer = tuple(indices(bound.domain))
                    if inner == clusters and set(outer).isdisjoint(inner):
                        outer_domains[name] = outer
        uses = Counter(outer_domains.values())
        shared_tables = {name for name, domain in outer_domains.items() if uses[domain] > 1}

        # Direct induction checks obligations over all encoded states. With
        # many owners, keep one owner's cross-key conditions adjacent. If the
        # inner axis is a singleton, search also benefits from placing each
        # owner's membership bit beside its fields. Saved predicates always
        # use the same order for search and verification.
        wide_axes = {domain for name, domain in outer_domains.items() if name in shared_tables
                     and (table_order == "outer" or len(clusters) == 1) and len(domain) > len(clusters)}
        owner_indexed = {name for name, bound in types.items() if wide_axes
                         and isinstance(bound, (FunctionSpace, PowerSet))
                         and tuple(indices(bound.domain)) in wide_axes}

        def model_values(key):
            if isinstance(key, str):
                yield key
            elif key[0] == "record":
                for _, field in key[1]:
                    yield from model_values(field)

        def order(leaf):
            path, _ = leaf
            group = next((clusters.index(k) for k in reversed(path[1:]) if k in clusters), -1)
            if self.whole_domains:
                group = next((clusters.index(atom) for key in reversed(path[1:])
                              for atom in model_values(key) if atom in clusters), -1)
            if self.cluster_record_fields and group < 0:
                for k in path[1:]:
                    if isinstance(k, tuple) and k[0] == "record":
                        group = next((clusters.index(v) for _, v in k[1] if v in clusters), -1)
                        if group >= 0:
                            break
            roles = [atoms.index(k) for k in path[1:] if k in atoms]
            require_index_permutation(len(roles) <= 1, "multiple permuted indices in one path")
            outer = repr(path[1]) if path[0] in shared_tables else ""
            return group, (roles[0] if roles else -1), (outer, self.names.index(path[0])), tuple(map(repr, path))

        # Record relative path identities as well as bit positions. This lets a
        # permutation of outer OR inner function indices move the right fields.
        def sort_key(leaf):
            path, _ = leaf
            if order_by_path:
                return self.names.index(path[0]), tuple(map(repr, path))
            owner = repr(path[1]) if path[0] in owner_indexed else ""
            return owner, order(leaf)

        role_fields = {a: {} for a in atoms}
        for path, choices in sorted(leaves, key=sort_key):
            width = max(1, (len(choices) - 1).bit_length()) if choices else 1
            group, role, _, _ = order((path, choices))
            fields = []
            for bit in range(width):
                name = f"b{len(self.variables)}"
                if name not in self.b.vars:
                    self.b.declare(name, name + "_next")
                self.variables.append(name)
                self.groups[name] = group
                if role >= 0:
                    ident = atoms[role]
                    relative = (path[0], *(None if k == ident else k for k in path[1:]), bit)
                    role_fields[ident][relative] = name
                fields.append(self.b.var(name))
            if choices:
                choices += tuple(("padding", i) for i in range(len(choices), 1 << width))
            self.layout[path] = (fields, choices)
        self.roles = []
        if atoms:
            # Preserve common slot order independently of how BDD variables are ordered.
            slots = list(role_fields[atoms[0]])
            for fields in role_fields.values():
                require(fields.keys() == set(slots), "asymmetric finite layout")
                self.roles.append([fields[k] for k in slots])

        # The paths of record-valued fields, which a witness writes as records.
        self.record_paths = set()

        def build(bound, path):
            if isinstance(bound, FunctionSpace):
                return Function((k, build(bound.codomain, (*path, k))) for k in self.static_set(bound.domain))
            if isinstance(bound, RecordSpace):
                self.record_paths.add(path)
                return Function((k, build(field, (*path, k))) for k, field in bound.fields)
            if isinstance(bound, PowerSet):
                return Members((k, self.layout[(*path, k)][0][0]) for k in self.static_set(bound.domain))
            if isinstance(bound, SeqSpace):
                return Sequence(scalar((*path, ("int", 0))),
                                [scalar((*path, ("int", n))) for n in range(1, bound.capacity + 1)])
            return scalar(path)

        def scalar(path):
            fields, choices = self.layout[path]
            return Atom((k, self.encoding(fields, i)) for i, k in enumerate(choices))

        self.state = {name: build(bound, (name,)) for name, bound in types.items()}

    def check_equivariance(self, updates):
        # The swaps are proved on every legal state, where a recorded partial
        # operator leaves the relation undefined.
        self.require_no_partials("symmetry")
        before = Counter((g, frozenset(v.items())) for g, v in updates)
        for left, right in zip(self.roles, self.roles[1:]):
            swap = dict(zip(left + right, right + left))

            def permute(value):
                return self.b.let(swap, value)

            require(
                permute(self.initial) == self.initial
                and permute(self.constraint) == self.constraint
                and all(permute(p) == p for _, p in self.properties),
                "asymmetric Init, constraint or invariant",
            )
            after = Counter(
                (permute(g), frozenset((swap.get(k, k), permute(rhs)) for k, rhs in v.items()))
                for g, v in updates
            )
            require(before == after, "asymmetric action witnesses")

    def partitions(self, updates, single_partition):
        groups = {}
        for name, rhs in updates.items():
            groups.setdefault(0 if single_partition else self.groups[name], {})[name] = rhs
        result = []
        while groups:
            # Consume readers before overwriting any bit they still need.
            reads = {g: set().union(*(e.support for e in part.values())) for g, part in groups.items()}
            ready = next(
                (
                    g
                    for g, part in groups.items()
                    if all(not part.keys() & read for h, read in reads.items() if h != g)
                ),
                None,
            )
            if ready is None:
                part = {k: v for part in groups.values() for k, v in part.items()}
                groups.clear()
            else:
                part = groups.pop(ready)
            result.append(self.assignment({self.b.var(n): v for n, v in part.items()}))
        return result

    def atom(self, key):
        # The key of a set stands for that set: a bound element of a set of
        # sets is the set itself.
        if isinstance(key, tuple) and key[0] == "subset":
            return Members(((member, self.b.true) for member in key[1]), enumeration=Enumeration.UNIQUE)
        return Atom({key: self.b.true})

    def set_key(self, members):
        """The key of a set whose members do not depend on the state."""
        require(all(v in (self.b.true, self.b.false) for v in members.values()),
                "set-valued element with state-dependent members")
        live = [k for k, v in members.items() if v == self.b.true]
        self.comparable(live)
        return ("subset", tuple(sorted(live, key=repr)))

    def element(self, value):
        """A set where a scalar may stand becomes the scalar of its key."""
        return Atom({self.set_key(value): self.b.true}) if isinstance(value, Members) else value

    def literal(self, value):
        if isinstance(value, bool):
            return self.b.true if value else self.b.false
        number = read_integer(value)
        if number is not None:
            return self.atom(self.integer(number))
        if isinstance(value, str):
            return self.atom(("string", value))
        require(isinstance(value, dict), "unsupported configuration value")
        if set(value) == {"model"}:
            units = value["model"].encode("utf-16-le")
            require(len(units) <= 4 or units[2:4] != b"_\x00", "typed model values")
            return self.atom(value["model"])
        if set(value) == {"set"}:
            return Members(((self.key(self.literal(v)), self.b.true) for v in value["set"]),
                           enumeration=Enumeration.REDUCIBLE)
        # Core writes a function whose domain is all strings as a record; TLC
        # does not tell the two apart, and it is applied as a function.
        if set(value) == {"record"}:
            require(isinstance(value["record"], dict), "unsupported configuration value")
            return Function((("string", name), self.literal(v)) for name, v in value["record"].items())
        if set(value) == {"fcn"}:
            pairs = value["fcn"]
            require(isinstance(pairs, list) and all(isinstance(p, list) and len(p) == 2 for p in pairs),
                    "unsupported configuration value")
            out = Function()
            for argument, member in pairs:
                k = self.key(self.literal(argument))
                out[k] = self.literal(member)
            return out
        if set(value) == {"seq"}:
            require(isinstance(value["seq"], list), "unsupported configuration value")
            require_index_permutation(not self.doc["symmetry"], "symmetry on tuple-valued finite domains")
            keys = []
            for v in value["seq"]:
                component = self.literal(v)
                if isinstance(component, cudd.Function):
                    component = self.boolean_atom(component)
                require(isinstance(component, Atom), "tuple components must have finite scalar values")
                keys.append(self.key(component))
            return self.atom(("tuple", tuple(keys)))
        raise Unsupported("configured value outside model-value or finite set fragment")

    def key(self, atom):
        if isinstance(atom, Members):
            return self.set_key(atom)
        atom = self.whole_sequence(atom)
        require(isinstance(atom, Atom), "expected a ground model value")
        keys = [k for k, v in atom.items() if v != self.b.false]
        require(len(keys) == 1 and atom[keys[0]] == self.b.true, "symbolic function index or binder element")
        return keys[0]

    def static_set(self, value):
        """The members of a constant set in repr order; a candidate absent in every state is no member."""
        require(
            isinstance(value, Members) and all(v in (self.b.true, self.b.false) for v in value.values()),
            "nonconstant domain",
        )
        self.comparable(value)
        return sorted((k for k, v in value.items() if v == self.b.true), key=repr)

    def boolean(self, value):
        # A scalar over FALSE and TRUE, such as a variable whose layout is
        # BOOLEAN, is the Boolean expression of its TRUE alternative.
        if isinstance(value, Atom) and value and all(
            isinstance(k, tuple) and k[0] == "boolean" for k in value
        ):
            return value.get(("boolean", True), self.b.false)
        require(isinstance(value, cudd.Function), "expected a Boolean expression")
        return value

    def boolean_atom(self, value):
        return Atom({("boolean", False): ~value, ("boolean", True): value})

    def any(self, terms):
        return ~self.conjunction(~self.boolean(t) for t in terms)

    def comparable(self, *groups):
        """Refuse a mixed scalar comparison that the nominal TLC profile can reject."""
        kinds = {}

        def visit(key, path):
            if isinstance(key, str) or self.padding(key):
                return  # Untyped model values compare with every class.
            kind, value = key
            require(kinds.setdefault(path, kind) == kind, "incomparable finite values")
            if kind == "record":
                for field, member in value:
                    visit(member, (*path, field))
            elif kind == "tuple":
                for index, member in enumerate(value):
                    visit(member, (*path, index))
            elif kind == "subset":
                for member in value:
                    visit(member, (*path, "element"))

        for group in groups:
            for key in group:
                visit(key, ())

    def same(self, a, b):
        # Boolean expressions and Boolean-valued function cells have different
        # representations. Preserve the full alternatives when comparing them.
        if isinstance(a, cudd.Function) and isinstance(b, Atom):
            a, b = b, a
        # A spare layout code is no value, so it does not stop the bridge.
        if (isinstance(a, Atom) and isinstance(b, cudd.Function)
                and any(k in (("boolean", False), ("boolean", True)) for k in a)
                and all(k in (("boolean", False), ("boolean", True)) or self.padding(k) for k in a)):
            b = self.boolean_atom(b)
        if isinstance(a, Sequence) or isinstance(b, Sequence):
            # A function on 1..n is the tuple of its values.
            a, b = self.as_sequence(self.tuple_of(a)), self.as_sequence(self.tuple_of(b))
            require(a is not None and b is not None, "mixed-type equality")
            return self.same_sequence(a, b)
        # A record with scalar fields is a scalar alternative; one whose
        # fields are functions or sets is the function on its field names.
        # The two forms are equal when the record is that function.
        if isinstance(a, Function) and isinstance(b, Atom):
            a, b = b, a
        if isinstance(a, Atom) and isinstance(b, Function):
            records = self.record_functions(a)
            if records is not None:
                return self.over_records(records, lambda record: self.same(record, b))
            # A function on 1..n is the tuple of its values.
            tuples = self.function_tuple(b)
            if tuples is not None:
                return self.same(a, tuples)
        require(type(a) is type(b), "mixed-type equality")
        if isinstance(a, (Atom, Members)):
            self.comparable(a, b)
            return self.conjunction(
                a.get(k, self.b.false).equiv(b.get(k, self.b.false)) for k in a.keys() | b.keys()
            )
        if isinstance(a, Function):
            self.comparable(a, b)
            if a.keys() != b.keys():
                return self.b.false
            return self.conjunction(self.same(v, b[k]) for k, v in a.items())
        return self.boolean(a).equiv(self.boolean(b))

    def subset(self, a, b):
        require(isinstance(a, Members) and isinstance(b, Members), "subset of non-set")
        self.comparable(a, b)
        return self.conjunction(~v | b.get(k, self.b.false) for k, v in a.items())

    def record_functions(self, atom):
        """The live alternatives of a scalar as ground functions on their field
        names, with their conditions, when every one is a record; spare bit
        patterns left out. None when one is not a record or none is live."""
        records = []
        for key, bit in atom.items():
            if bit == self.b.false or self.padding(key):
                continue
            if not (isinstance(key, tuple) and key[0] == "record"):
                return None
            records.append((self.record_function(key[1]), bit))
        return records or None

    def record_members(self, members):
        """The candidates of a set as ground functions on their field names,
        with their conditions, when every one is a record."""
        records = []
        for key, present in members.items():
            if self.padding(key):
                continue
            if not (isinstance(key, tuple) and key[0] == "record"):
                return None
            records.append((self.record_function(key[1]), present))
        return records or None

    def record_function(self, fields):
        """[f |-> k, ...] as the function on its field names."""
        return Function((("string", name), Atom([(key, self.b.true)])) for name, key in fields)

    def over_records(self, records, test):
        found = self.b.false
        for record, bit in records:
            found |= bit & test(record)
        return found

    def contains(self, value, space):
        # A record with scalar fields in a set of functions or of records
        # with nonscalar fields: each alternative as the function on its
        # field names.
        if isinstance(value, Atom) and isinstance(space, (FunctionSpace, RecordSpace)):
            records = self.record_functions(value)
            if records is not None:
                return self.over_records(records, lambda record: self.contains(record, space))
        # A function on field names in a set of records with scalar fields:
        # equal to one of its members.
        if isinstance(value, Function) and isinstance(space, Members):
            records = self.record_members(space)
            if records is not None:
                return self.over_records(records, lambda record: self.same(value, record))
        if isinstance(space, FunctionSpace):
            require(isinstance(value, Function), "function-space element kind")
            domain = Members((k, self.b.true) for k in value)
            return self.same(domain, space.domain) & self.conjunction(
                self.contains(v, space.codomain) for v in value.values()
            )
        if isinstance(space, RecordSpace):
            # A record is the function on its field names.
            require(isinstance(value, Function), "record-set element kind")
            domain = self.same(Members((k, self.b.true) for k in value),
                               Members((k, self.b.true) for k, _ in space.fields))
            if domain == self.b.false:
                return domain
            return domain & self.conjunction(self.contains(value[k], field) for k, field in space.fields)
        if isinstance(space, PowerSet):
            return self.subset(value, space.domain)
        value = self.whole_sequence(value)
        if isinstance(value, cudd.Function):
            value = self.boolean_atom(value)
        if isinstance(value, Members) and isinstance(space, Members):
            require(all(isinstance(k, tuple) and k[0] == "subset" for k in space),
                    "set membership requires a finite family of sets")
            return self.any(active & self.same(value, self.atom(k)) for k, active in space.items())
        require(isinstance(space, Members) and isinstance(value, Atom), "membership kind")
        self.comparable(value, space)
        return self.any(bit & space.get(k, self.b.false) for k, bit in value.items())

    def select(self, cond, a, b):
        if isinstance(a, Sequence) or isinstance(b, Sequence):
            a, b = self.as_sequence(a), self.as_sequence(b)
            require(a is not None and b is not None, "mixed-type IF")
            return self.select_sequence(cond, a, b)
        # A Boolean expression and a scalar over FALSE and TRUE, such as a
        # state read of a BOOLEAN cell, are one value in two forms: lift the
        # expression into the scalar, whose keys already tag each kind.
        if isinstance(a, Atom) and isinstance(b, cudd.Function):
            b = self.boolean_atom(b)
        elif isinstance(a, cudd.Function) and isinstance(b, Atom):
            a = self.boolean_atom(a)
        require(type(a) is type(b), "mixed-type IF")
        if isinstance(a, (Atom, Members, Function)):
            require(not isinstance(a, Function) or a.keys() == b.keys(), "varying function domain")
            return type(a)(
                (k, self.select(cond, a.get(k, self.b.false), b.get(k, self.b.false)))
                for k in merged_keys(a, b)
            )
        return self.b.ite(cond, self.boolean(a), self.boolean(b))

    def node(self, i):
        return unpack(self.ir["exprs"][i]["expr"])

    def callee(self, op, env):
        """The operator an operator names, as (definition, enclosing frame), and
        whether it was reached through an operator parameter of this frame or an
        enclosing one, which holds it under ("operator", slot)."""
        if "Def" in op:
            return self.closure(op["Def"], env), False
        if "Param" in op:
            frame = frame_up(env, op["Param"]["up"])
            require(frame is not None, "captured local")
            key = ("operator", op["Param"]["slot"])
            require(key in frame, "unbound operator parameter")
            return frame[key], True
        raise Unsupported("unsupported operator argument or dynamic callee")

    def closure(self, idx, env):
        """The definition idx named from env with the frame its own frame is
        enclosed by: none for a top-level definition; for a LET operator, the
        frame of its LET as it stood where the operator was defined; for a
        LAMBDA, the frame of its use. Found by the IR's frame depths, so it is
        the lexical frame, never the caller's."""
        d = self.ir["defs"][idx]
        scope = d["scope"]
        if not (isinstance(scope, dict) and ("Local" in scope or "Inline" in scope)):
            return idx, None
        up = frame_depth(env) - (d["depth"] - 1) if d["depth"] >= 1 else -1
        outer = frame_up(env, up) if up >= 0 else None
        if "Local" in scope:
            require(outer is not None and ("closure", idx) in outer, "LET operator outside its LET: " + d["name"])
            return idx, outer[("closure", idx)]
        require(outer is not None, "captured local")
        return idx, dict(outer)

    def call(self, tag, data, env, assigned):
        (idx, parent), through = (self.closure(data, env), False) if tag == "Def" else self.callee(data["callee"], env)
        require(idx not in self.overrides, "operator or layout body replaced by a value")
        d = self.ir["defs"][idx]
        require(
            # A LET operator or LAMBDA runs in its own frame, enclosed by the frame
            # it was created in. A LAMBDA is called only through the operator
            # parameter it was passed to.
            (d["scope"] == "TopLevel" or (isinstance(d["scope"], dict) and "Local" in d["scope"])
             or (through and isinstance(d["scope"], dict) and "Inline" in d["scope"]))
            and d["source"] is None and not d["recursive"] and not d["std"],
            "local, instantiated, recursive or standard operator: " + d["name"]
        )
        args = [] if tag == "Def" else data["args"]
        require(len(args) == len(d["params"]), "operator arity")
        frame = {} if parent is None else {PARENT: parent}
        # A body written inside an update and applied under another reads the
        # caller's @ in TLC.
        enclosing = None if parent is None else at_update(parent)
        if self.doc["profile"] == "tlc" and enclosing is not None and at_update(env) != enclosing:
            frame[AT_HIDDEN_KEY] = True
        for i, a in enumerate(args):
            if "Expr" in a:
                before = self.stale_reads
                frame[i] = self.eval(a["Expr"]["expr"], env, assigned)
                if self.stale(a["Expr"]["expr"], before):
                    mark_stale(frame, i, True)
            else:
                # A user definition, a LAMBDA or a parameter passed on is bound
                # with the frame it encloses; any other operator argument is refused.
                op = a["Op"]["op"]
                require("Def" in op or "Param" in op, "operator argument")
                frame[("operator", i)] = self.callee(op, env)[0]
        return d["body"], frame

    def stale(self, expr, before):
        """Whether a slot bound to `expr` here holds a current-state value: `expr`
        is read outside `e'`, and it is above constant level or its reading,
        which began at stale_reads `before`, read a stale binding. A parameter's
        own level is constant, so the second test carries the mark through each
        call and LET. A lazy LET value is marked by its first, eager reading in
        the same way, so one forced inside `e'` is refused unless its definition
        is constant. Bound variables range over constant members and are never
        stale."""
        return not self.priming and (self.ir["exprs"][expr]["level"] != "Constant"
                                     or self.stale_reads != before)

    def read_stale(self, stale):
        """Inside `e'`, refuse a binding made outside it to a current-state
        value; outside, count the read, so that a binding read from it is stale too."""
        if stale:
            require(not self.priming, STALE_PRIME)
            self.stale_reads += 1

    def member_domain(self, expr, env, assigned):
        return self.eval(expr, env, assigned)

    def bindings(self, q, env, assigned, *, multiple=False, known_domains=None):
        slots = []
        domains = []
        for index, bound in enumerate(q["bounds"]):
            require(not bound["tuple"] and bound["domain"] is not None, "unbounded or tuple binder")
            domain = self.member_domain(bound["domain"], env, assigned) if known_domains is None else known_domains[index]
            # SUBSET S is walked as its subsets, each a set whose members do not
            # depend on the state.
            if isinstance(domain, PowerSet):
                domain = self.subset_choices(domain.domain)
            require(isinstance(domain, Members), "binder over a non-atomic set")
            for slot in bound["vars"]:
                slots.append(slot)
                domains.append(domain)
        require(slots and (len(slots) == 1 or multiple), "expected a single bound variable")
        require(math.prod(map(len, domains)) <= 100000, "quantifier exceeds 100000 bindings")
        for values in itertools.product(*(domain.items() for domain in domains)):
            keys = tuple(k for k, _ in values)
            scope = {**env, **{slot: self.bound_value(k) for slot, k in zip(slots, keys)}}
            yield keys[0] if len(keys) == 1 else keys, self.conjunction(g for _, g in values), scope

    def subset_choices(self, members):
        """The members of SUBSET members as a binder walks them: by size, then in repr order."""
        require(isinstance(members, Members), "expected a finite powerset alphabet")
        self.comparable(members)
        keys = sorted((key for key, guard in members.items() if guard != self.b.false), key=repr)
        require(len(keys) <= 12, "powerset binder exceeds 4096 subsets")
        # A subset is present exactly when every one of its members is
        # present, including the empty subset even if every guard is false.
        return Members(((("subset", subset), self.conjunction(members[k] for k in subset))
                        for size in range(len(keys) + 1) for subset in itertools.combinations(keys, size)),
                       enumeration=Enumeration.UNIQUE)

    def indexed_literal_test(self, term):
        """The sole bound slot in an unprimed table entry compared with a literal."""
        tag, op = self.node(term)
        if tag != "Builtin" or op["op"] != "Eq":
            return None
        left, right = op["args"]
        for indexed, literal in ((left, right), (right, left)):
            tag, field = self.node(indexed)
            if tag != "FcnApply" or self.node(literal)[0] not in ("Str", "Num"):
                continue
            target, var = self.node(field["fcn"])
            index, local = self.node(field["arg"])
            if target == "Var" and not var["primed"] and index == "Local" and local["up"] == 0:
                return local["slot"], self.names[var["var"]]
        return None

    def choose(self, q, bindings, env, assigned):
        """CHOOSE x \\in S : P: the least member in Core's value order for which P holds.

        In each state Core takes the first member of S, in its value order, that
        satisfies P. Over the layout that is candidate k under m_k & P_k and no
        earlier candidate's m_j & P_j. The order is ported for one kind of member
        at a time; a state with no witness is refused unless Core never evaluates
        the choice there (choose_guard).
        """
        candidates = []
        for k, member, scope in bindings:
            # A spare code of a layout field is no value. It is a member only in
            # states outside the layout's valid codes, which no search reaches;
            # one that is a member in a valid state is refused.
            if self.padding(k):
                require(member & self.legal_codes() == self.b.false, "CHOOSE over a spare layout code")
                continue
            holds = self.boolean(self.eval(q["body"], scope, assigned))
            if member != self.b.false:
                candidates.append((k, member & holds))
        kinds = {self.choose_kind(k) for k, _ in candidates}
        require(not candidates or (len(kinds) == 1 and None not in kinds),
                "CHOOSE over members of more than one scalar kind")
        require(self.doc["profile"] != "tlc" or not kinds & {"string", "model"} or len(candidates) <= 1,
                "CHOOSE over names in TLC's intern order")
        candidates.sort(key=lambda item: self.choose_order(item[0]))
        result = Atom()
        taken = self.b.false
        for k, satisfied in candidates:
            chosen = satisfied & ~taken
            if chosen != self.b.false:
                result[k] = chosen
            taken |= satisfied
        none = ~taken
        if self.choose_guard is not None:
            none &= self.choose_guard
        if none != self.b.false:
            none &= self.legal_codes()
        # Under the evaluation context too: a LET value that can fail is read at each use.
        self.partial(none, "CHOOSE with no element satisfying its predicate")
        return result

    def legal_codes(self):
        """The states in which no field takes one of its padding codes: the only states a search can reach."""
        return self.conjunction(~self.encoding(fields, index)
                                for fields, choices in self.layout.values() if choices
                                for index, key in enumerate(choices) if self.padding(key))

    @staticmethod
    def choose_kind(key):
        if isinstance(key, str):
            return "model"
        return {"int": "integer", "boolean": "boolean", "string": "string"}.get(key[0])

    @staticmethod
    def choose_order(key):
        if isinstance(key, str):
            return key.encode()
        return key[1].encode() if key[0] == "string" else key[1]

    def pair_exclusion(self, q, env, assigned):
        """Forbid two independently indexed literal matches without forming all pairs."""
        if q["kind"] != "Forall" or len(q["bounds"]) != 1:
            return None
        bound, = q["bounds"]
        neg, body = self.node(q["body"])
        if (neg != "Not" or bound["tuple"] or len(bound["vars"]) != 2 or len(set(bound["vars"])) != 2
                or bound["domain"] is None or self.node(bound["domain"])[0] != "Const"):
            return None
        kind, pair = self.node(body)
        if kind != "Junction" or pair["kind"] != "And" or len(pair["items"]) != 2:
            return None
        terms = pair["items"]
        tests = [self.indexed_literal_test(term) for term in terms]
        if any(test is None for test in tests) or {slot for slot, _ in tests} != set(bound["vars"]):
            return None
        domain = self.eval(bound["domain"], env, assigned)
        if (not isinstance(domain, Members) or any(bit != self.b.true for bit in domain.values())
                or any(not isinstance(self.types[name], FunctionSpace)
                       or not isinstance(self.types[name].codomain, Members)
                       or not domain.keys() <= self.types[name].domain.keys() for _, name in tests)):
            return None
        require(2 * len(domain) <= 100000, "quantifier exceeds 100000 bindings")
        # A rejected pair exists exactly when each indexed match has a witness.
        # Both independent scans are empty on an empty quantified domain.
        matches = [self.any(self.boolean(self.eval(term, {**env, slot: self.bound_value(k)}, assigned))
                            for k in domain) for term, (slot, _) in zip(terms, tests)]
        return ~(matches[0] & matches[1])

    def bound_value(self, key):
        if isinstance(key, tuple) and key[0] == "boolean":
            return self.b.true if key[1] else self.b.false
        return self.atom(key)

    def let_scope(self, expr, env, assigned):
        """env extended by the LET's value definitions, in order. TLC reads a
        LET value where it is used: a definition whose eager reading meets a
        partial operator's failing alternative (partials_met moves) drops its
        value or refusal and what it recorded, and is kept as a lazy entry,
        ("lazy", slot) -> (body, scope), read at each use under that use's
        context."""
        local = dict(env)
        for idx in expr["defs"]:
            definition = self.ir["defs"][idx]
            scope = definition["scope"]
            if isinstance(scope, dict) and "Local" in scope and definition["params"] and not definition["recursive"]:
                # A LET operator with parameters is evaluated where it is applied,
                # by call, in a frame enclosed by this one as it stands here.
                local[("closure", idx)] = dict(local)
                continue
            require(isinstance(scope, dict) and "LetValue" in scope
                    and not definition["params"] and not definition["recursive"],
                    "non-value or recursive LET")
            slot = scope["LetValue"]["slot"]
            # What the eager reading can change and a lazy one must not keep:
            # the recorded partial operator states, the logs of the readings
            # in progress, and the dialect's caches of values read with them.
            met = self.partials_met
            recorded = {name: dict(getattr(self, name)) for name in ("invariant_partials", "action_partials")
                        if hasattr(self, name)}
            logs = [dict(log) for log in self.partial_logs]
            cached = self.cache_mark()
            before = self.stale_reads
            try:
                value = self.eval(definition["body"], local, assigned)
            except Unsupported as error:
                if isinstance(error, NeedsValuePermutation) or self.partials_met == met:
                    raise
                value = None
            if self.partials_met != met:
                for name, table in recorded.items():
                    setattr(self, name, table)
                for log, saved in zip(self.partial_logs, logs):
                    log.clear()
                    log.update(saved)
                self.cache_rewind(cached)
                lazy = Lazy(definition["body"], dict(local))
                # Eager or lazy, a value bound here outside `e'` to a
                # current-state reading is refused inside `e'`.
                mark_stale(local, slot, self.stale(definition["body"], before))
                local[("lazy", slot)] = lazy
                continue
            mark_stale(local, slot, self.stale(definition["body"], before))
            local[slot] = value
        return local

    @staticmethod
    def padding(key):
        return isinstance(key, tuple) and key[0] == "padding"

    def integer(self, value):
        """The key of an integer in the profile's range: 32 bits under TLC, magnitude below 2**ENGINE_BITS otherwise."""
        if self.doc["profile"] == "tlc":
            require(-(2**31) <= value < 2**31, "integer outside the nominal TLC range")
        else:
            require(abs(value).bit_length() <= ENGINE_BITS, "integer outside the symbolic engine's range")
        return ("int", value)

    def cardinality_bound(self, members, bound):
        """Whether at most bound membership bits hold; omit larger partial sums."""
        require(isinstance(members, Members), "Cardinality requires a finite set")
        if bound < 0:
            return self.b.false
        if bound >= len(members):
            return self.b.true
        # more[i] means at least i+1 of the processed members are present.
        more = [self.b.false] * (bound + 1)
        for present in reversed(list(members.values())):
            more = [self.b.ite(present, more[i - 1] if i else self.b.true, old)
                    for i, old in enumerate(more)]
        return ~more[-1]

    def integer_set(self, expr):
        """False for Nat, True for Int, None for any other set or a configured Nat or Int."""
        # A configuration that gives Nat or Int a value replaces the set;
        # the general path refuses it by name.
        if any(self.ir["defs"][d]["std"] in ("NaturalsNat", "IntegersNat", "IntegersInt") for d in self.overrides):
            return None
        kind, set_expr = self.node(expr)
        if kind == "Apply" and not set_expr["args"] and set_expr["callee"] in (
                {"Std": "NaturalsNat"}, {"Std": "IntegersNat"}, {"Std": "IntegersInt"}):
            return set_expr["callee"] == {"Std": "IntegersInt"}
        return None

    def integer_alternatives(self, value):
        """The alternatives of value other than padding, after checking each is an integer."""
        message = "integer membership requires finite integer alternatives"
        require(isinstance(value, Atom), message)
        # Padding codes are no value of the state, as `r.f` skips them.
        keys = [(key, bit) for key, bit in value.items() if not self.padding(key)]
        require(all(isinstance(key, tuple) and key[0] == "int" for key, _ in keys), message)
        return keys

    def integer_membership(self, value, signed):
        """Whether a choice among integers is in Int (signed) or Nat."""
        return self.any(bit for key, bit in self.integer_alternatives(value) if signed or key[1] >= 0)

    def pointwise_set(self, i):
        """Whether membership in set i is decided point by point: a function set
        whose codomain is Nat, Int or such a set again, or a filter over Nat or
        Int with one bound name, alone or as such a codomain."""
        kind, x = self.node(i)
        if kind == "FcnSet":
            return self.integer_set(x["range"]) is not None or self.pointwise_set(x["range"])
        if kind == "SetFilter":
            bound = x["bound"]
            return (not bound["tuple"] and len(bound["vars"]) == 1 and bound["domain"] is not None
                    and self.integer_set(bound["domain"]) is not None)
        return False

    def pointwise_membership(self, value, i, env, assigned):
        """Whether value is in set i, decided point by point and never by
        enumerating Nat or Int. A filter's predicate is evaluated only for the
        alternatives in its source set, as TLC tests the source set first; a
        finite codomain is evaluated once and read by contains."""
        signed = self.integer_set(i)
        if signed is not None:
            return self.integer_membership(value, signed)
        kind, x = self.node(i)
        if kind == "FcnSet":
            domain = self.eval(x["domain"], env, assigned)
            require(isinstance(value, Function), "function-space element kind")
            inside = self.same(Members((k, self.b.true) for k in value), domain)
            range_ = x["range"]
            codomain = None
            if self.integer_set(range_) is None and not self.pointwise_set(range_):
                codomain = self.eval(range_, env, assigned)
            for member in value.values():
                if codomain is None:
                    term = self.pointwise_membership(member, range_, env, assigned)
                else:
                    term = self.contains(member, codomain)
                inside = inside & term
            return inside
        if kind == "SetFilter" and self.pointwise_set(i):
            bound = x["bound"]
            slot = bound["vars"][0]
            signed = self.integer_set(bound["domain"])
            found = self.b.false
            for key, when in self.integer_alternatives(value):
                if not (signed or key[1] >= 0) or when == self.b.false:
                    continue
                scope = {**env, slot: self.bound_value(key)}
                found = found | (when & self.boolean(self.eval(x["pred"], scope, assigned)))
            return found
        return self.contains(value, self.eval(i, env, assigned))

    def numeric(self, op, args):
        if op == "FiniteSetsCardinality":
            members, = args
            require(isinstance(members, Members), "Cardinality requires a finite set")
            counts = [self.b.true]
            for present in members.values():
                counts = [self.b.ite(present, counts[n - 1] if n else self.b.false,
                                     counts[n] if n < len(counts) else self.b.false)
                          for n in range(len(counts) + 1)]
            return Atom((self.integer(n), possible) for n, possible in enumerate(counts)
                        if possible != self.b.false)
        # Core divides as Naturals.Divide in the TLC profile for a
        # specification that loads Naturals but not Integers.
        natural_division = op == "NaturalsDiv" and self.doc["profile"] == "tlc"
        if op.startswith("Integers"):
            op = "Naturals" + op.removeprefix("Integers")
        if op == "SequencesExtIsPrefix":
            return self.is_prefix(op, args)
        if op in self.SEQUENCE_OPERATORS:
            return self.sequence(op, op, args)
        if op == "NaturalsNeg":
            value, = args
            require(isinstance(value, Atom), "integer operands for " + op)
            result = Atom()
            for key, guard in value.items():
                if guard == self.b.false or self.padding(key):
                    continue
                require(isinstance(key, tuple) and key[0] == "int", "integer operands for " + op)
                k = self.integer(-key[1])
                result[k] = result.get(k, self.b.false) | guard
            return result
        arithmetic = {"NaturalsPlus": operator.add, "NaturalsMinus": operator.sub, "NaturalsTimes": operator.mul,
                      "NaturalsMod": operator.mod,
                      "NaturalsDiv": natural_divide if natural_division else operator.floordiv}
        compares = {"NaturalsLeq": operator.le, "NaturalsGeq": operator.ge,
                    "NaturalsLt": operator.lt, "NaturalsGt": operator.gt}
        require(op in arithmetic or op in compares or op == "NaturalsDotDot", "IR standard operator " + op)
        a, b = args
        require(isinstance(a, Atom) and isinstance(b, Atom), "integer operands for " + op)
        result = Atom()
        truth = self.b.false
        spread = None
        for left, lg in a.items():
            for right, rg in b.items():
                guard = lg & rg
                if guard == self.b.false:
                    continue
                # Spare bit patterns cannot be produced from a ground Init or
                # a valid assignment. Their arithmetic value is immaterial.
                if self.padding(left) or self.padding(right):
                    continue
                require(isinstance(left, tuple) and left[0] == "int"
                        and isinstance(right, tuple) and right[0] == "int", "integer operands for " + op)
                x, y = left[1], right[1]
                if op == "NaturalsMod" and y <= 0:
                    self.partial(guard, "modulus must be a positive integer")
                    continue
                if op == "NaturalsDiv" and y == 0:
                    # Core stops with an error where TLC evaluates it.
                    self.partial(guard, "division by zero")
                    continue
                if op == "NaturalsDotDot":
                    require(y - x < 16384, "nonconstant or oversized integer interval")
                    # Core holds interval ends inline, in 61 bits, and refuses
                    # others; nothing independent would check such a set.
                    require(-(2**60) <= x < 2**60 and -(2**60) <= y < 2**60,
                            "integer interval bound outside the core's 61-bit range")
                    if guard == self.b.true:
                        return Members(((self.integer(n), self.b.true) for n in range(x, y + 1)),
                                       enumeration=Enumeration.REDUCIBLE)
                    # Ends that vary with the state (#1638): each integer belongs
                    # under the pairs whose interval holds it.
                    if spread is None:
                        spread = {}
                    for n in range(x, y + 1):
                        spread[n] = spread.get(n, self.b.false) | guard
                    require(len(spread) <= 16384, "nonconstant or oversized integer interval")
                    continue
                if op in compares:
                    if compares[op](x, y):
                        truth |= guard
                else:
                    k = self.integer(arithmetic[op](x, y))
                    result[k] = result.get(k, self.b.false) | guard
        if spread is not None:
            # An interval holds each integer once, whatever its ends are.
            return Members(((self.integer(n), spread[n]) for n in sorted(spread)),
                           enumeration=Enumeration.UNIQUE)
        return truth if op in compares else result

    def except_field(self, records, k, replace):
        # A record field in an EXCEPT path: @ is the field as r.f reads it,
        # and each new value joins each record under both conditions.
        fields, live = Atom(), []
        for record, guard in records.items():
            if self.padding(record):
                continue
            require(isinstance(record, tuple) and record[0] == "record", "EXCEPT through a nonfunction")
            entries = dict(record[1])
            name = k[1] if isinstance(k, tuple) and k[0] == "string" else None
            require(name in entries, "EXCEPT index outside finite function domain")
            member = entries[name]
            fields[member] = fields.get(member, self.b.false) | guard
            live.append((record[1], name, guard))
        values = replace(fields)
        if isinstance(values, cudd.Function):
            values = self.boolean_atom(values)
        require(isinstance(values, Atom), "record fields must have finite scalar values")
        require(len(live) * len(values) <= 16384, "record domain exceeds 16384 alternatives")
        out = Atom()
        for entries, name, guard in live:
            for value, condition in values.items():
                both = guard & condition
                if both == self.b.false:
                    continue
                key = ("record", tuple((f, value if f == name else m) for f, m in entries))
                out[key] = out.get(key, self.b.false) | both
        return out

    SEQUENCE_OPERATORS = ("SequencesLen", "SequencesHead", "SequencesTail", "SequencesAppend",
                          "SequencesConcat", "SequencesSubSeq")

    @staticmethod
    def indices(keys):
        """The length n of a domain whose keys are exactly the integers 1..n
        (0 for the empty domain), or None."""
        seen = []
        for key in keys:
            if not (isinstance(key, tuple) and key[0] == "int"):
                return None
            seen.append(key[1])
        seen.sort()
        return len(seen) if seen == list(range(1, len(seen) + 1)) else None

    def function_tuple(self, function):
        """A function on 1..n as the scalar of its tuples, which is the same TLA+
        value: a tuple is a function on 1..n, and the function with an empty
        domain is <<>>. None, leaving the function as it is, when the domain is
        not 1..n, a value is not a scalar, or a symmetry is configured."""
        if self.doc.get("symmetry"):
            return None
        length = self.indices(function.keys())
        if length is None:
            return None
        values = []
        for position in range(1, length + 1):
            value = function[("int", position)]
            value = self.boolean_atom(value) if isinstance(value, cudd.Function) else self.whole_sequence(value)
            if not isinstance(value, Atom):
                return None
            values.append(value)
        require(math.prod(len(v) for v in values) <= 16384, "tuple domain exceeds 16384 alternatives")
        result = Atom()
        for choices in itertools.product(*(v.items() for v in values)):
            guard = self.conjunction(bit for _, bit in choices)
            if guard != self.b.false:
                result[("tuple", tuple(k for k, _ in choices))] = guard
        return result

    def tuple_of(self, value):
        """value with a function on 1..n read as its tuples; any other value as it is."""
        if not isinstance(value, Function):
            return value
        tuples = self.function_tuple(value)
        return value if tuples is None else tuples

    def function_tuples(self, space):
        """[1..n -> S] as the set of tuples of members of S, which are the same
        TLA+ values: None unless the domain is exactly 1..n under every state,
        the codomain is a finite set and no symmetry is configured."""
        if self.doc.get("symmetry"):
            return None
        domain, codomain = space.domain, space.codomain
        if not (isinstance(domain, Members) and isinstance(codomain, Members)):
            return None
        if not all(when == self.b.true for when in domain.values()):
            return None
        length = self.indices(domain.keys())
        if length is None:
            return None
        require(len(codomain) ** length <= 16384, "tuple domain exceeds 16384 alternatives")
        result = Members(enumeration=Enumeration.UNPROVED if codomain.enumeration == Enumeration.UNPROVED
                         else Enumeration.UNIQUE)
        for choices in itertools.product(*([codomain.items()] * length)):
            guard = self.conjunction(bit for _, bit in choices)
            if guard != self.b.false:
                result[("tuple", tuple(k for k, _ in choices))] = guard
        return result

    def sequence_operands(self, value, name):
        # The live alternatives of a sequence: a tuple of element keys.
        require(isinstance(value, Atom), "sequence operand for " + name)
        out = []
        for key, guard in value.items():
            if self.padding(key) or guard == self.b.false:
                continue
            require(isinstance(key, tuple) and key[0] == "tuple", "sequence operand for " + name)
            out.append((key[1], guard))
        return out

    def live_alternatives(self, value, spare):
        """The live alternatives of a state-dependent scalar index, or None for a
        set or a ground index (ops.rs `live_alternatives`). A spare layout code
        is skipped only where legal_codes or the evaluation context rules it
        out; one live in a legal state of the context refuses with spare."""
        if isinstance(value, Members):
            return None
        atom = self.whole_sequence(value)
        require(isinstance(atom, Atom), "expected a ground model value")
        live = [(k, g) for k, g in atom.items() if g != self.b.false]
        require(live, "symbolic function index or binder element")
        if len(live) == 1 and not self.padding(live[0][0]) and live[0][1] == self.b.true:
            return None
        out = []
        for k, g in live:
            if self.padding(k):
                # Only the evaluation context can reach the code, as for a
                # partial operator (ops.rs `live_alternatives`).
                bad = g & self.legal_codes()
                if self.context is not None:
                    bad &= self.context
                require(bad == self.b.false, spare)
                continue
            out.append((k, g))
        return out

    def by_index(self, index, read):
        """read(k) under the condition of each live alternative k of a
        state-dependent index, the last standing for the rest; read of the key
        of a ground index (core.rs `by_index`)."""
        live = self.live_alternatives(index, SPARE_INDEX)
        if live is None:
            return read(self.key(index))
        # Every alternative is read before the selection.
        values = [(g, self.narrowed(g, lambda k=k: read(k))) for k, g in live]
        if not values:
            # Only spare codes no legal state holds: any value will do.
            return Atom()
        value = values[-1][1]
        for g, chosen in reversed(values[:-1]):
            value = self.select(g, chosen, value)
        return value

    def tuple_component(self, tuples, index):
        """t[i] on a scalar: the i-th component of each tuple alternative
        (records.rs `component`)."""
        result = Atom()
        for value, guard in tuples.items():
            if self.padding(value):
                continue
            if not (isinstance(value, tuple) and value[0] == "tuple"):
                self.partial(guard, "function application")
                continue
            position = index[1] if isinstance(index, tuple) and index[0] == "int" else 0
            if not 1 <= position <= len(value[1]):
                self.partial(guard, "index outside finite function domain")
                continue
            chosen = value[1][position - 1]
            result[chosen] = result.get(chosen, self.b.false) | guard
        return result

    def scalar_operands(self, value, name):
        if isinstance(value, cudd.Function):
            value = self.boolean_atom(value)
        require(isinstance(value, Atom), "scalar operand for " + name)
        return [(k, g) for k, g in value.items() if not self.padding(k) and g != self.b.false]

    def is_prefix(self, name, args):
        # IsPrefix(s, t) as SequencesExt defines it, Len(s) <= Len(t) /\
        # SubSeq(s, 1, Len(s)) = SubSeq(t, 1, Len(s)), with t's prefix read
        # only where it fits. Ported in step with sequences::is_prefix.
        if len(args) != 2:
            raise Unsupported("standard operator arity: " + name)
        s, t = args
        short = self.sequence("SequencesLen", name, [s])
        long = self.sequence("SequencesLen", name, [t])
        fits = self.numeric("NaturalsLeq", [short, long])
        first = self.atom(self.integer(1))
        prefix = self.narrowed(fits, lambda: self.sequence("SequencesSubSeq", name, [t, first, short]))
        return fits & self.same(s, prefix)

    def sequence(self, op, name, args):
        # Len, Head, Tail, Append, \o and SubSeq on every live alternative; a
        # function on 1..n is the tuple of its values.
        args = [self.tuple_of(arg) for arg in args]
        if any(isinstance(arg, Sequence) for arg in args):
            return self.on_positions(op, name, args)
        out = Atom()

        def join(key, guard):
            out[key] = out.get(key, self.b.false) | guard
            require(len(out) <= 16384, "sequence operator exceeds 16384 alternatives")

        if op == "SequencesLen" and len(args) == 1:
            for items, guard in self.sequence_operands(args[0], name):
                join(self.integer(len(items)), guard)
        elif op in ("SequencesHead", "SequencesTail") and len(args) == 1:
            for items, guard in self.sequence_operands(args[0], name):
                if not items:
                    self.partial(guard, name + " of the empty sequence")
                    continue
                join(items[0] if op == "SequencesHead" else ("tuple", items[1:]), guard)
        elif op == "SequencesAppend" and len(args) == 2:
            elements = self.scalar_operands(args[1], name)
            for items, guard in self.sequence_operands(args[0], name):
                for element, condition in elements:
                    both = guard & condition
                    if both != self.b.false:
                        join(("tuple", items + (element,)), both)
        elif op == "SequencesConcat" and len(args) == 2:
            right = self.sequence_operands(args[1], name)
            for items, guard in self.sequence_operands(args[0], name):
                for tail, condition in right:
                    both = guard & condition
                    if both != self.b.false:
                        join(("tuple", items + tail), both)
        elif op == "SequencesSubSeq" and len(args) == 3:
            first_keys = self.scalar_operands(args[1], name)
            last_keys = self.scalar_operands(args[2], name)
            for items, guard in self.sequence_operands(args[0], name):
                for first, g1 in first_keys:
                    for last, g2 in last_keys:
                        both = guard & g1 & g2
                        if both == self.b.false:
                            continue
                        require(isinstance(first, tuple) and first[0] == "int"
                                and isinstance(last, tuple) and last[0] == "int",
                                "integer operands for " + name)
                        i, j = first[1], last[1]
                        if i > j:
                            join(("tuple", ()), both)
                        else:
                            if not (1 <= i and j <= len(items)):
                                self.partial(both, "SubSeq index outside the sequence")
                                continue
                            join(("tuple", items[i - 1:j]), both)
        else:
            raise Unsupported("standard operator arity: " + name)
        return out

    # Sequences read from a structural layout (SeqSpace): a length and the
    # value at each position, which counts where the length reaches it. Len,
    # Head, Tail, Append, s[i], EXCEPT, equality and IF work on the
    # positions; the other operators on the tuple alternatives. Ported in
    # step with crates/dive-symbolic/src/eval/structural.rs.
    SEQUENCE_SIZE = "sequence operator exceeds 16384 alternatives"

    def on_positions(self, op, name, args):
        if op == "SequencesLen" and len(args) == 1 and isinstance(args[0], Sequence):
            return args[0].length
        if op == "SequencesHead" and len(args) == 1 and isinstance(args[0], Sequence):
            return self.sequence_head(args[0], name)
        if op == "SequencesTail" and len(args) == 1 and isinstance(args[0], Sequence):
            return self.sequence_tail(args[0], name)
        if op == "SequencesAppend" and len(args) == 2 and isinstance(args[0], Sequence):
            return self.sequence_append(args[0], args[1])
        return self.sequence(op, name, [self.whole_sequence(arg) for arg in args])

    def sequence_lengths(self, sequence):
        return [(key[1], guard) for key, guard in sequence.length.items()
                if not self.padding(key) and guard != self.b.false]

    def as_sequence(self, value):
        if isinstance(value, Sequence):
            return value
        if not isinstance(value, Atom):
            return None
        length, slots = Atom(), []
        for key, guard in value.items():
            if self.padding(key) or guard == self.b.false:
                continue
            if not (isinstance(key, tuple) and key[0] == "tuple"):
                return None
            size = ("int", len(key[1]))
            length[size] = length.get(size, self.b.false) | guard
            for index, item in enumerate(key[1]):
                if len(slots) <= index:
                    slots.append(Atom())
                slots[index][item] = slots[index].get(item, self.b.false) | guard
        return Sequence(length, slots)

    def domain(self, value):
        """DOMAIN of a function, record or tuple: a function's indices, or each
        field name or index 1..Len under the alternatives that have it. A
        structural sequence gives each index where its length reaches it."""
        if isinstance(value, Function):
            return Members(((k, self.b.true) for k in value), enumeration=Enumeration.UNIQUE)
        if isinstance(value, Sequence):
            lengths = self.sequence_lengths(value)
            out = Members(enumeration=Enumeration.UNIQUE)
            for index in range(1, max((length for length, _ in lengths), default=0) + 1):
                out[self.integer(index)] = self.any(guard for length, guard in lengths if length >= index)
            return out
        require(isinstance(value, Atom), "DOMAIN of a value that is not a function")
        result = Members(enumeration=Enumeration.UNIQUE)
        for key, guard in value.items():
            if self.padding(key) or guard == self.b.false:
                continue
            if isinstance(key, tuple) and key[0] == "record":
                indices = [("string", name) for name, _ in key[1]]
            elif isinstance(key, tuple) and key[0] == "tuple":
                indices = [self.integer(i) for i in range(1, len(key[1]) + 1)]
            else:
                raise Unsupported("DOMAIN of a value that is not a function")
            for index in indices:
                result[index] = result.get(index, self.b.false) | guard
        return result

    def sequence_scalar(self, value):
        if isinstance(value, cudd.Function):
            value = self.boolean_atom(value)
        require(isinstance(value, Atom), "structural sequence element that is not a scalar")
        return value

    def sequence_atom(self, sequence):
        out = Atom()
        for length, guard in self.sequence_lengths(sequence):
            partial = [((), guard)]
            for index in range(length):
                position = self.sequence_scalar(sequence.slots[index])
                longer = []
                for items, condition in partial:
                    for key, holds in position.items():
                        if self.padding(key):
                            continue
                        both = condition & holds
                        if both == self.b.false:
                            continue
                        require(len(longer) < 16384, self.SEQUENCE_SIZE)
                        longer.append(((*items, key), both))
                partial = longer
            for items, condition in partial:
                key = ("tuple", items)
                out[key] = out.get(key, self.b.false) | condition
                require(len(out) <= 16384, self.SEQUENCE_SIZE)
        return out

    def whole_sequence(self, value):
        return self.sequence_atom(value) if isinstance(value, Sequence) else value

    def same_sequence(self, a, b):
        equal = self.b.false
        for length, guard in self.sequence_lengths(a):
            other = b.length.get(("int", length))
            if other is None:
                continue
            both = guard & other
            for index in range(length):
                if both == self.b.false:
                    break
                both &= self.same(a.slots[index], b.slots[index])
            equal |= both
        return equal

    def select_sequence(self, cond, a, b):
        slots = []
        for index in range(max(len(a.slots), len(b.slots))):
            if index < len(a.slots) and index < len(b.slots):
                slots.append(self.select(cond, a.slots[index], b.slots[index]))
            else:
                slots.append(a.slots[index] if index < len(a.slots) else b.slots[index])
        return Sequence(self.select(cond, a.length, b.length), slots)

    def sequence_head(self, sequence, name):
        self.partial(sequence.length.get(("int", 0), self.b.false), name + " of the empty sequence")
        return sequence.slots[0] if sequence.slots else Atom()

    def sequence_tail(self, sequence, name):
        self.partial(sequence.length.get(("int", 0), self.b.false), name + " of the empty sequence")
        length = Atom()
        for size, guard in self.sequence_lengths(sequence):
            if size > 0:
                key = ("int", size - 1)
                length[key] = length.get(key, self.b.false) | guard
        return Sequence(length, sequence.slots[1:])

    def sequence_append(self, sequence, element):
        element = self.sequence_scalar(element)
        length, at = Atom(), {}
        for size, guard in self.sequence_lengths(sequence):
            key = ("int", size + 1)
            length[key] = length.get(key, self.b.false) | guard
            at[size] = guard
        longest = max(at) + 1 if at else 0
        slots = []
        for index in range(max(len(sequence.slots), longest)):
            old = sequence.slots[index] if index < len(sequence.slots) else None
            if old is None:
                slots.append(element)
            elif index in at:
                slots.append(self.select(at[index], element, old))
            else:
                slots.append(old)
        return Sequence(length, slots)

    def sequence_position(self, sequence, key):
        position = key[1] if isinstance(key, tuple) and key[0] == "int" and key[1] >= 1 else None
        outside = self.b.false
        for length, guard in self.sequence_lengths(sequence):
            if position is None or position > length:
                outside |= guard
        self.partial(outside, "index outside finite function domain")
        return -1 if position is None else position - 1

    def sequence_apply(self, sequence, key):
        position = self.sequence_position(sequence, key)
        return sequence.slots[position] if 0 <= position < len(sequence.slots) else Atom()

    def canonical_sequences(self):
        """The states whose structural sequences hold their one encoding."""
        domain = self.b.true

        def pinned(value):
            nonlocal domain
            if isinstance(value, Function):
                for member in value.values():
                    pinned(member)
            elif isinstance(value, Sequence):
                for index, slot in enumerate(value.slots):
                    first = next(iter(slot.values()))
                    short = self.any(guard for key, guard in value.length.items()
                                     if not self.padding(key) and key[1] <= index)
                    domain &= ~short | first

        for value in self.state.values():
            pinned(value)
        return domain

    def select_seq(self, args, env, assigned):
        # SelectSeq(s, Test): Test must be a top-level operator of one
        # argument whose value for each element does not depend on the state.
        require(len(args) == 2 and "Expr" in args[0] and "Op" in args[1] and "Def" in args[1]["Op"]["op"],
                "SelectSeq test that is not a defined operator")
        s = self.whole_sequence(self.eval(args[0]["Expr"]["expr"], env, assigned))
        idx = args[1]["Op"]["op"]["Def"]
        require(idx not in self.overrides, "operator or layout body replaced by a value")
        d = self.ir["defs"][idx]
        require(d["scope"] == "TopLevel" and d["source"] is None and not d["recursive"] and not d["std"]
                and len(d["params"]) == 1, "SelectSeq test that is not a defined operator")
        out = Atom()
        for items, guard in self.sequence_operands(s, "SequencesSelectSeq"):
            kept = []
            for item in items:
                held = self.boolean(self.eval(d["body"], {0: self.bound_value(item)}, assigned))
                if held == self.b.true:
                    kept.append(item)
                else:
                    require(held == self.b.false, "state-dependent SelectSeq test")
            key = ("tuple", tuple(kept))
            out[key] = out.get(key, self.b.false) | guard
            require(len(out) <= 16384, "sequence operator exceeds 16384 alternatives")
        return out

    # What TLC has evaluated to TRUE before the expression being evaluated:
    # the conjuncts to its left, the enclosing IF condition, premise and
    # binding. None is TRUE. A partial operator refuses only where its bad
    # alternatives meet it.
    context = None
    # Whether the formula being evaluated is in action position, where TLC's
    # getNextStates explores every disjunct: its disjunctions then do not
    # narrow the context.
    action_formula = False

    def partial(self, guard, reason):
        live = guard if self.context is None else guard & self.context
        self.reached(live, reason)

    def check_invariant_partials(self, states):
        """Refuse the first recorded invariant partial operator that fails in states."""
        for reason, bad in getattr(self, "invariant_partials", {}).items():
            require(states & bad == self.b.false, reason)

    def meets_invariant_partials(self, states):
        """Whether states meet a recorded invariant partial operator."""
        return any(states & bad != self.b.false for bad in getattr(self, "invariant_partials", {}).values())

    def check_action_partials(self, admitted):
        """Refuse the first recorded action partial operator that fails in admitted."""
        for reason, bad in getattr(self, "action_partials", {}).items():
            require(admitted & bad == self.b.false, reason)

    def check_partials(self, states, admitted):
        self.check_invariant_partials(states)
        self.check_action_partials(admitted)

    def no_partials(self):
        return all(bad == self.b.false for table in (getattr(self, "invariant_partials", {}),
                                                     getattr(self, "action_partials", {}))
                   for bad in table.values())

    def require_no_partials(self, route):
        """Refuse route for the first recorded partial operator, the
        invariants' first: a route that cannot check them against the
        states it reaches."""
        for table in (getattr(self, "invariant_partials", {}), getattr(self, "action_partials", {})):
            for reason, bad in table.items():
                require(bad == self.b.false, f"{route} with a partial operator that can fail: {reason}")

    def reached(self, bad, reason):
        """Refuse reason where a partial operator fails, in the states bad,
        unless the formula being read is recorded (deferring). Then bad,
        projected onto the current state, joins the states of reason: a
        state is bad when any alternative TLC evaluates there fails."""
        if bad == self.b.false:
            return
        self.partials_met += 1
        require(self.deferring is not None, reason)
        others = set(bad.support) - set(self.variables)
        if others:
            bad = self.b.exist(others, bad)
        self.record(self.deferring, reason, bad)

    def record(self, deferring, reason, bad):
        """Join bad to the recorded states of reason in deferring's table, and
        to every Lazy reading in progress (partial_logs)."""
        for log in self.partial_logs:
            key = (deferring, reason)
            log[key] = log[key] | bad if key in log else bad
        table = self.invariant_partials if deferring == "invariants" else self.action_partials
        table[reason] = table[reason] | bad if reason in table else bad

    def cache_mark(self):
        """A mark of the values this dialect caches while expressions are read."""
        return 0

    def cache_rewind(self, mark):
        """Forget the values cached since mark: a LET value read eagerly and then
        made lazy drops what its reading recorded, so a value cached with those
        records must be read again."""

    def force(self, lazy, assigned):
        """A lazy LET value read under the current context, or its earlier
        reading under the same context with the partial operator states that
        reading recorded joined again."""
        key = (self.context, self.choose_guard, self.deferring, self.action_formula, self.reading_init,
               self.priming)
        for forced_assigned, value, recorded in lazy.memo.get(key, ()):
            if forced_assigned == assigned:
                for deferring, reason, bad in recorded:
                    self.partials_met += 1
                    self.record(deferring, reason, bad)
                return value
        require(lazy.readings < LAZY_READINGS, LAZY_READINGS_REASON)
        lazy.readings += 1
        self.partial_logs = (*self.partial_logs, {})
        try:
            value = self.eval(lazy.body, lazy.scope, assigned)
        finally:
            recorded = [(deferring, reason, bad) for (deferring, reason), bad in self.partial_logs[-1].items()]
            self.partial_logs = self.partial_logs[:-1]
        lazy.memo.setdefault(key, []).append((dict(assigned), value, recorded))
        return value

    def narrowed(self, condition, thunk):
        saved = self.context
        narrowed = condition if saved is None else saved & condition
        self.context = None if narrowed == self.b.true else narrowed
        try:
            return thunk()
        finally:
            self.context = saved

    def in_action(self, guard, thunk):
        """thunk() under the branch guard, in action position."""
        saved, self.action_formula = self.action_formula, True
        try:
            return self.narrowed(guard, thunk)
        finally:
            self.action_formula = saved

    def formula(self, guard, i, env, assigned):
        """The formula i in action position, under the branch guard."""
        return self.in_action(guard, lambda: self.eval(i, env, assigned))

    def within(self, guard, items):
        """Iterate items, an evaluation within the action walk, under the
        branch guard; the consumer of each item sets its own."""
        items = iter(items)
        while True:
            try:
                item = self.narrowed(guard, lambda: next(items))
            except StopIteration:
                return
            yield item

    def eval(self, i, env, assigned):
        tag, x = self.node(i)

        def sub(expr):
            return self.eval(expr, env, assigned)

        if tag == "Let":
            return self.eval(x["body"], self.let_scope(x, env, assigned), assigned)
        if tag in ("SetFilter", "SetMap"):
            q = x if tag == "SetMap" else {"bounds": [x["bound"]]}
            domains = None
            enumeration = Enumeration.REDUCIBLE  # A mapped set is an explicit enumeration.
            if tag == "SetFilter":
                require(x["bound"]["domain"] is not None, "unbounded set filter")
                domain = self.member_domain(x["bound"]["domain"], env, assigned)
                # SUBSET S is filtered as its subsets, as a binder walks them,
                # and a set of functions on 1..n as the set of their tuples.
                if isinstance(domain, PowerSet):
                    domain = self.subset_choices(domain.domain)
                elif isinstance(domain, FunctionSpace):
                    tuples = self.function_tuples(domain)
                    domain = domain if tuples is None else tuples
                require(isinstance(domain, Members), "filter over a non-atomic set")
                domains = [domain]
                enumeration = domain.enumeration
            result = Members(enumeration=enumeration)
            for key, active, scope in self.bindings(q, env, assigned, known_domains=domains):
                if active == self.b.false:
                    continue
                # The body counts only for members, as in every binder
                # (dialect::bindings in the Rust port).
                if tag == "SetFilter":
                    result[key] = active & self.boolean(
                        self.narrowed(active, lambda scope=scope: self.eval(x["pred"], scope, assigned)))
                else:
                    # A structural sequence is its tuple alternatives, and a function
                    # on 1..n its tuples, so equal ones from different bindings are
                    # one member.
                    elem = self.element(self.whole_sequence(self.tuple_of(
                        self.narrowed(active, lambda scope=scope: self.eval(x["expr"], scope, assigned)))))
                    require(isinstance(elem, Atom), "set map of compound values")
                    for k, g in elem.items():
                        result[k] = result.get(k, self.b.false) | (active & g)
            if tag == "SetMap":
                # Elements of different kinds give a size TLA+ leaves open
                # (ADR 0172), as for a set literal.
                self.comparable(result)
            return result
        if tag == "Num":
            return self.atom(self.integer(int(x)))
        if tag == "Apply" and "Std" in x["callee"]:
            if x["callee"]["Std"] == "SequencesSelectSeq":
                return self.select_seq(x["args"], env, assigned)
            if x["callee"]["Std"] in ("NaturalsLeq", "IntegersLeq"):
                lhs, rhs = [arg["Expr"]["expr"] for arg in x["args"]]
                ltag, left = self.node(lhs)
                if ltag == "Apply" and left["callee"] == {"Std": "FiniteSetsCardinality"}:
                    upper = sub(rhs)
                    if isinstance(upper, Atom) and len(upper) == 1:
                        key, guard = next(iter(upper.items()))
                        if guard == self.b.true and isinstance(key, tuple) and key[0] == "int":
                            return self.cardinality_bound(sub(left["args"][0]["Expr"]["expr"]), key[1])
            return self.numeric(x["callee"]["Std"], [sub(arg["Expr"]["expr"]) for arg in x["args"]])
        if tag == "Str":
            return self.atom(("string", x))
        if tag == "Bool":
            return self.b.true if x else self.b.false
        if tag == "Var":
            name = self.names[x["var"]]
            if self.priming:
                # Inside `e'`: every state read is of the successor, as far as
                # the conjuncts to the left have assigned it.
                require(not x["primed"], "prime inside a primed expression")
                require(name in assigned, "primed state read before assignment: " + name)
                return assigned[name]
            if self.reading_init:
                require(not x["primed"] and name in assigned, "unbound state read in Init or layout: " + name)
                return assigned[name]
            if x["primed"]:
                require(name in assigned, "primed state read before assignment: " + name)
                return assigned[name]
            return self.state[name]
        if tag == "Local":
            frame = frame_up(env, x["up"])
            require(frame is not None, "captured local")
            self.read_stale(x["slot"] in frame.get(STALE, ()))
            if x["slot"] not in frame and ("lazy", x["slot"]) in frame:
                # A lazy LET value, read under this use's context in its frame.
                return self.force(frame[("lazy", x["slot"])], assigned)
            require(x["slot"] in frame, "unbound local")
            return frame[x["slot"]]
        if tag == "Const":
            return self.constants[x]
        if tag == "Def" and x in self.overrides:
            return self.overrides[x]
        if tag in ("Def", "Apply"):
            body, args = self.call(tag, x, env, assigned)
            return self.eval(body, args, assigned)
        if tag in ("Record", "RecordSet"):
            require_index_permutation(not self.doc["symmetry"], "symmetry on record-valued finite domains")
            fields = sorted(x, key=lambda field: field["name"])
            names = [f["name"] for f in fields]
            require(len(names) == len(set(names)), "duplicate record field")
            values = [self.whole_sequence(sub(f["value"])) for f in fields]
            if tag == "Record" and not any(isinstance(v, (Members, Function)) for v in values):
                # A Boolean field of a scalar record is the scalar with the
                # alternatives FALSE and TRUE.
                values = [self.boolean_atom(v) if isinstance(v, cudd.Function) else v for v in values]
            kind = Atom if tag == "Record" else Members
            if not all(isinstance(v, kind) for v in values):
                # A record with a function or set field is the function on
                # its field names; a record set with a set of such values
                # for a field is a RecordSpace.
                compound = (Members, Function) if tag == "Record" else (FunctionSpace, PowerSet, RecordSpace)
                allowed = (Atom, cudd.Function, *compound) if tag == "Record" else (Members, *compound)
                require(any(isinstance(v, compound) for v in values) and all(isinstance(v, allowed) for v in values),
                        "record fields must have finite scalar values")
                keyed = [(("string", n), v) for n, v in zip(names, values)]
                return Function(keyed) if tag == "Record" else RecordSpace(keyed)
            total = math.prod(len(v) for v in values)
            require(total <= 16384, "record domain exceeds 16384 alternatives")
            result = kind()
            if tag == "RecordSet" and all(v.enumeration != Enumeration.UNPROVED for v in values):
                result.enumeration = Enumeration.UNIQUE
            for choices in itertools.product(*(v.items() for v in values)):
                guard = self.conjunction(bit for _, bit in choices)
                if guard != self.b.false:
                    fields_key = tuple((n, k) for n, (k, _) in zip(names, choices))
                    result[("record", fields_key)] = guard
            return result
        if tag in ("Tuple", "Cartesian"):
            # A tuple is the scalar ("tuple", keys); its set is their product.
            require_index_permutation(not self.doc["symmetry"], "symmetry on tuple-valued finite domains")
            values = []
            for expr in x:
                value = sub(expr)
                if tag == "Tuple" and isinstance(value, cudd.Function):
                    value = self.boolean_atom(value)
                values.append(self.whole_sequence(value))
            kind = Atom if tag == "Tuple" else Members
            require(all(isinstance(v, kind) for v in values),
                    "tuple components must have finite scalar values" if tag == "Tuple"
                    else "Cartesian product of a non-set")
            total = math.prod(len(v) for v in values)
            require(total <= 16384, "tuple domain exceeds 16384 alternatives")
            result = kind()
            if tag == "Cartesian" and all(v.enumeration != Enumeration.UNPROVED for v in values):
                result.enumeration = Enumeration.UNIQUE
            for choices in itertools.product(*(v.items() for v in values)):
                guard = self.conjunction(bit for _, bit in choices)
                if guard != self.b.false:
                    result[("tuple", tuple(k for k, _ in choices))] = guard
            return result
        if tag == "RecordSelect":
            records = sub(x["record"])
            if isinstance(records, Function):
                key = ("string", x["field"])
                require(key in records, "record lacks field " + x["field"])
                return records[key]
            require(isinstance(records, Atom), "field selection on a non-record")
            result = Atom()
            for record, guard in records.items():
                if self.padding(record):
                    continue
                if not (isinstance(record, tuple) and record[0] == "record"):
                    self.partial(guard, "field selection outside a finite record domain")
                    continue
                fields = dict(record[1])
                if x["field"] not in fields:
                    self.partial(guard, "record lacks field " + x["field"])
                    continue
                key = fields[x["field"]]
                result[key] = result.get(key, self.b.false) | guard
            return result
        if tag == "FcnSet":
            return FunctionSpace(sub(x["domain"]), sub(x["range"]))
        if tag in ("FcnCons", "Quant"):
            if tag == "Quant" and not self.reading_init:
                exclusion = self.pair_exclusion(x, env, assigned)
                if exclusion is not None:
                    return exclusion
            if tag == "Quant" and x["kind"] == "Choose":
                require(all(not b["tuple"] and b["domain"] is not None for b in x["bounds"]),
                        "unbounded or tuple CHOOSE")
            bindings = self.bindings(x, env, assigned, multiple=(tag == "Quant" and x["kind"] != "Choose"))
            if tag == "FcnCons":
                out = Function()
                for k, guard, scope in bindings:
                    require(guard == self.b.true, "symbolic function domain")
                    out[k] = self.eval(x["body"], scope, assigned)
                return out
            if x["kind"] == "Choose":
                return self.choose(x, bindings, env, assigned)
            require(x["kind"] in ("Forall", "Exists"), "quantifier " + x["kind"])
            terms = ((g, self.boolean(self.narrowed(g, lambda scope=scope: self.eval(x["body"], scope, assigned))))
                     for _, g, scope in bindings)
            return (
                self.conjunction(~g | v for g, v in terms)
                if x["kind"] == "Forall"
                else self.any(g & v for g, v in terms)
            )
        if tag == "FcnApply":
            f = sub(x["fcn"])
            # A state-dependent index selects f[k] under the condition of each
            # live alternative k (live_alternatives), for a function, a tuple
            # or a sequence alike; the last stands for the rest. Ported in
            # step with core.rs `fcn_apply`.
            if isinstance(f, Sequence):
                return self.by_index(sub(x["arg"]), lambda k: self.sequence_apply(f, k))
            if isinstance(f, Atom):
                # t[i]: the i-th component of each tuple alternative.
                return self.by_index(sub(x["arg"]), lambda k: self.tuple_component(f, k))
            require(isinstance(f, Function), "function application")
            arg = sub(x["arg"])
            live = self.live_alternatives(arg, SPARE_INDEX)
            if live is not None:
                # An alternative outside the domain is a partial operator: it
                # is recorded or refused where TLC applies f there (partial),
                # and left out of the selection.
                for k, g in live:
                    if k not in f:
                        self.partial(g, "index outside finite function domain")
                inside = [(k, g) for k, g in live if k in f]
                if not inside:
                    # Every alternative was recorded, or only spare codes no
                    # legal state holds are live: any value will do, and a
                    # member of f has the kind its reader expects.
                    return next(iter(f.values()), Atom())
                value = f[inside[-1][0]]
                for k, g in reversed(inside[:-1]):
                    value = self.select(g, f[k], value)
                return value
            key = self.key(arg)
            if key not in f:
                # TLC never applies the function here: any value will do.
                self.partial(self.b.true, "index outside finite function domain")
                return Atom()
            return f[key]
        if tag == "SetEnum":
            out = Members(enumeration=Enumeration.REDUCIBLE)
            for expr in x:
                atom = self.whole_sequence(sub(expr))
                if isinstance(atom, cudd.Function):
                    atom = self.boolean_atom(atom)
                atom = self.element(atom)
                require(isinstance(atom, Atom), "set of nonscalars")
                for k, g in atom.items():
                    out[k] = out.get(k, self.b.false) | g
            self.comparable(out)
            return out
        if tag == "ExceptAt":
            # An operator the update calls runs in its own frame, without @, unless
            # it was written inside the update.
            frame = at_frame(env)
            require(frame is not None, "@ outside the frame of its EXCEPT update")
            self.read_stale("@" in frame.get(STALE, ()))
            return frame["@"]
        if tag == "Except":
            base = sub(x["base"])
            # [f EXCEPT !p = a, !q = b] is [[f EXCEPT !p = a] EXCEPT !q = b]: each
            # clause updates the result of the one before, and its @ is the member
            # that result has at its path.
            # A path index that depends on the state updates the function at
            # each of its alternatives under that alternative's condition:
            # [f EXCEPT ![k] = e] is [x \in DOMAIN f |-> IF x = k THEN e ELSE f[x]].
            # Ported in step with core.rs `except`.
            for update in x["updates"]:
                steps = []
                for e in update["path"]:
                    index = sub(e)
                    live = self.live_alternatives(index, "EXCEPT index on a spare layout code")
                    steps.append(live if live is not None else [(self.key(index), self.b.true)])
                paths = [((), self.b.true)]
                for step in steps:
                    longer = []
                    for prefix, when in paths:
                        for k, condition in step:
                            both = when & condition
                            if both != self.b.false:
                                longer.append((prefix + (k,), both))
                    require(len(longer) <= 16384, "EXCEPT path exceeds 16384 alternatives")
                    paths = longer

                def replace(value, depth, path, update=update):
                    if depth == len(path):
                        self.updates += 1
                        scope = {**env, "@": value, AT_UPDATE: self.updates}
                        mark_stale(scope, "@", not self.priming)
                        return self.eval(update["value"], scope, assigned)
                    k = path[depth]
                    if isinstance(value, Sequence):
                        position = self.sequence_position(value, k)
                        if not 0 <= position < len(value.slots):
                            return value
                        slots = list(value.slots)
                        slots[position] = self.sequence_scalar(replace(value.slots[position], depth + 1, path))
                        return Sequence(value.length, slots)
                    if isinstance(value, Atom):
                        return self.except_field(value, k, lambda field: replace(field, depth + 1, path))
                    require(isinstance(value, Function), "EXCEPT through a nonfunction")
                    if k not in value:
                        # f itself for an index outside its domain, as Core and
                        # TLC give, without reading the update.
                        return value
                    return Function({**value, k: replace(value[k], depth + 1, path)})

                if len(paths) == 1 and paths[0][1] == self.b.true:
                    base = replace(base, 0, paths[0][0])
                    continue
                results = [(when, self.narrowed(when, lambda path=path, base=base: replace(base, 0, path)))
                           for path, when in paths]
                if results:
                    chosen = results[-1][1]
                    for when, replaced in reversed(results[:-1]):
                        chosen = self.select(when, replaced, chosen)
                    base = chosen
            return base
        if tag == "Junction":
            # TLC reads a conjunct only where those to its left hold, and a
            # disjunct only where those to its left fail.
            if x["kind"] == "And":
                result = self.b.true
                for e in x["items"]:
                    result &= self.boolean(self.narrowed(result, lambda e=e: sub(e)))
                return result
            # In action position TLC explores every disjunct.
            result = self.b.false
            for e in x["items"]:
                unread = self.b.true if self.action_formula else ~result
                result |= self.boolean(self.narrowed(unread, lambda e=e: sub(e)))
            return result
        if tag == "Not":
            return ~self.boolean(sub(x))
        if tag == "Implies":
            premise = self.boolean(sub(x[0]))
            return ~premise | self.boolean(self.narrowed(premise, lambda: sub(x[1])))
        if tag == "Equiv":
            left = self.boolean(sub(x[0]))
            return left.equiv(self.boolean(sub(x[1])))
        if tag == "If":
            cond = self.boolean(sub(x["cond"]))
            if cond == self.b.true:
                return sub(x["then"])
            if cond == self.b.false:
                return sub(x["other"])
            then = self.narrowed(cond, lambda: sub(x["then"]))
            return self.select(cond, then, self.narrowed(~cond, lambda: sub(x["other"])))
        if tag == "Builtin":
            op = x["op"]
            if op == "Boolean" and not x["args"]:
                # {FALSE, TRUE}, a literal set.
                return Members([(("boolean", flag), self.b.true) for flag in (False, True)],
                               enumeration=Enumeration.REDUCIBLE)
            require(x["args"], "unsupported nullary builtin " + op)
            a = sub(x["args"][0])
            if op == "PowerSet":
                return PowerSet(a)
            if op == "Domain" and len(x["args"]) == 1:
                return self.domain(a)
            require(len(x["args"]) == 2, "unsupported builtin " + op)
            if op in ("In", "NotIn") and (signed := self.integer_set(x["args"][1])) is not None:
                # Membership in Nat or Int, decided without evaluating the set.
                present = self.integer_membership(a, signed)
                return ~present if op == "NotIn" else present
            if op in ("In", "NotIn") and self.pointwise_set(x["args"][1]):
                # [S -> Nat], [S -> [T -> Int]], {n \in Nat : P}: decided point by point.
                inside = self.pointwise_membership(a, x["args"][1], env, assigned)
                return ~inside if op == "NotIn" else inside
            b = sub(x["args"][1])
            if op in ("Eq", "Neq"):
                eq = self.same(a, b)
                return eq if op == "Eq" else ~eq
            if op in ("In", "NotIn"):
                inside = self.contains(a, b)
                return inside if op == "In" else ~inside
            if op == "Subseteq":
                return self.subset(a, b)
            if op in ("Cup", "Cap", "SetMinus"):
                require(isinstance(a, Members) and isinstance(b, Members), "set operation kind")

                self.comparable(a, b)

                def merge(k):
                    u, v = a.get(k, self.b.false), b.get(k, self.b.false)
                    return u | v if op == "Cup" else (u & v if op == "Cap" else u & ~v)

                result = Members((k, merge(k)) for k in merged_keys(a, b))
                if self.reading_init:
                    result.enumeration = self.set_enumeration(op, a, b)
                return result
            raise Unsupported("IR builtin " + op)
        if tag == "Prime":
            require(not self.reading_init, "prime in Init or layout")
            require(not self.priming, "prime inside a primed expression")
            self.priming = True
            try:
                return sub(x)
            finally:
                self.priming = False
        raise Unsupported("IR expression " + tag)

    def set_enumeration(self, op, a, b):
        # Tool.getInitStates uses elements(), which can retain duplicates.
        # A lazy union concatenates its operands; a filter or difference
        # walks its source. Prior normalization can remove any duplicates.
        left, right = a.enumeration, b.enumeration
        if op == "SetMinus":
            return left
        if op == "Cap":
            if Enumeration.REDUCIBLE in (left, right):
                return Enumeration.REDUCIBLE
            return left
        if left == right == Enumeration.REDUCIBLE:
            return Enumeration.REDUCIBLE
        if Enumeration.UNPROVED not in (left, right) and all(
            (a[k] & b[k]) == self.b.false for k in a.keys() & b.keys()
        ):
            return Enumeration.UNIQUE
        return Enumeration.UNPROVED

    def false_arm(self, formula, env, assigned):
        """Whether an IF or CASE arm is FALSE, through at most 64 argument-free definitions."""
        for _ in range(64):
            tag, x = self.node(formula)
            if (tag, x) == ("Bool", False):
                return True
            if tag != "Def" or x in self.overrides:
                return False
            formula, _ = self.call(tag, x, env, assigned)
        return False

    def unchanged_items(self, i, env, assigned):
        """The leaves of UNCHANGED operand i: definitions not replaced by a
        value are expanded and tuples flattened at every depth."""
        kind, data = self.node(i)
        if kind == "Def" and data not in self.overrides:
            body, _ = self.call(kind, data, env, assigned)
            return self.unchanged_items(body, env, assigned)
        if kind == "Tuple":
            return [leaf for item in data for leaf in self.unchanged_items(item, env, assigned)]
        return [i]

    def branches(self, i, env, init, guard, assigned, *, action_conjunct=False):
        if guard == self.b.false:
            return
        tag, x = self.node(i)
        if tag == "Let":
            # TLC reads a definition, and below an argument, where the body
            # uses it, which may be action position.
            scope = self.in_action(guard, lambda: self.let_scope(x, env, assigned))
            yield from self.branches(x["body"], scope, init, guard, assigned, action_conjunct=action_conjunct)
        elif tag == "Apply" and "Std" in x["callee"]:
            # TLC calls a standard operator's Java method on its argument
            # values: one test, one witness. The evaluator refuses an
            # operator it does not implement, by name.
            yield guard & self.boolean(self.formula(guard, i, env, assigned)), assigned
        elif tag == "Def" and self.ir["exprs"][i]["level"] == "Constant":
            # TLC evaluates a constant-level module definition without
            # arguments once, before the search, and reads its value wherever
            # it stands: one witness. A LET definition is walked.
            yield guard & self.boolean(self.formula(guard, i, env, assigned)), assigned
        elif tag in ("Def", "Apply") and not (tag == "Def" and x in self.overrides):
            body, args = self.in_action(guard, lambda: self.call(tag, x, env, assigned))
            # An operator body stands where its use does, as TLC walks it.
            yield from self.branches(body, args, init, guard, assigned, action_conjunct=action_conjunct)
        elif (tag == "Local" and frame_up(env, x["up"]) is not None and x["slot"] not in frame_up(env, x["up"])
              and ("lazy", x["slot"]) in frame_up(env, x["up"])):
            # A lazy LET value stands where its use does, as an operator body
            # does: TLC walks its definition there.
            lazy = frame_up(env, x["up"])[("lazy", x["slot"])]
            yield from self.branches(lazy.body, lazy.scope, init, guard, assigned, action_conjunct=action_conjunct)
        elif tag == "Junction":
            items = x["items"]
            if not init and x["kind"] == "Or" and self.ir["exprs"][i]["level"] in ("State", "Constant"):
                # A literal disjunction inside an action conjunction enumerates
                # its arms until all variables are bound. A completed assignment
                # can instead evaluate a pending state predicate as one Boolean.
                can_count_arms = (action_conjunct and len(assigned) < len(self.names)
                                  and self.ir["exprs"][i]["level"] in ("State", "Constant"))
                alternatives = []
                overlapping = False
                combined = self.b.false
                for item in self.disjuncts(items):
                    tag, v = self.node(item)
                    require(tag in ("Const", "Bool") or self.plain_guard(item) or self.one_path(item),
                            "unsupported action guard: " + tag)
                    alt = self.boolean(self.narrowed(guard, lambda: self.eval(item, env, assigned)))
                    if alt & combined & guard != self.b.false:
                        require(can_count_arms, "unsupported action guard: overlapping boolean alternatives")
                        overlapping = True
                    alternatives.append(alt)
                    combined |= alt
                if overlapping:
                    for alt in alternatives:
                        if guard & alt != self.b.false:
                            yield guard & alt, assigned
                else:
                    yield guard & combined, assigned
            elif x["kind"] == "Or":
                for item in items:
                    yield from self.action_alternatives(item, env, init, guard, assigned)
            else:
                require(x["kind"] == "And", "unknown action junction")

                def conjunction(index, active, values):
                    if index == len(items):
                        yield active, values
                    else:
                        # TLC walks a conjunction conjunct by conjunct whatever its
                        # level, so a state-level one keeps the action position.
                        for g, a in self.branches(items[index], env, init, active, values,
                                                  action_conjunct=action_conjunct
                                                  or self.ir["exprs"][i]["level"] == "Action"):
                            yield from conjunction(index + 1, g, a)

                yield from conjunction(0, guard, assigned)
        elif (
            not init and tag == "Quant"
            and self.ir["exprs"][i]["level"] == "State"
            and (x["kind"] == "Exists" or not (
                self.node(x["body"])[0] == "Builtin"
                and self.node(x["body"])[1]["op"] in ("Eq", "Neq", "In", "NotIn", "Subseteq")))
        ):
            yield from self.state_quantifier(i, x, env, guard, assigned, action_conjunct)
        elif tag == "Quant" and x["kind"] == "Exists":
            for _, g, scope in self.within(guard, self.bindings(x, env, assigned, multiple=True)):
                yield from self.action_alternatives(x["body"], scope, init, guard & g, assigned)
        elif tag in ("If", "Case"):
            # TLC walks only the first arm whose condition holds in the state.
            if tag == "If":
                arms, other = [(x["cond"], x["then"])], x["other"]
            else:
                arms, other = [(arm["guard"], arm["value"]) for arm in x["arms"]], x["other"]
            rest = guard
            for condition, formula in arms:
                if rest == self.b.false:
                    return
                # TLC reads a condition only where no earlier one holds.
                holds = self.boolean(self.narrowed(rest, lambda condition=condition: self.eval(condition, env, assigned)))
                if not self.false_arm(formula, env, assigned):
                    yield from self.branches(formula, env, init, rest & holds, assigned,
                                             action_conjunct=action_conjunct)
                rest &= ~holds
            if other is not None:
                # A FALSE arm takes no step, so it is not walked.
                if not self.false_arm(other, env, assigned):
                    yield from self.branches(other, env, init, rest, assigned,
                                             action_conjunct=action_conjunct)
            else:
                if rest != self.b.false:
                    rest &= self.conjunction(~self.encoding(fields, index)
                                             for fields, choices in self.layout.values() if choices
                                             for index, key in enumerate(choices) if self.padding(key))
                require(rest == self.b.false, "CASE with no conditions true")
        elif tag == "Unchanged":
            require(not init, "UNCHANGED in Init")
            result = assigned.copy()
            for item in self.unchanged_items(x, env, assigned):
                kind, v = self.node(item)
                require(kind == "Var" and not v["primed"], "UNCHANGED of non-variable")
                name = self.names[v["var"]]
                require(name not in result, "duplicate assignment " + name)
                result[name] = self.state[name]
            yield guard, result
        elif (
            init and tag == "Builtin" and x["op"] == "In"
            and self.node(x["args"][0])[0] == "Var"
            and not self.node(x["args"][0])[1]["primed"]
            and (name := self.names[self.node(x["args"][0])[1]["var"]]) not in assigned
        ):
            domain = self.narrowed(guard, lambda: self.member_domain(x["args"][1], env, assigned))
            for included, value in self.initial_choices(domain):
                yield guard & included, {**assigned, name: value}
        elif (
            not init and tag == "Builtin" and x["op"] == "In"
            and self.node(x["args"][0])[0] == "Var"
            and self.node(x["args"][0])[1]["primed"]
            and (name := self.names[self.node(x["args"][0])[1]["var"]]) not in assigned
        ):
            # x' \in S binds x' to each member, as TLC's getNextStates does.
            domain = self.narrowed(guard, lambda: self.member_domain(x["args"][1], env, assigned))
            for included, value in self.next_choices(domain):
                # A member under a false guard is no successor: TLC never
                # reaches it, and its value may lie outside the layout.
                if guard & included != self.b.false:
                    yield guard & included, {**assigned, name: value}
        elif (
            tag == "Builtin"
            and x["op"] == "Eq"
            and self.node(x["args"][0])[0] == "Var"
            and (self.node(x["args"][0])[1]["primed"] != init)
        ):
            name = self.names[self.node(x["args"][0])[1]["var"]]
            require(name not in assigned, "duplicate assignment " + name)
            # The path condition of this assignment: the conjuncts to its left,
            # the enclosing IF and CASE arms and \E bindings, never a sibling
            # disjunct.
            outer, self.choose_guard = self.choose_guard, guard
            try:
                value = self.narrowed(guard, lambda: self.eval(x["args"][1], env, assigned))
            finally:
                self.choose_guard = outer
            yield guard, {**assigned, name: value}
        else:
            require(
                tag in ("Bool", "Not", "Equiv", "Const")
                # TLC walks the conclusion of A => B as an action where A
                # holds; one that is a single test counts one witness.
                or (tag == "Implies" and (
                    self.node(x[1])[0] in ("Bool", "Const", "Var", "Not", "Equiv")
                    or (self.node(x[1])[0] == "Builtin"
                        and self.node(x[1])[1]["op"] in ("Eq", "Neq", "In", "NotIn", "Subseteq"))
                    or self.one_path(x[1])))
                or (
                    tag == "Quant" and x["kind"] == "Forall"
                    and self.ir["exprs"][i]["level"] in ("Constant", "State")
                    and self.one_path(x["body"])
                )
                or (tag == "Builtin" and x["op"] in ("Eq", "Neq", "In", "NotIn", "Subseteq"))
                or (tag == "Var" and not x["primed"])
                or self.one_path(i),
                "unsupported action guard: " + tag,
            )
            yield guard & self.boolean(self.formula(guard, i, env, assigned)), assigned

    def plain_guard(self, i):
        """Whether TLC reads i as one Boolean wherever it stands: a constant, a
        negation, a comparison, or a conjunction of such guards."""
        tag, v = self.node(i)
        if tag in ("Const", "Bool", "Not"):
            return True
        if tag == "Builtin":
            return v["op"] in ("Eq", "Neq", "In", "NotIn", "Subseteq")
        if tag == "Apply":
            return v["callee"].get("Std") in ("NaturalsLeq", "NaturalsGeq", "NaturalsLt", "NaturalsGt",
                                              "IntegersLeq", "IntegersGeq", "IntegersLt", "IntegersGt")
        if tag == "Junction":
            return v["kind"] == "And" and all(self.plain_guard(e) for e in v["items"])
        return False

    def state_quantifier(self, i, x, env, guard, assigned, action_conjunct):
        # A state-level \A or \E in an action. While a variable is unassigned
        # TLC's getNextStates walks it: \E as one arm per element, as it walks
        # \/, and \A as the conjunction of its bodies, so a disjunction in a
        # body is split there as anywhere else. Once every variable is
        # assigned it is one Boolean. An element outside a state-dependent
        # domain leaves \A unconstrained.
        if len(assigned) >= len(self.names):
            yield guard & self.boolean(self.formula(guard, i, env, assigned)), assigned
            return
        arms = [(g, scope) for _, g, scope in
                self.in_action(guard, lambda: list(self.bindings(x, env, assigned, multiple=True)))]
        if x["kind"] == "Exists":
            for g, scope in arms:
                yield from self.branches(x["body"], scope, False, guard & g, assigned,
                                         action_conjunct=action_conjunct)
            return

        # Every combination of one witness of each body, or of its absence,
        # in order. A state-level body assigns nothing, so each body is walked
        # once, under what the bodies before it have made TRUE, and the
        # combinations are built element by element.
        partials = [guard]
        for g, scope in arms:
            prior = self.b.false
            for partial in partials:
                prior |= partial
            factors = []
            for inner, updated in self.branches(x["body"], scope, False, prior & g, assigned,
                                                action_conjunct=action_conjunct):
                if len(updated) != len(assigned):
                    raise RuntimeError("a state-level universal body that assigns")
                factors.append(inner)
            factors.append(~g)
            following = []
            for partial in partials:
                for factor in factors:
                    both = partial & factor
                    if both == self.b.false:
                        continue
                    require(len(following) < 100000, "transition exceeds 100000 expanded action witnesses")
                    following.append(both)
            partials = following
        for partial in partials:
            yield partial, assigned

    def next_choices(self, domain):
        """The values `x' \\in domain` offers in an action, with Init's rules.

        Not a dialect hook: a dialect's Init enumeration is not assumed to
        hold for actions.
        """
        require(isinstance(domain, Members), "Next choice over a non-atomic set")
        require(domain.enumeration != Enumeration.UNPROVED,
                "Next membership may enumerate duplicate witnesses in a lazy set")
        self.comparable(domain)
        for key, included in domain.items():
            yield included, self.atom(key)

    def disjuncts(self, items):
        """The arms of a disjunction, with nested disjunctions read as their arms, as TLC walks them.

        SANY parses A \\/ B \\/ C as (A \\/ B) \\/ C (branches.rs `disjuncts`)."""
        out, stack = [], list(reversed(items))
        while stack:
            item = stack.pop()
            tag, x = self.node(item)
            if tag == "Junction" and x["kind"] == "Or":
                stack.extend(reversed(x["items"]))
            else:
                out.append(item)
        return out

    def one_path(self, i, depth=0):
        """Whether TLC's successor walk follows state formula i along one path (branches.rs `one_path`)."""
        if depth > 64 or self.ir["exprs"][i]["level"] not in ("Constant", "State"):
            return False
        tag, x = self.node(i)
        if tag in ("Bool", "Const", "Not", "Equiv") or (tag == "Var" and not x["primed"]):
            return True
        if tag == "FcnApply":
            # TLC evaluates a state variable's function as one value, but
            # walks the body of a function constructor as an action.
            ftag, f = self.node(x["fcn"])
            return ftag == "Var" and not f["primed"]
        if tag == "RecordSelect":
            # A field of such a value, as in Dir.Pending or Proc[p].Dirty.
            rtag, r = self.node(x["record"])
            return (rtag == "Var" and not r["primed"]) or (rtag == "FcnApply" and self.one_path(x["record"], depth + 1))
        if tag == "Builtin":
            return x["op"] in ("Eq", "Neq", "In", "NotIn", "Subseteq")
        if tag == "Junction":
            return x["kind"] == "And" and all(self.one_path(item, depth + 1) for item in x["items"])
        if tag == "Implies":
            return self.one_path(x[1], depth + 1)
        if tag == "Quant":
            return (x["kind"] == "Forall" and all(b["domain"] is not None for b in x["bounds"])
                    and self.one_path(x["body"], depth + 1))
        return False

    def initial_choices(self, domain):
        if isinstance(domain, FunctionSpace):
            # Every function of [S -> T], the first domain element varying slowest.
            keys = self.static_set(domain.domain)
            codomain = domain.codomain
            require(isinstance(codomain, Members), "Init choice over a function set with a non-atomic codomain")
            require(codomain.enumeration != Enumeration.UNPROVED,
                    "Init membership may enumerate duplicate witnesses in a lazy set")
            self.comparable(codomain)
            choices = [(self.atom(key), included) for key, included in codomain.items()]
            for combination in itertools.product(choices, repeat=len(keys)):
                included = self.b.true
                for _, when in combination:
                    included &= when
                yield included, Function(zip(keys, (value for value, _ in combination)))
            return
        if isinstance(domain, RecordSpace):
            # Every record of [f : S, ...], one witness each, the first field
            # varying slowest; each field offers what x \in S would.
            fields = []
            for name, values in domain.fields:
                choices = []
                for included, value in self.initial_choices(values):
                    require(len(choices) < 100000, "Init exceeds 100000 expanded witnesses")
                    choices.append((value, included))
                if not choices:
                    return
                fields.append((name, choices))
            for combination in itertools.product(*(choices for _, choices in fields)):
                included = self.b.true
                for _, when in combination:
                    included &= when
                yield included, Function(zip((name for name, _ in fields), (value for value, _ in combination)))
            return
        require(isinstance(domain, Members), "Init choice over a non-atomic set")
        require(domain.enumeration != Enumeration.UNPROVED,
                "Init membership may enumerate duplicate witnesses in a lazy set")
        self.comparable(domain)
        for key, included in domain.items():
            yield included, self.atom(key)

    def next_choices(self, domain):
        # getNextStates enumerates x' \in S with getInitStates's loop.
        require(isinstance(domain, Members), "Next choice over a non-atomic set")
        require(domain.enumeration != Enumeration.UNPROVED,
                "Next membership may enumerate duplicate witnesses in a lazy set")
        self.comparable(domain)
        for key, included in domain.items():
            yield included, self.atom(key)

    def action_alternatives(self, expr, env, init, guard, assigned):
        # Pure Boolean choices can be evaluated once or enumerated as multiple
        # witnesses depending on binding order and operator evaluation level.
        # Admit only alternatives that actually bind a state variable.
        for active, values in self.branches(expr, env, init, guard, assigned):
            require(len(values) > len(assigned), "choice without assignment in action guard")
            yield active, values

    def encode(self, assigned, guard=None):
        require(set(assigned) == set(self.names), "incomplete state assignment")
        out = {}

        def visit(schema, value, path):
            # Next's caller retains changed bits only. Reusing the exact
            # current-state value at this path is an identity assignment, even
            # for a shared subtree of a functional EXCEPT update.
            if guard is not None and value is schema:
                return
            if isinstance(schema, Function):
                require(
                    isinstance(value, Function) and schema.keys() == value.keys(), "function domain mismatch"
                )
                for k in schema:
                    visit(schema[k], value[k], (*path, k))
            elif isinstance(schema, Members):
                require(isinstance(value, Members), "expected a finite set")
                outside = {}
                for k in value:
                    if k in schema:
                        continue
                    bit = value[k] if guard is None or not self.refining else value[k] & guard
                    if bit == self.b.false:
                        continue
                    if k in self.whole_domains.get(path, ()):
                        if guard is None:
                            self.initial_missing.add((path, k))
                        else:
                            ident = (path, k)
                            self.missing[ident] = self.missing.get(ident, self.b.false) | bit
                    else:
                        outside[k] = bit
                self.layout_escape(path, outside, guard, "set assignment outside finite layout")
                for k in schema:
                    fields, _ = self.layout[(*path, k)]
                    out[fields[0].var] = value.get(k, self.b.false)
            elif isinstance(schema, Sequence):
                sequence = self.as_sequence(value)
                require(sequence is not None, "scalar assignment outside finite layout")
                sequence_field(schema, sequence, path)
            else:
                scalar_field(value, path)

        def scalar_field(value, path):
            fields, alphabet = self.layout[path]
            if isinstance(value, cudd.Function):
                # A Boolean expression assigned to a field over FALSE and TRUE.
                value = self.boolean_atom(value)
            require(isinstance(value, Atom), "scalar assignment outside finite layout")
            outside = {k: v for k, v in value.items() if k not in alphabet}
            self.layout_escape(path, outside, guard, "scalar assignment outside finite layout")
            for bit, var in enumerate(fields):
                out[var.var] = self.any(
                    value.get(k, self.b.false) for j, k in enumerate(alphabet) if j & (1 << bit)
                )

        def sequence_field(schema, sequence, path):
            # The length, and each position up to it; a position past the
            # length holds the first alternative, so a sequence has one
            # encoding. A longer sequence escapes as its tuple alternatives,
            # an element outside the layout as its one-element sequence.
            capacity = len(schema.slots)
            within, beyond = Atom(), Atom()
            for key, condition in sequence.length.items():
                fits = self.padding(key) or key[1] <= capacity
                (within if fits else beyond)[key] = condition
            # A length past the layout escapes as l copies of each element at
            # a position, where the length is l and the position holds it:
            # growing by them gives the length and every element, without
            # enumerating the sequences.
            outside = {}
            for key, condition in beyond.items():
                if condition == self.b.false:
                    continue
                for position in range(key[1]):
                    for element, holds in self.sequence_scalar(sequence.slots[position]).items():
                        both = condition & holds
                        if self.padding(element) or both == self.b.false:
                            continue
                        escape = ("tuple", (element,) * key[1])
                        outside[escape] = outside.get(escape, self.b.false) | both
            self.layout_escape(path, outside, guard, "scalar assignment outside finite layout")
            scalar_field(within, (*path, ("int", 0)))
            for position in range(capacity):
                reach = self.any(c for k, c in within.items() if not self.padding(k) and k[1] > position)
                short = self.any(c for k, c in within.items() if not self.padding(k) and k[1] <= position)
                field = (*path, ("int", position + 1))
                _, alphabet = self.layout[field]
                value, escaped = Atom(), {}
                if position < len(sequence.slots):
                    for key, condition in self.sequence_scalar(sequence.slots[position]).items():
                        holds = condition & reach
                        if key in alphabet:
                            value[key] = holds
                        elif holds != self.b.false:
                            escaped[("tuple", (key,))] = holds
                self.layout_escape(path, escaped, guard, "scalar assignment outside finite layout")
                value[alphabet[0]] = value.get(alphabet[0], self.b.false) | short
                scalar_field(value, field)

        for name, value in assigned.items():
            visit(self.state[name], value, (name,))
        return out

    def layout_escape(self, _path, outside, guard, reason):
        if not outside:
            return
        invalid = self.any(outside.values())
        if guard is None:
            require(invalid == self.b.false, reason)
        elif self.refining or self.defer_escapes:
            # Recorded, the sources are refused only once one is reached.
            self.invalid_sources |= guard & invalid
        else:
            # In an action, an alternative outside the layout matters only
            # where the witness's guard holds: elsewhere TLC never takes the
            # step, as in `count < 2 /\ count' = count + 1` at the bound.
            require(guard & invalid == self.b.false, reason)

    def decode(self, point):
        def scalar(key):
            if isinstance(key, str):
                return {"model": key}
            if key[0] == "boolean":
                return key[1]
            if key[0] == "record":
                return {"record": {n: scalar(v) for n, v in key[1]}}
            if key[0] == "subset":
                return {"set": [scalar(item) for item in key[1]]}
            if key[0] == "tuple":
                return {"seq": [scalar(item) for item in key[1]]}
            require(key[0] in ("string", "int"), "invalid encoded scalar in witness")
            return exact_integer(key[1]) if key[0] == "int" else key[1]

        def read(schema, path):
            if isinstance(schema, Function) and path in self.record_paths:
                return {"record": {k[1]: read(v, (*path, k)) for k, v in schema.items()}}
            if isinstance(schema, Function):
                return {"fcn": [[scalar(k), read(v, (*path, k))] for k, v in schema.items()]}
            if isinstance(schema, Members):
                return {"set": [scalar(k) for k in schema if point[self.layout[(*path, k)][0][0].var]]}
            if isinstance(schema, Sequence):
                length = code_key((*path, ("int", 0)))
                require(not self.padding(length) and length[1] <= len(schema.slots),
                        "invalid encoded scalar in witness")
                return {"seq": [scalar(code_key((*path, ("int", n)))) for n in range(1, length[1] + 1)]}
            return scalar(code_key(path))

        def code_key(path):
            fields, alphabet = self.layout[path]
            return alphabet[sum(1 << i for i, bit in enumerate(fields) if point[bit.var])]

        return {name: read(self.state[name], (name,)) for name in self.names}

    def witness(self, layers, target, ending):
        path = []
        for depth in reversed(range(len(layers))):
            point = self.b.pick(target, care_vars=set(self.variables))
            path.append({"values": self.decode(point)})
            if depth:
                cube = self.b.cube(point)
                for guard, updates in self.actions:
                    pred = cube
                    for rel, _, rename in reversed(updates):
                        pred = cudd.and_exists(
                            self.b.let({v: k for k, v in rename.items()}, pred), rel, list(rename)
                        )
                    target = layers[depth - 1] & self.constraint & guard & pred
                    if target != self.b.false:
                        break
                require(target != self.b.false, "missing predecessor")
        return dict(format="dive-trace", version=1, variables=self.names, states=path[::-1], ending=ending)

    def same_encoding_and_admission(self, other):
        # The same manager makes equality of Boolean functions exact. Layout
        # includes concrete paths and enum encodings, even on unused fields.
        return (
            self.b is other.b
            and self.types == other.types
            and self.layout == other.layout
            and self.names == other.names
            and self.invalid_sources == other.invalid_sources
            and getattr(self, "invariant_partials", {}) == getattr(other, "invariant_partials", {})
            and getattr(self, "action_partials", {}) == getattr(other, "action_partials", {})
            and self.constraint == other.constraint
            and self.initial == other.initial
            and self.roles == other.roles
            and self.symmetry == other.symmetry
        )

    def same_relation(self, other):
        return (self.same_encoding_and_admission(other)
                and self.initial_generated == other.initial_generated
                and self.effects == other.effects)

    def recheck_effects(self, previous, reached, generated):
        """Preserve distances when changed edges stutter or land in an admitted root."""
        generated += self.initial_generated - previous.initial_generated
        if self.effects == previous.effects:
            return generated

        # An effect is a deterministic simultaneous assignment. For each edited
        # assignment, compare the union of enabling guards on reachable sources.
        # Self-loops and edges into Init never precede a shortest path to a new state.
        removed = previous.effects - self.effects
        added = self.effects - previous.effects
        for update, removed_guard, added_guard in self.changed_guards(previous):
            changed = reached & (removed_guard | added_guard)
            if changed == self.b.false or not any(
                changed & ~self.b.var(bit).equiv(value) != self.b.false for bit, value in update
            ):
                continue
            # Substitute simultaneously into the root predicate. Every changed
            # edge from the remaining sources must leave its own source fixed.
            roots = self.initial & self.constraint
            nonroot = changed & ~self.b.let(dict(update), roots)
            if any(nonroot & ~self.b.var(bit).equiv(value) != self.b.false for bit, value in update):
                raise ChangedRelation

        # Duplicate witnesses can change the generated count even when every
        # destination is identical. Symmetry counts representative outdegrees.
        if self.symmetry:
            return self.counts(reached, True, self.initial_generated)[1]
        for sign, effects in ((-1, removed), (1, added)):
            for (guard, _), multiplicity in effects.items():
                generated += sign * multiplicity * self.state_count(reached & guard)
        return generated

    def changed_guards(self, previous):
        """Compare enabling sets per deterministic update, independently of witness count."""
        # This revision's effects first, then the previous one's, each in witness order.
        affected = dict.fromkeys(
            update for effects, other in ((self.effects, previous.effects), (previous.effects, self.effects))
            for key in effects if key not in other for update in key[1:]
        )

        def enabled(effects):
            guards = dict.fromkeys(affected, self.b.false)
            for guard, update in effects:
                if update in guards:
                    guards[update] |= guard
            return guards

        before, after = enabled(previous.effects), enabled(self.effects)
        for update in affected:
            yield update, before[update] & ~after[update], after[update] & ~before[update]

    def layer_delta(self, previous):
        removed, added = [], []
        for update, old, new in self.changed_guards(previous):
            if old != self.b.false:
                removed.append((old, previous.effect_parts[update]))
            if new != self.b.false:
                added.append((new, self.effect_parts[update]))
        return removed, added

    def violations(self, states):
        admitted = states & self.constraint
        missing = {key for key, predicate in self.missing.items() if (admitted & predicate) != self.b.false}
        if missing:
            raise Grow(missing)
        require(admitted & self.invalid_sources == self.b.false,
                "reachable source emits an assignment outside finite layout")
        # TLC fails on a partial operator in a state's invariants before it
        # judges them, and finds an invariant violation before it evaluates
        # the actions; those come before a deadlock.
        self.check_invariant_partials(states)
        found = False
        for name, prop in self.properties:
            if states & ~prop != self.b.false:
                found = True
                yield dict(kind="invariant", name=name), ~prop
        if not found:
            self.check_action_partials(admitted)
        if self.doc["check_deadlock"]:
            bad = self.constraint & ~self.any(g for g, _ in self.actions)
            if states & bad != self.b.false:
                # TLC reads a successor's invariants while it still expands
                # these states, so an evaluation error there and the deadlock
                # come in its search order, which is not ported.
                if getattr(self, "invariant_partials", {}):
                    self.check_invariant_partials(
                        self.any(self.image(admitted, g, u) for g, u in self.actions))
                yield dict(kind="deadlock"), bad

    def image(self, states, guard, updates):
        result = states & guard
        for relation, old, rename in updates:
            result = self.b.let(rename, cudd.and_exists(result, relation, old))
        return result

    def deletion_region(self, previous):
        """A forward-closed region containing every removed transition's target."""
        fixed = None
        for update, guard, _ in self.changed_guards(previous):
            if guard == self.b.false:
                continue
            assignment = dict(update)
            candidates = (guard.support | assignment.keys()) if fixed is None else fixed.keys()
            common = {}
            for bit in candidates:
                after = assignment.get(bit, self.b.var(bit))
                value = guard & ~after == self.b.false
                if (value or guard & after == self.b.false) and (fixed is None or fixed[bit] == value):
                    common[bit] = value
            fixed = common
            if not fixed:
                break
        while fixed:
            region = self.b.cube(fixed)
            unstable = set()
            for guard, update in previous.effects:
                changed = [(bit, expr) for bit, expr in update if bit in fixed and bit not in unstable]
                if not changed:
                    continue
                active = region & guard
                for bit, expr in changed:
                    if active & (~expr if fixed[bit] else expr) != self.b.false:
                        unstable.add(bit)
            if not unstable:
                # Only these retained action guards can carry an unaffected
                # source across the boundary. The assignments are simultaneous.
                incoming = []
                outside = ~region
                for guard, update in self.effects:
                    if not any(bit in fixed for bit, _ in update):
                        continue
                    crossing = outside & guard & self.b.let(dict(update), region)
                    if crossing != self.b.false:
                        incoming.append((crossing, self.effect_parts[update]))
                return region, incoming
            for bit in unstable:
                del fixed[bit]
        return self.b.true, []

    def recheck_refined(self, previous, keep_layers=False):
        if previous is None:
            if keep_layers:
                return self.check_refined_layers(None)
            return self.refined_reachability()
        if (not hasattr(previous, "refined_result") or not self.same_encoding_and_admission(previous)
                or self.whole_domains != previous.whole_domains
                or self.missing != previous.missing):
            # Release the old closure before exploring a different relation.
            raise ChangedRelation

        reached, depth, distinct, generated = previous.refined_result
        try:
            generated = self.recheck_effects(previous, reached, generated)
        except ChangedRelation:
            if keep_layers and getattr(previous, "complete", None) is not None:
                return self.check_refined_layers(previous)
            raise
        # Core reads the invariants of Init, the reached states and every
        # emission, excluded ones too, where a recorded partial operator can
        # fail; the layered search refuses or reports in its order.
        if getattr(self, "invariant_partials", {}) and (
                self.meets_invariant_partials(self.initial | reached)
                or any(self.meets_invariant_partials(self.image(reached, guard, parts))
                       for guard, parts in self.actions)):
            return self.check()
        proved = {prop for _, prop in previous.properties}
        added = [prop for _, prop in self.properties if prop not in proved]
        if added:
            # Excluded Init and emissions are subject to invariants, even though
            # they do not enter the reached set or contribute outgoing actions.
            bad = ~self.conjunction(added)
            if ((self.initial | reached) & bad != self.b.false
                    or any(self.image(reached, guard, parts) & bad != self.b.false
                           for guard, parts in self.actions)):
                return self.check()
        if self.doc["check_deadlock"] and (not previous.doc["check_deadlock"] or self.effects != previous.effects):
            enabled = self.any(guard for guard, _ in self.actions)
            if reached & ~enabled != self.b.false:
                return self.check()
        self.refined_result = reached, depth, distinct, generated
        if keep_layers and previous.complete is not None:
            all_states, layers, _, _ = previous.complete
            self.complete = all_states, layers, distinct, generated
        return self.success(depth, reached, distinct, generated, True), None

    def check_refined_layers(self, previous):
        row, trace = self.check(previous, collect_cycles=True)
        if trace is None:
            all_states, _, distinct, generated = self.complete
            self.refined_result = all_states & self.constraint, row["depth"], distinct, generated
        return row, trace

    def refined_reachability(self):
        """Check all emissions, retaining just admitted states during the first pass."""
        reached = frontier = self.initial & self.constraint
        if any(self.violations(self.initial)):
            return self.check()
        invariant = self.conjunction(prop for _, prop in self.properties)
        depth = 0
        while frontier != self.b.false:
            gc.collect()
            depth += 1
            if any(self.violations(frontier)):
                return self.check()
            successors = self.b.false
            for guard, parts in self.actions:
                emitted = self.image(frontier, guard, parts)
                # Core reads the invariants of every emission, excluded ones too;
                # the layered search refuses or reports in its order.
                if emitted & ~invariant != self.b.false or self.meets_invariant_partials(emitted):
                    # Repeat with ordered layers for an independently replayed shortest witness.
                    return self.check()
                successors |= emitted & self.constraint
            frontier = successors & ~reached
            reached |= frontier
        distinct, generated = self.counts(reached, self.symmetry, self.initial_generated)
        depth = max(depth, 1)
        self.refined_result = reached, depth, distinct, generated
        return self.success(depth, reached, distinct, generated, False), None

    def check(self, previous=None, collect_cycles=False):
        self.complete = None
        if previous is not None and previous.complete is not None and self.same_relation(previous):
            reached, layers, distinct, generated = previous.complete
            if any(self.violations(reached)):
                for depth, layer in enumerate(layers, 1):
                    for ending, bad in self.violations(layer):
                        return self.failure(layers[:depth], layer & bad, ending, reused=True)
            self.complete = previous.complete
            return self.success(self.depth(layers), reached & self.constraint, distinct, generated, True), None

        old_layers = ()
        region = self.b.true
        incoming = []
        if previous is not None and previous.complete is not None and self.same_encoding_and_admission(previous):
            old_layers = previous.complete[1]
            removed, added = self.layer_delta(previous)

        reached = frontier = self.initial
        layers = []
        reused_images = 0
        while frontier != self.b.false:
            if collect_cycles:
                gc.collect()
            layers.append(frontier)
            for ending, bad in self.violations(frontier):
                row, trace = self.failure(layers, frontier & bad, ending, reused=False)
                if reused_images:
                    row["reused_layer_images"] = reused_images
                return row, trace
            # Include excluded emissions in the witness layers but never expand them.
            sources = frontier & self.constraint
            if old_layers and region == self.b.true:
                # A deleted edge into an earlier layer cannot remove a shortest path.
                if all(self.image(sources, guard, parts) & ~reached == self.b.false
                       for guard, parts in removed):
                    next_old = old_layers[len(layers)] if len(layers) < len(old_layers) else self.b.false
                    extra = self.any(self.image(sources, guard, parts) for guard, parts in added)
                    if not removed:
                        # Every old layer is reachable by its old depth. Earlier
                        # arrivals and new states need their full outgoing image;
                        # the other old edges already lead into reached or next_old.
                        early = sources & ~old_layers[len(layers) - 1]
                        if early != self.b.false:
                            extra |= self.any(self.image(early, guard, parts) for guard, parts in self.actions)
                    frontier = (next_old | extra) & ~reached
                    reached |= frontier
                    reused_images += 1
                    if len(layers) == len(old_layers) or (removed and frontier != next_old):
                        old_layers = ()
                    continue
                if removed and not added:
                    region, incoming = self.deletion_region(previous)
                    if previous.complete[0] & ~region == self.b.false:
                        region = self.b.true
                if region == self.b.true:
                    old_layers = ()
            if region != self.b.true:
                # No changed edge can enter the complement and neither old
                # nor surviving paths can leave the region. Consequently the
                # old shortest layers outside the region are still exact.
                index = len(layers)
                outside_next = (old_layers[index] & ~region
                                if index < len(old_layers) else self.b.false)
                inside = sources & region
                successors = self.any(self.image(inside, g, update) for g, update in self.actions) if inside != self.b.false else self.b.false
                successors |= self.any(self.image(sources, g, update) for g, update in incoming)
                frontier = (outside_next | successors) & ~reached
                reached |= frontier
                if outside_next != self.b.false:
                    reused_images += 1
                continue
            # All earlier admitted layers have been expanded under this relation.
            # Their successors are already in reached. Either BDD therefore
            # yields exactly the same next frontier after subtracting reached.
            admitted = reached & self.constraint
            if admitted.dag_size < sources.dag_size:
                sources = admitted
            successors = self.b.false
            for guard, updates in self.actions:
                successors |= self.image(sources, guard, updates)
            frontier = successors & ~reached
            reached |= frontier
        distinct, generated = self.counts(reached & self.constraint, self.symmetry, self.initial_generated)
        self.complete = reached, layers, distinct, generated
        row = self.success(self.depth(layers), reached & self.constraint, distinct, generated, False)
        if reused_images:
            row["reused_layer_images"] = reused_images
        return row, None

    def depth(self, layers):
        return max(1, len(layers) - int(layers[-1] & self.constraint == self.b.false))

    def failure(self, layers, target, ending, reused):
        verdict = "deadlock" if ending["kind"] == "deadlock" else "invariant-violation"
        return dict(verdict=verdict, depth=len(layers), ending=ending, reused=reused), self.witness(
            layers, target, ending
        )

    def success(self, depth, reached, distinct, generated, reused):
        return dict(
            verdict="success",
            distinct=distinct,
            generated=generated,
            depth=depth,
            reused=reused,
            reachable_bdd_nodes=reached.dag_size,
            invariants=[n for n, _ in self.properties],
        )


def finite_group(declaration):
    """Verify the exporter's complete permutation set and select generators."""
    atoms = tuple(declaration["atoms"])
    require(1 < len(atoms) <= 6 and len(set(atoms)) == len(atoms), "expected 2 to 6 distinct symmetry atoms")
    identity = tuple(range(len(atoms)))
    group = {identity, *map(tuple, declaration["maps"])}
    require(all(sorted(perm) == list(identity) for perm in group), "invalid finite permutation")
    generators = []
    subgroup = {identity}
    for perm in sorted(group):
        if perm in subgroup:
            continue
        generators.append(perm)
        pending = list(subgroup)
        while pending:
            current = pending.pop()
            for generator in generators:
                composed = tuple(generator[i] for i in current)
                require(composed in group, "configured permutations do not form a group")
                if composed not in subgroup:
                    subgroup.add(composed)
                    pending.append(composed)
    return atoms, sorted(group), generators


def rename_value(value, mapping):
    # Raw strings denote model values. TLA+ strings, integers, Booleans and
    # padding have type tags and stay fixed. Record field names are TLA+
    # strings. A subset would need its canonical order again; only the
    # property proofs, which drop the symmetry, build one.
    if isinstance(value, str):
        return mapping.get(value, value)
    if value[0] == "record":
        return ("record", tuple((field, rename_value(item, mapping)) for field, item in value[1]))
    if value[0] == "tuple":
        return ("tuple", tuple(rename_value(item, mapping) for item in value[1]))
    require(value[0] in ("string", "int", "boolean", "padding"), "symmetry on set-valued scalars")
    return value


class PermutedModel(SourceModel):
    """Act on complete encoded values when swapping simple index bits is insufficient."""

    defers_partials = False

    def __init__(self, doc, type_invariant, manager, order_by_path, single_partition, learned):
        atoms, group, generators = finite_group(doc["symmetry"])
        mappings = {perm: dict(zip(atoms, (atoms[i] for i in perm))) for perm in group}
        if learned is not None:
            # Every retained network member needs all its images. An actual
            # emission outside the retained domain still forces another pass.
            learned = {(path, rename_value(key, mapping))
                       for path, key in learned for mapping in mappings.values()}
        # Bind the labeled program. Expose quotient counts only after proving
        # that each generator preserves initial states, obligations and edges.
        super().__init__({**doc, "symmetry": None}, type_invariant, manager, order_by_path,
                         single_partition, learned, table_order=None)
        self.symmetry = True
        self.doc = doc
        for perm in generators:
            for bound in self.types.values():
                self.verify_domain(bound, mappings[perm])
            for original in self.whole_domains.values():
                self.verify_domain(PowerSet(original), mappings[perm])
        self.permutations = {perm: self.bit_permutation(mapping) for perm, mapping in mappings.items()}
        for perm in generators:
            inverse = tuple(perm.index(i) for i in range(len(perm)))
            self.verify_generator(self.permutations[perm], self.permutations[inverse])

    def verify_domain(self, bound, mapping):
        # A function with an empty set as its only possible output has no
        # encoded bits. Its domain keys still form part of every concrete state.
        if isinstance(bound, FunctionSpace):
            self.verify_domain(bound.codomain, mapping)
        values = bound.domain if isinstance(bound, (FunctionSpace, PowerSet)) else bound
        keys = set(self.static_set(values))
        require({rename_value(key, mapping) for key in keys} == keys,
                "asymmetric finite index domain or scalar alphabet")

    def bit_permutation(self, mapping):
        """Map each output coordinate to its Boolean function of the original state."""
        renamed = {}
        for path, (bits, choices) in self.layout.items():
            dest = (path[0], *(rename_value(key, mapping) for key in path[1:]))
            require(dest in self.layout, "finite coordinate domain is not closed under symmetry")
            other, alternatives = self.layout[dest]
            require(len(bits) == len(other), "unequal permuted scalar widths")
            new_bits = bits
            if choices is not None:
                keys = tuple(rename_value(key, mapping) for key in choices)
                require(alternatives is not None and set(keys) == set(alternatives),
                        "finite scalar alphabet is not closed under symmetry")
                if keys != alternatives:
                    positions = {key: index for index, key in enumerate(alternatives)}
                    values = [self.encoding(bits, i) for i in range(len(keys))]
                    new_bits = [self.any(value for key, value in zip(keys, values)
                                         if positions[key] & (1 << bit)) for bit in range(len(bits))]
            else:
                require(alternatives is None, "unequal permuted field types")
            renamed.update((target.var, expr) for target, expr in zip(other, new_bits) if target != expr)
        return renamed

    def verify_generator(self, forward, reverse):
        def back(expr):
            return self.b.let(reverse, expr) if reverse else expr

        # Init, the constraint, the invariants and the witnesses' guards are
        # compared on the legal states, where no field holds a padding code: no search reaches the
        # others, and a reading there, such as f[x] for a padding code of x,
        # need not be symmetric. The generator must map the legal states onto
        # themselves, so the comparison covers every state it can move.
        legal = self.legal_codes()
        require(back(legal) == legal, "a symmetry generator that moves a padding code")
        require(all(back(p) & legal == p & legal
                    for p in (self.initial, self.constraint, *(prop for _, prop in self.properties))),
                "asymmetric Init, constraint or invariant")
        after = Counter()
        for (guard, update), multiplicity in self.effects.items():
            change = dict(update)
            conjugate = {}
            for name in self.variables:
                # The renamed update is P o Update o P^-1. A coordinate
                # independent of the changed fields maps to itself.
                coordinate = forward.get(name)
                if coordinate is None:
                    if name not in change:
                        continue
                    value = back(change[name])
                elif coordinate.support & change.keys():
                    value = back(self.b.let(change, coordinate))
                else:
                    continue
                if value != self.b.var(name):
                    conjugate[name] = value
            renamed = back(guard) & legal
            if renamed != self.b.false:
                after[(renamed, frozenset(conjugate.items()))] += multiplicity
        # The witnesses are compared on the legal states too: a guard such as
        # f[x] < 2 reads f at a padding code of x outside them.
        before = Counter()
        for (guard, update), multiplicity in self.effects.items():
            if guard & legal != self.b.false:
                before[(guard & legal, update)] += multiplicity
        require(after == before, "asymmetric action witnesses")

    def counts(self, states, symmetry, initial_generated=1):
        if not symmetry:
            return super().counts(states, False, initial_generated)
        distinct = generated = 0
        for rename in self.permutations.values():
            # Intersect each fixed-coordinate equation with reachable states
            # immediately. The unrestricted equality can be exponentially larger.
            subset = states
            for name, value in rename.items():
                subset &= self.b.var(name).equiv(value)
                if subset == self.b.false:
                    break
            distinct += self.state_count(subset)
            generated += sum(self.state_count(subset & guard) for guard, _ in self.actions)
        size = len(self.permutations)
        require(not distinct % size and not generated % size, "incomplete symmetry orbits")
        return distinct // size, initial_generated + generated // size

    def same_encoding_and_admission(self, other):
        return (isinstance(other, PermutedModel) and self.permutations == other.permutations
                and super().same_encoding_and_admission(other))


def bind_source_model(doc, type_invariant, manager, order_by_path, single_partition, learned, direct_induction=False,
                      defer_escapes=False):
    args = (doc, type_invariant, manager, order_by_path, single_partition, learned)
    try:
        # Direct induction never stores breadth-first layers, counts the
        # graph, transfers a positional predicate or reconstructs a word.
        # Keep those paths and refined/compound symmetry on their own bounds.
        direct = direct_induction and learned is None
        return SourceModel(*args, table_order="outer" if direct_induction else "inner",
                           state_bit_limit=2048 if direct else 512, defer_escapes=defer_escapes)
    except NeedsValuePermutation:
        return PermutedModel(*args)


class RefinementWorker:
    """One request at a time; only a completed successful pass keeps its manager."""

    def __init__(self, args):
        flags = ["-Es"] if sys.flags.ignore_environment else []
        options = {**vars(args), "keep_refined_layers": bool(args.recheck), "recheck": [], "trace": None, "domain_pass": True}
        self.command = [sys.executable, *flags, __file__, json.dumps(options)]
        self.child = None

    def close(self):
        if self.child is not None:
            # EOF releases any saved proof. The global supervisor owns cancellation.
            with suppress(BrokenPipeError):
                self.child.stdin.close()
            self.child.stdout.close()
            status = self.child.wait()
            size = self.errors.seek(0, 2)
            self.errors.seek(max(size - 500, 0))
            diagnostic = self.errors.read().decode(errors="replace").strip()
            self.errors.close()
            self.child = None
            return status, diagnostic
        return 0, ""

    def request(self, module, config, learned):
        if self.child is None:
            self.errors = tempfile.TemporaryFile()
            try:
                self.child = subprocess.Popen(self.command, stdin=subprocess.PIPE,
                                              stdout=subprocess.PIPE, stderr=self.errors, text=True)
            except BaseException:
                self.errors.close()
                raise
        with suppress(BrokenPipeError):
            self.child.stdin.write(json.dumps([module, config, list(learned.values())]) + "\n")
            self.child.stdin.flush()
        line = self.child.stdout.readline()
        reply = None
        if line.endswith("\n"):
            with suppress(json.JSONDecodeError):
                reply = json.loads(line)
        if isinstance(reply, dict) and reply.get("verdict") == "success" and isinstance(reply.get("domain_members"), list):
            return 0, reply, ""
        # Growth, relation changes, validated failures and errors terminate the pass.
        status, diagnostic = self.close()
        return status, reply, diagnostic


def refine_one(args, worker, module, config, hints, trace, last):
    started = time.monotonic()
    learned = hints.copy()
    discarded_hints = False
    for attempt in itertools.count(1):
        resident = worker.child is not None
        status, row, diagnostic = worker.request(module, config, learned)
        if status == 0 and last:
            status, diagnostic = worker.close()
            if status != 0:
                row = None
        if status == 7 and resident:
            # Retry the edited relation with hints but without the old manager.
            continue
        native_oom = status == 1 and args.max_memory and "out of memory" in diagnostic.lower()
        if (hints or resident) and not discarded_hints and (status < 0 or status in (2, 4) or native_oom):
            learned.clear()
            discarded_hints = True
            continue
        if status < 0:
            raise Stopped(f"refinement worker terminated by signal {-status}: {diagnostic}")
        if status == 6:
            if not isinstance(row, list) or not row:
                raise RuntimeError("invalid domain growth response from refinement worker")
            added = False
            for item in row:
                key = json.dumps(item)
                if key not in learned:
                    learned[key] = item
                    added = True
            require(added, "no progress refining finite set domains")
            if len(learned) > 512 and hints and not discarded_hints:
                learned.clear()
                discarded_hints = True
                continue
            require(len(learned) <= 512, "refined set domains exceed 512 state bits")
            continue
        if status == 1:
            if native_oom:
                raise Stopped("refinement worker exhausted memory during native allocation")
            raise RuntimeError("native refinement worker exited before returning a check result")
        if status == 4 and not isinstance(row, dict):
            raise Stopped("refinement worker stopped before reporting its result")
        if status not in (0, 2, 3, 4, 11) or not isinstance(row, dict):
            raise RuntimeError(f"refinement worker ended without a result (exit {status})")
        if status == 0 and (row.get("verdict") != "success" or not isinstance(row.get("domain_members"), list)):
            raise RuntimeError("refinement worker ended without a completed closure")
        if status == 11:
            if row.get("trace_validated") is not True or not isinstance(row.get("trace"), dict):
                raise RuntimeError("refinement worker ended without a validated witness")
            # Publish only after the validating worker exited successfully. A partial
            # response or failed warm attempt must never overwrite a user's trace.
            if trace:
                induction.write_atomic(Path(trace), (json.dumps(row.pop("trace")) + "\n").encode())
                row["trace_file"] = trace
        selected = row.pop("domain_members", None)
        current = {} if selected is None else {json.dumps(item): item for item in selected}
        row.update(module=module, config=config, refinement_rounds=attempt,
                   learned_members=len(learned) if selected is None else len(current),
                   initial_hint_members=0 if discarded_hints else len(hints.keys() & current.keys()),
                   seconds=round(time.monotonic() - started, 6))
        print(json.dumps(profiled(row)), flush=True)
        return (1 if status == 11 else status), current


def refined_search(args):
    require(not (args.verify_predicate or args.prove_inductive or args.write_predicate),
            "set-domain refinement supports reachability and validated traces")
    hints = {}
    violated = False
    worker = RefinementWorker(args)
    try:
        revisions = [(args.module, args.config), *args.recheck]
        for index, (module, config) in enumerate(revisions, 1):
            status, members = refine_one(args, worker, module, config, hints,
                                         None if violated else args.trace, index == len(revisions))
            if status not in (0, 1):
                return status
            violated |= status == 1
            hints = members if status == 0 else {}
    finally:
        worker.close()
    return int(violated)


def run(args):
    limit_memory(args.max_memory)
    if getattr(args, "property_proof", None):
        from property_proof import check_properties
        return check_properties(args)
    if args.refine_domains and not getattr(args, "domain_pass", False):
        return refined_search(args)
    if args.refine_domains:
        # CUDD returns an unreferenced result before dd allocates its Python
        # wrapper. Collect cyclic compiler objects only between native calls.
        # Refcounting stays active throughout this single-pass worker.
        gc.disable()

        def key(obj):
            return tuple(map(key, obj)) if isinstance(obj, list) else obj

        def requests():
            for line in sys.stdin:
                module, config, coordinates = json.loads(line)
                yield module, config, set(map(key, coordinates))

        return check_in_manager(args, requests())
    revisions = [(module, config, None) for module, config in [(args.module, args.config), *args.recheck]]
    if args.verify_predicate or args.prove_inductive:
        for revision in revisions:
            status = check_in_manager(args, [revision])
            if status:
                return status
        return 0
    return check_in_manager(args, revisions)


def check_in_manager(args, revisions):
    # Release cyclic Python node wrappers while their native manager is still alive.
    # Bind the first input before allocating CUDD so a frontend refusal survives
    # small resource limits. This owner outlives every Python node wrapper.
    owner = []
    try:
        return check_revisions(args, revisions, owner)
    finally:
        gc.collect()


def validate_finding(args, module, config, row, trace, save_trace):
    raw = json.dumps(trace)
    validated = run_helper(
        [
            args.dive,
            "validate-trace",
            module,
            "--trace",
            "/dev/stdin",
            "--config",
            config,
            *replay_options(),
            "--output",
            "json",
        ],
        "Dive trace validator",
        args.max_memory,
        input=raw,
    )
    require(
        validated.returncode == 0 and json.loads(validated.stdout)["result"] == "valid",
        "independent trace validation failed: " + validated.stdout[-1500:],
    )
    row["trace_validated"] = True
    if args.trace and save_trace:
        induction.write_atomic(Path(args.trace), (raw + "\n").encode("utf-8"))
        row["trace_file"] = str(args.trace)
    else:
        row["trace"] = trace


def whole_layout(doc, named, eligible):
    """The whole-values layout when the bit-level bind refuses or defers an escape.

    The named layout invariant if it has a record layout, or else the first
    configured invariant with one, with the chosen name when none was named;
    None when the route does not apply.
    """
    from finite_values import whole_record_layout
    if not eligible:
        return None
    if named is None and any(name == "TypeInvariant" for name, _ in doc["invariants"]):
        named = "TypeInvariant"
    if named is not None:
        layout = [expr for name, expr in doc["invariants"] if name == named]
        if len(layout) != 1 or not whole_record_layout(doc, layout[0]):
            return None
        return layout[0], None
    # The first configured invariant with a record layout.
    for name, expr in doc["invariants"]:
        if whole_record_layout(doc, expr):
            return expr, name
    return None


def check_revisions(args, revisions, owner):
    previous = None
    previous_whole = None
    # The invariant the last revision chose as its layout, when none was
    # named and no TypeInvariant is configured.
    layout_name = None
    violated = False
    for module, config, learned in revisions:
        start = time.monotonic()
        exported = run_helper([args.exporter, module, config], "Dive frontend", args.max_memory)
        require(exported.returncode == 0, "Dive frontend: " + exported.stderr.strip())
        doc = json.loads(exported.stdout)
        if not owner:
            owner.append(cudd.BDD(memory_estimate=512 << 20))
        # The representation that did the previous successful check owns its BDD nodes.
        model = None
        whole = False
        cached = None
        eligible = not any((args.refine_domains, args.order_by_path,
                            args.single_partition, args.prove_inductive))
        try:
            # Every check below conjoins invalid_sources: the search and
            # induction through violations().
            model = bind_source_model(
                doc, args.type_invariant, owner[0], args.order_by_path, args.single_partition,
                learned, direct_induction=args.prove_inductive and not args.verify_predicate,
                defer_escapes=True,
            )
            found = None
            # A bind that deferred an escape takes the whole-values route
            # where that route took the refused bind before.
            if not model.refining and model.invalid_sources != model.b.false:
                found = whole_layout(doc, args.type_invariant, eligible)
        except Unsupported:
            found = whole_layout(doc, args.type_invariant, eligible)
            if found is None:
                raise
        if found is None:
            # A revision laid out by another invariant starts afresh.
            if model.layout_name != layout_name:
                previous = None
            layout_name = model.layout_name
            previous_whole = None
        else:
            from finite_values import FiniteValueModel
            expr, chosen = found
            if chosen != layout_name:
                previous_whole = None
            layout_name = chosen
            whole = True
            if previous_whole is not None:
                cached = previous_whole.recheck_invariants(doc, expr)
            previous = None
            if cached is not None:
                model = previous_whole
            else:
                previous_whole = None
                model = FiniteValueModel(doc, expr)
        if args.verify_predicate or args.prove_inductive:
            if whole:
                failed, authorized = model.verify_predicate(args.verify_predicate, args.exporter)
            else:
                states = (
                    induction.load(Path(args.verify_predicate), model)
                    if args.verify_predicate
                    else model.conjunction(prop for _, prop in model.properties)
                )
                failed = induction.verify(model, states)
            row = dict(
                format="dive-symbolic-report-v1",
                module=str(module),
                config=str(config),
                proof="inconclusive" if failed else "inductive-safety",
                failed_obligation=failed,
                seconds=round(time.monotonic() - start, 6),
            )
            if whole:
                row.update(encoding="whole-values", authorized_closure=authorized)
            if layout_name is not None:
                row["layout"] = "invariant:" + layout_name
            print(json.dumps(profiled(row)), flush=True)
            if failed:
                return 2
            continue
        if cached is not None:
            row, trace = cached, None
        elif whole:
            row, trace = model.check(None, retain=bool(args.recheck or args.write_predicate))
        elif args.refine_domains:
            row, trace = model.recheck_refined(previous, getattr(args, "keep_refined_layers", False))
        else:
            row, trace = model.check(previous)
        if args.refine_domains:
            # Private child-to-parent payload. Retire stale coordinates on each edit.
            row["domain_members"] = sorted(
                ((path, k) for path in model.whole_domains for k in model.types[path[0]].domain),
                key=repr,
            )
        if args.write_predicate:
            if whole and model.completed is not None:
                model.save_predicate(args.write_predicate, args.exporter)
            elif not whole and model.complete is not None:
                induction.store(Path(args.write_predicate), model, model.complete[0])
        if trace is not None:
            validate_finding(args, module, config, row, trace, not violated)
            violated = True
        if layout_name is not None:
            row["layout"] = "invariant:" + layout_name
        row.update(format="dive-symbolic-report-v1", module=str(module), config=str(config))
        row["seconds"] = round(time.monotonic() - start, 6)
        print(json.dumps(profiled(row)), flush=True)
        if args.refine_domains and trace is not None:
            return 1
        previous = None if whole else model
        previous_whole = model if whole and trace is None else None
        if args.refine_domains:
            gc.collect()
    return int(violated)


def main():
    try:
        return run(argparse.Namespace(**json.loads(sys.argv[1])))
    except ChangedRelation:
        print("null", flush=True)
        return 7
    except Grow as growth:
        extra, = growth.args
        print(json.dumps(sorted(extra, key=repr)), flush=True)
        return 6
    except Stopped as err:
        print(json.dumps(profiled(dict(verdict="stopped", reason=str(err)))), flush=True)
        return 4
    except MemoryError:
        print(json.dumps(profiled(dict(verdict="stopped", reason="memory exhausted"))), flush=True)
        return 4
    except (Unsupported, ValueError, KeyError, IndexError, TypeError, OSError, RecursionError) as err:
        print(json.dumps(profiled(dict(verdict="unsupported", reason=str(err)))), flush=True)
        return 2
    except Exception as err:
        # An internal or CUDD failure can never publish a safety verdict.
        print(json.dumps(profiled(dict(verdict="error", reason=f"{type(err).__name__}: {err}"))), flush=True)
        return 3


if __name__ == "__main__":
    status = main()
    # CUDD can call exit(1) on allocation failure, bypassing Python. Reserve a
    # private process status for a validated violation that reached main().
    sys.exit(11 if status == 1 else status)
