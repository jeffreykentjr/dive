"""Prove one configured invariant using finite closure and isolated integer counters."""

from dataclasses import dataclass
import gc
import itertools
import math
import json
from pathlib import Path
import time

from dd import cudd
from engine import (Atom, Enumeration, Function, FunctionSpace, Members, PowerSet, RecordSpace, SeqSpace,
                    Sequence, SourceModel, Unsupported, exact_integer, require)
import induction
import obligation_receipt
from worker_process import profiled, run_helper


@dataclass(frozen=True)
class IntegerUpdate:
    relative: bool
    value: int


class PropertyModel(SourceModel):
    """Each projected counter is an independent, total integer recurrence."""

    cluster_record_fields = True

    def __init__(self, doc, layout, prop, manager, inferred=None):
        selected = [(name, body) for name, body in doc["invariants"] if name == prop]
        require(len(selected) == 1, "expected one configured invariant named " + prop)
        # This proof checks the labeled relation. Symmetry is a search reduction,
        # so it can be omitted once the exporter has bound the original config.
        self.counters = set()
        self.closed_state_predicates = {
            definition["body"] for definition in doc["ir"]["defs"]
            if definition["scope"] == "TopLevel" and definition["level"] == "State" and not definition["params"]
        }
        self.closed_guard_values = {}
        self.initial_recipes = []
        self.step_recipes = []
        self.trace_points = []
        self.infer_layout = layout is None and not any(
            d["name"] == "TypeInvariant" and d["scope"] == "TopLevel" for d in doc["ir"]["defs"]
        )
        self.inferred = inferred
        self.escapes = {}
        self.layout_domain = None
        self.symbolic_function_init = False
        super().__init__({**doc, "invariants": selected, "check_deadlock": False, "symmetry": None}, layout, manager)

    def layout_types(self, name):
        if not self.infer_layout:
            return super().layout_types("TypeInvariant" if name is None else name)
        if self.inferred is not None:
            return self.inferred
        return self.initial_layout()

    def initial_layout(self):
        found = {}
        for index, (guard, values) in enumerate(self.branches(self.doc["init"], {}, True, self.b.true, {})):
            require(index < 100000, "Init exceeds 100000 expanded witnesses")
            if guard == self.b.false:
                continue
            require(guard == self.b.true and values.keys() == set(self.names), "incomplete inferred Init layout")
            for name, value in values.items():
                bound = self.value_layout(value)
                found[name] = self.join_layout(found[name], bound) if name in found else bound
        require(found.keys() == set(self.names), "no initial values for inferred layout")
        return found

    def value_layout(self, value):
        if isinstance(value, cudd.Function):
            require(value in (self.b.true, self.b.false), "nonground Boolean in inferred Init layout")
            return Members((k, self.b.true) for k in self.boolean_atom(value))
        if isinstance(value, (Atom, Members)):
            require(all(present in (self.b.true, self.b.false) for present in value.values()),
                    "nonground value in inferred Init layout")
            domain = Members((k, present) for k, present in value.items() if present == self.b.true)
            if isinstance(value, Members):
                return PowerSet(domain)
            if self.structural_sequences:
                return self.sequence_space(domain) or domain
            return domain
        if isinstance(value, Function) and value and all(isinstance(k, tuple) and k[0] == "string" for k in value):
            # A record: the layout of each field, laid out field by field
            # when the fields do not share one shape.
            fields = [(k, self.value_layout(member)) for k, member in value.items()]
            if not all(self.same_shape(fields[0][1], bound) for _, bound in fields[1:]):
                return RecordSpace(fields)
            codomain = None
            for _, bound in fields:
                codomain = bound if codomain is None else self.join_layout(codomain, bound)
            return FunctionSpace(Members((k, self.b.true) for k in value), codomain)
        if isinstance(value, Function):
            codomain = None
            for member in value.values():
                bound = self.value_layout(member)
                codomain = bound if codomain is None else self.join_layout(codomain, bound)
            return FunctionSpace(Members((k, self.b.true) for k in value), codomain or Members())
        raise ValueError("unsupported value in inferred Init layout")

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

    def same_shape(self, left, right):
        """Whether join_layout joins the two layouts."""
        if type(left) is not type(right):
            return False
        if isinstance(left, FunctionSpace):
            return left.domain == right.domain and self.same_shape(left.codomain, right.codomain)
        if isinstance(left, RecordSpace):
            return ([k for k, _ in left.fields] == [k for k, _ in right.fields]
                    and all(self.same_shape(a, b) for (_, a), (_, b) in zip(left.fields, right.fields)))
        return True

    def join_layout(self, left, right):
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

    def layout_escape(self, path, outside, guard, reason):
        if not self.infer_layout or guard is None:
            super().layout_escape(path, outside, guard, reason)
            return
        self.record_escapes(path, outside, guard)

    def record_escapes(self, path, outside, guard):
        if not outside:
            return
        if self.layout_domain is None:
            self.layout_domain = self.conjunction(
                ~self.encoding(fields, index)
                for fields, choices in self.layout.values() if choices
                for index, key in enumerate(choices) if self.padding(key)
            ) & self.canonical_sequences()
        active = guard & self.layout_domain
        for key, predicate in outside.items():
            bad = active & predicate
            if bad != self.b.false:
                self.escapes.setdefault(path[0], set()).add(self.escape_key(path, key))
                self.invalid_sources |= bad

    def escape_key(self, path, key):
        """`key`, tagged with the record fields `path` passes through.

        A record field has its own layout, so its escapes grow only that
        field: under a record the key is the tuple of those fields and the key.
        Function indices are passed over, since every index shares the
        codomain's layout.
        """
        bound, prefix = self.types.get(path[0]), []
        for step in path[1:]:
            if isinstance(bound, RecordSpace):
                bound = dict(bound.fields).get(step)
                prefix.append(step)
            elif isinstance(bound, FunctionSpace):
                # Every index of a function shares its codomain's layout, so
                # the index is no tag; the walk goes on to record fields below.
                bound = bound.codomain
            else:
                break
        return ("tuple", (*prefix, key)) if prefix else key

    def grow_layout(self):
        def grow(bound, keys):
            if isinstance(bound, RecordSpace):
                require(all(isinstance(k, tuple) and k[0] == "tuple" and len(k[1]) > 1 for k in keys),
                        "record escape without its field")
                fields = []
                for field, inner in bound.fields:
                    mine = [k[1][1] if len(k[1]) == 2 else ("tuple", k[1][1:]) for k in keys if k[1][0] == field]
                    fields.append((field, grow(inner, sorted(mine, key=repr)) if mine else inner))
                return RecordSpace(fields)
            if isinstance(bound, FunctionSpace):
                return FunctionSpace(bound.domain, grow(bound.codomain, keys))
            domain = Members((key, self.b.true) for key in keys)
            if isinstance(bound, SeqSpace):
                learned = self.join_layout(bound, domain)
                require(len(learned.element) <= 256, "inferred layout exceeds 256 alternatives at one field")
                require(learned.capacity <= 16, "inferred sequence layout exceeds 16 elements")
                return learned
            extra = PowerSet(domain) if isinstance(bound, PowerSet) else domain
            learned = self.join_layout(bound, extra)
            domain = learned.domain if isinstance(learned, PowerSet) else learned
            require(len(domain) <= 256, "inferred layout exceeds 256 alternatives at one field")
            return learned

        return {name: grow(bound, sorted(self.escapes[name], key=repr)) if name in self.escapes else bound
                for name, bound in self.types.items()}

    def layout_expression(self, name):
        defs = [i for i, d in enumerate(self.ir["defs"]) if d["name"] == name and d["scope"] == "TopLevel"]
        require(len(defs) == 1, "expected one source layout operator named " + name)
        expr, _ = self.call("Def", defs[0], {}, {})
        return expr

    def complete_layout(self, found):
        self.counters = set(self.names) - found.keys()
        # A counter is not bounded by the layout, where TLC's integers stop at 2^31 - 1: the TLC profile refuses every one.
        counters = [name for name in self.names if name in self.counters]
        require(not counters or self.doc["profile"] != "tlc",
                f"projected integer counter {counters[0] if counters else ''} in the TLC profile")
        # Keep a singleton coordinate for trace decoding and completeness of each
        # assignment. Only the base, step and UNCHANGED rules below may assign it.
        for name in self.names:
            if name in self.counters:
                found[name] = Members([(self.integer(0), self.b.true)])
        return found

    def eval(self, i, env, assigned):
        tag, x = self.node(i)
        if tag == "Builtin" and x["op"] in ("In", "NotIn"):
            left, right = x["args"]
            kind, set_expr = self.node(right)
            if kind == "Apply" and not set_expr["args"] and set_expr["callee"] in (
                    {"Std": "NaturalsNat"}, {"Std": "IntegersNat"}, {"Std": "IntegersInt"}):
                value = self.eval(left, env, assigned)
                require(isinstance(value, Atom), "integer membership requires finite integer alternatives")
                require(all(isinstance(key, tuple) and key[0] == "int" for key in value),
                        "integer membership requires finite integer alternatives")
                signed = set_expr["callee"] == {"Std": "IntegersInt"}
                present = self.any(bit for key, bit in value.items() if signed or key[1] >= 0)
                return ~present if x["op"] == "NotIn" else present
        if tag in ("Cartesian", "Tuple"):
            values = [self.eval(arg, env, assigned) for arg in x]
            if tag == "Tuple":
                values = [Atom({("subset", tuple(self.static_set(v))): self.b.true}) if isinstance(v, Members)
                          else v for v in values]
            kind = Members if tag == "Cartesian" else Atom
            require(0 < len(values) <= 16 and all(isinstance(v, kind) for v in values),
                    "expected finite scalar tuple components")
            require(math.prod(map(len, values)) <= 16384, "tuple domain exceeds 16384 alternatives")
            result = kind()
            if tag == "Cartesian" and all(v.enumeration != Enumeration.UNPROVED for v in values):
                result.enumeration = Enumeration.UNIQUE
            for choice in itertools.product(*(value.items() for value in values)):
                keys, predicates = zip(*choice)
                active = self.conjunction(predicates)
                if active != self.b.false:
                    result[("tuple", keys)] = active
            return result
        if tag == "Var":
            name = self.names[x["var"]]
            require(name not in self.counters, "projected integer is read: " + name)
        if tag == "Builtin" and x == {"op": "Boolean", "args": []}:
            return Members([(("boolean", flag), self.b.true) for flag in (False, True)],
                           enumeration=Enumeration.REDUCIBLE)
        # A nullary operator denotes one Boolean function on this revision's
        # fixed state bits. Retain it only after layout/Init construction, when
        # there are no lexical arguments or pending primed assignments.
        if not self.reading_init and not env and not assigned and i in self.closed_state_predicates:
            if i in self.closed_guard_values:
                return self.closed_guard_values[i]
            # The retained value is read under every context and in action
            # position too, so it is computed under none, exploring every
            # disjunct: a partial operator refuses wherever it can fail.
            saved, self.context = self.context, None
            action, self.action_formula = self.action_formula, True
            try:
                value = super().eval(i, env, assigned)
            finally:
                self.context, self.action_formula = saved, action
            if isinstance(value, cudd.Function):
                self.closed_guard_values[i] = value
            return value
        return super().eval(i, env, assigned)

    def static_set(self, value):
        if isinstance(value, Members):
            value = Members((key, guard) for key, guard in value.items() if guard != self.b.false)
        return super().static_set(value)

    def contains(self, value, space):
        if isinstance(value, Members) and isinstance(space, Members):
            require(all(isinstance(k, tuple) and k[0] == "subset" for k in space),
                    "set membership requires a finite family of sets")
            return self.any(active & self.same(value, self.atom(k)) for k, active in space.items())
        return super().contains(value, space)

    def member_domain(self, expr, env, assigned):
        domain = self.eval(expr, env, assigned)
        if not isinstance(domain, PowerSet):
            return domain
        return self.subset_choices(domain.domain)

    def subset_choices(self, members):
        require(isinstance(members, Members), "expected a finite powerset alphabet")
        self.comparable(members)
        keys = sorted((key for key, guard in members.items() if guard != self.b.false), key=repr)
        require(len(keys) <= 12, "powerset binder exceeds 4096 subsets")
        # A subset is present exactly when every one of its members is
        # present, including the empty subset even if every guard is false.
        return Members(((("subset", subset), self.conjunction(members[k] for k in subset))
                        for size in range(len(keys) + 1) for subset in itertools.combinations(keys, size)),
                       enumeration=Enumeration.UNIQUE)

    def initial_choices(self, domain):
        if not isinstance(domain, FunctionSpace):
            yield from super().initial_choices(domain)
            return
        keys = self.static_set(domain.domain)
        if not keys:
            yield self.b.true, Function()
            return
        codomain = domain.codomain
        if isinstance(codomain, PowerSet):
            codomain = self.subset_choices(codomain.domain)
        require(isinstance(codomain, Members), "unsupported Init function codomain")
        values = self.static_set(codomain)
        # Bound before generating combinations, including singleton codomains.
        require(len(keys) <= 1024 and (len(values) <= 1 or len(keys) <= 16)
                and len(values) ** len(keys) <= 65536, "Init function exceeds finite enumeration budget")
        for choices in itertools.product(values, repeat=len(keys)):
            yield self.b.true, Function((key, self.bound_value(value)) for key, value in zip(keys, choices))

    def atom(self, key):
        if isinstance(key, tuple) and key[0] == "subset":
            return Members(((member, self.b.true) for member in key[1]), enumeration=Enumeration.UNIQUE)
        return super().atom(key)

    def bindings(self, q, env, assigned, *, multiple=False, known_domains=None):
        if not any(bound["tuple"] for bound in q["bounds"]):
            yield from super().bindings(q, env, assigned, multiple=multiple, known_domains=known_domains)
            return
        require(len(q["bounds"]) == 1, "tuple pattern mixed with other binders")
        bound, = q["bounds"]
        slots = bound["vars"]
        require(bound["domain"] is not None and slots and len(set(slots)) == len(slots),
                "expected distinct names in a bounded tuple pattern")
        domain = known_domains[0] if known_domains is not None else self.eval(bound["domain"], env, assigned)
        require(isinstance(domain, Members) and len(domain) <= 100000, "tuple binder requires a finite domain")
        for key, guard in domain.items():
            if guard == self.b.false:
                continue
            require(isinstance(key, tuple) and key[0] == "tuple" and len(key[1]) == len(slots),
                    "tuple binder arity differs from domain element")
            yield key, guard, {**env, **{slot: self.bound_value(v) for slot, v in zip(slots, key[1])}}

    def boolean(self, value):
        if isinstance(value, Atom) and set(value) == {("boolean", False), ("boolean", True)}:
            return value[("boolean", True)]
        return super().boolean(value)

    def encode(self, assigned, guard=None):
        def as_scalar(value):
            if isinstance(value, cudd.Function):
                return self.boolean_atom(value)
            if isinstance(value, Function):
                return Function((key, as_scalar(member)) for key, member in value.items())
            return value
        values = {name: as_scalar(value) for name, value in assigned.items()}
        recipes = {}
        for name in self.names:
            if name in self.counters and isinstance(values.get(name), IntegerUpdate):
                recipes[name] = values[name]
                values[name] = self.atom(self.integer(0))
        bits = super().encode(values, guard)
        if self.counters:
            if guard is None:
                self.initial_recipes.append((self.b.cube({k: v == self.b.true for k, v in bits.items()}), recipes))
            else:
                changes = {k: v for k, v in bits.items() if self.b.var(k) != v}
                self.step_recipes.append((guard, changes, recipes))
        return bits

    def decode(self, point):
        if self.counters:
            self.trace_points.append(point)
        return super().decode(point)

    def witness(self, layers, target, ending):
        self.trace_points.clear()
        trace = super().witness(layers, target, ending)
        if not self.counters:
            return trace
        points = self.trace_points[::-1]
        first = next((updates for cube, updates in self.initial_recipes
                      if self.b.let(points[0], cube) == self.b.true), None)
        require(first is not None and first.keys() == self.counters, "missing initial counter values")
        integers = {name: update.value for name, update in first.items()}
        trace["states"][0]["values"].update({name: exact_integer(value) for name, value in integers.items()})
        for index, (old, new) in enumerate(zip(points, points[1:]), 1):
            for guard, change, updates in self.step_recipes:
                if self.b.let(old, guard) != self.b.true:
                    continue
                if any((self.b.let(old, change[k]) == self.b.true if k in change else old[k]) != new[k]
                       for k in self.variables):
                    continue
                for name, update in updates.items():
                    integers[name] = integers[name] + update.value if update.relative else update.value
                trace["states"][index]["values"].update({name: exact_integer(value) for name, value in integers.items()})
                break
            else:
                raise ValueError("missing transition for concrete counter trace")
        return trace

    def build_initial(self, expr):
        if self.counters:
            super().build_initial(expr)
            return
        self.symbolic_function_init = True
        try:
            for index, (guard, assignments) in enumerate(self.branches(expr, {}, True, self.b.true, {})):
                require(index < 100000, "Init exceeds 100000 expanded witnesses")
                if guard != self.b.false:
                    bits = self.encode(assignments)
                    self.initial |= guard & self.conjunction(self.b.var(name).equiv(value) for name, value in bits.items())
        except Unsupported:
            self.initial = self.b.false
            self.symbolic_function_init = False
            super().build_initial(expr)
        finally:
            self.symbolic_function_init = False

    def branches(self, i, env, init, guard, assigned, *, action_conjunct=False):
        tag, x = self.node(i)
        if init and self.symbolic_function_init and tag == "Builtin" and x["op"] == "In":
            left, right = x["args"]
            kind, var = self.node(left)
            if kind == "Var" and not var["primed"]:
                name = self.names[var["var"]]
                bound = self.types[name]
                if name not in assigned and isinstance(bound, FunctionSpace) and isinstance(bound.codomain, Members):
                    domain = self.narrowed(guard, lambda: self.member_domain(right, env, assigned))
                    if bound == domain:
                        # These bits range over every function in the bound.
                        # Membership rules out padding and the remaining Init
                        # clauses still run in the same assigned environment.
                        value = self.state[name]
                        yield guard & self.contains(value, domain), {**assigned, name: value}
                        return
        if tag == "Builtin" and x["op"] == "Eq":
            left, right = x["args"]
            kind, var = self.node(left)
            if kind == "Var" and var["primed"] != init and self.names[var["var"]] in self.counters:
                name = self.names[var["var"]]
                require(name not in assigned, "duplicate assignment " + name)
                kind, value = self.node(right)
                if kind == "Num":
                    update = IntegerUpdate(False, int(value))
                else:
                    require(not init and kind == "Apply" and value["callee"] in
                            ({"Std": "IntegersPlus"}, {"Std": "NaturalsPlus"}),
                            "expected isolated integer assignment for " + name)
                    args = [self.node(arg["Expr"]["expr"]) for arg in value["args"]]
                    require(len(args) == 2 and args[0] == ("Var", {"primed": False, "var": var["var"]})
                            and args[1][0] == "Num", "expected isolated integer increment for " + name)
                    update = IntegerUpdate(True, int(args[1][1]))
                yield guard, {**assigned, name: update}
                return
        # These tests constrain an existing assignment. A named proof needs the
        # union of possible states, so overlapping pure disjuncts can share it.
        state_formula = self.ir["exprs"][i]["level"] in ("Constant", "State")
        if state_formula and ((tag == "Quant" and (not init or x["kind"] == "Forall"))
                              or (not init and tag == "Junction" and x["kind"] == "Or")):
            yield guard & self.boolean(self.formula(guard, i, env, assigned)), assigned
            return
        if not init and tag in ("Var", "FcnApply"):
            yield guard & self.boolean(self.formula(guard, i, env, assigned)), assigned
            return
        yield from super().branches(i, env, init, guard, assigned, action_conjunct=action_conjunct)


def certify(model, states, checked):
    """Check Init, property and the preimage of the complement for each new action."""
    if model.initial & ~states != model.b.false:
        return "Init inclusion", None
    for ending, _ in model.violations(states):
        return ending["name"], None
    admitted = states & model.constraint
    reads = states.support
    for key in model.effects:
        if key in checked:
            continue
        guard, updates = key
        # Simultaneous substitution preserves reads of the old state. Omitting
        # an assignment outside the predicate's support leaves its guard intact.
        changes = {name: rhs for name, rhs in updates if name in reads}
        if changes and admitted & guard & ~model.b.let(changes, states) != model.b.false:
            return "Next closure", None
    return None, set(model.effects)


def support(model):
    """Close the property bits under guards and simultaneous assignment dependencies."""
    relevant = set(model.constraint.support)
    for _, predicate in model.properties:
        relevant.update(predicate.support)
    while True:
        before = len(relevant)
        for guard, changes in model.effects:
            if any(name in relevant for name, _ in changes):
                relevant.update(guard.support)
                for name, expr in changes:
                    if name in relevant:
                        relevant.update(expr.support)
        if len(relevant) == before:
            return relevant


def closure(model, relevant):
    # Existentially forget unrelated finite coordinates after each image. Give
    # the resulting cylinder to certify(), which checks every full action.
    omitted = set(model.variables) - relevant
    def project(states):
        return model.b.exist(omitted, states) if omitted else states

    reached = project(model.initial)
    rounds = 0
    while True:
        if any(model.violations(reached)):
            # Reconstruct a concrete path using the original Init, guards and
            # assignments. Never decode arbitrary values from a projected cube.
            layers = []
            seen = frontier = model.initial
            while frontier != model.b.false:
                layers.append(frontier)
                for ending, bad in model.violations(frontier):
                    return None, model.witness(layers, bad & frontier, ending), rounds
                following = model.any(model.image(frontier & model.constraint, g, p) for g, p in model.actions)
                frontier = following & ~seen
                seen |= frontier
            raise ValueError("projected violation has no reachable witness")
        before = reached
        for guard, parts in model.actions:
            reached |= project(model.image(reached & model.constraint, guard, parts))
        rounds += 1
        if reached == before:
            return reached, None, rounds


def check_properties(args):
    manager = cudd.BDD(memory_estimate=512 << 20)
    try:
        return check_revisions(args, manager)
    finally:
        gc.collect()


def bind_property(doc, layout, prop, manager):
    # A trial layout only proposes new alternatives. Use the relation for a
    # proof or witness only once no original guarded assignment escapes it.
    inferred = None
    for _ in range(8):
        model = PropertyModel(doc, layout, prop, manager, inferred)
        if not model.escapes:
            return model
        inferred = model.grow_layout()
    names = ", ".join(sorted(model.escapes))
    raise ValueError(f"cannot certify inferred finite layout: enabled assignment leaves bounds for {names}")


def check_revisions(args, manager):
    previous = states = None
    checked = set()
    for module, config in [(args.module, args.config), *args.recheck]:
        start = time.monotonic()
        bound = run_helper([args.exporter, module, config], "Dive frontend", args.max_memory)
        require(bound.returncode == 0, "Dive frontend: " + bound.stderr.strip())
        model = bind_property(json.loads(bound.stdout), args.type_invariant, args.property_proof, manager)
        row = dict(format="dive-property-proof-v1", module=str(module), config=str(config),
                   property=args.property_proof, projected_integers=sorted(model.counters))
        if model.infer_layout:
            row["layout"] = "inferred"
        relevant = support(model)
        row["support_bits"] = len(relevant)
        row["support_variables"] = sorted({path[0] for path, (bits, _) in model.layout.items()
                                           if any(bit.var in relevant for bit in bits)})
        compatible = previous is not None and model.same_encoding_and_admission(previous) and model.counters == previous.counters
        _, actions = certify(model, states, checked) if compatible else (None, None)
        reused = 0
        publication_receipt = None
        if args.verify_predicate:
            try:
                candidate, signed = induction.load(Path(args.verify_predicate), model, include_receipt=True)
                receipt = obligation_receipt.for_candidate(model, candidate, args) if signed is not None else None
                checked = receipt.checked(signed) if receipt is not None else set()
                failed, actions = certify(model, candidate, checked)
                if actions is not None:
                    states = candidate
                    publication_receipt = receipt
            except (ValueError, KeyError, TypeError, OSError, RecursionError):
                if not args.write_predicate:
                    raise
                actions = None
            if not args.write_predicate:
                row.update(proof="inductive-safety" if actions is not None else "inconclusive",
                           failed_obligation=failed, closure_sweeps=0,
                           reused_obligations=len(actions & checked) if actions is not None else 0,
                           transition_obligations=len(actions) if actions is not None else None,
                           seconds=round(time.monotonic() - start, 6))
                print(json.dumps(profiled(row)), flush=True)
                return 0 if actions is not None else 2
        if actions is not None:
            reused = len(actions & checked)
            row["closure_sweeps"] = 0
        else:
            candidate = model.properties[0][1]
            if not args.verify_predicate:
                _, actions = certify(model, candidate, set())
            if actions is not None:
                states, trace, row["closure_sweeps"] = candidate, None, 0
            else:
                states, trace, row["closure_sweeps"] = closure(model, relevant)
            if trace is not None:
                raw = json.dumps(trace)
                validated = run_helper([args.dive, "validate-trace", module, "--trace", "/dev/stdin",
                                        "--config", config, "--output", "json"], "Dive trace validator",
                                       args.max_memory, input=raw)
                require(validated.returncode == 0 and json.loads(validated.stdout)["result"] == "valid",
                        "projected witness could not be validated on the original model")
                row.update(verdict="invariant-violation", ending=trace["ending"], depth=len(trace["states"]),
                           trace_validated=True, seconds=round(time.monotonic() - start, 6))
                if args.trace:
                    induction.write_atomic(Path(args.trace), (raw + "\n").encode())
                    row["trace_file"] = str(args.trace)
                else:
                    row["trace"] = trace
                print(json.dumps(profiled(row)), flush=True)
                return 1
            if actions is None:
                failed, actions = certify(model, states, set())
                require(actions is not None, f"candidate failed induction: {failed}")
        if args.write_predicate:
            receipt = publication_receipt or obligation_receipt.for_candidate(model, states, args)
            signed = receipt.encode(actions) if receipt is not None else None
            induction.store(Path(args.write_predicate), model, states, signed)
        row.update(proof="inductive-safety", failed_obligation=None,
                   transition_obligations=len(actions), reused_obligations=reused,
                   seconds=round(time.monotonic() - start, 6))
        print(json.dumps(profiled(row)), flush=True)
        previous, checked = model, actions
    return 0
