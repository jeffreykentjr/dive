"""Regenerate value-ops.json: the Python engine's value helpers on CUDD.

    python3.11 -m venv target/symbolic-python
    target/symbolic-python/bin/pip install --only-binary=dd -r scripts/symbolic/requirements.txt
    target/symbolic-python/bin/python crates/dive-symbolic/tests/fixtures/make_value_ops.py

`--check` compares with the committed file instead of writing it. The output
does not depend on PYTHONHASHSEED.

The file declares the state bits `b0 .. b2` as the engine does and holds

    guards    Boolean functions: "T", "F", a bit name, ["!", g], ["&", g, h], ["|", g, h]
    keys      finite value keys as JSON: a model value is a string, a tuple a list
    values    engine values: {"bdd": g}, {"atom": [[key, g], ...]},
              {"members": [[key, g], ...], "enumeration": NAME},
              {"function": [[key, value], ...]}, {"function_space": [value, value]},
              {"powerset": value}, {"integer_update": [relative, value]}
    literals  configured values in the trace value form, as JSON text
    integers  decimal strings
    results   the distinct outcomes; every other table refers to them by index

and one table of outcomes per helper of `SourceModel`, row-major over its
arguments: `same`, `subset` and `contains` over values x values, `select`
over `selectors` (indices of guards) x values x values, `key`, `static_set` and
`boolean` over values, `bound_value` over keys, `boolean_atom` over guards,
`literal` over literals and `integer` over integers.

An outcome is `!` and the refusal text, or `=` and the result: the probe's
JSON encoding of an engine value (differential/README.md), the `repr` of a
key, or the JSON list of the `repr`s of a static set. A result longer than 96
characters is stored as `#` and the first 24 hex digits of its SHA-256.
"""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "scripts" / "symbolic" / "differential"))

import probe  # noqa: E402  (puts scripts/symbolic on the path)
from dd import cudd  # noqa: E402

import engine  # noqa: E402
import property_proof  # noqa: E402

OUTPUT = Path(__file__).with_name("value-ops.json")

GUARDS = ["T", "F", "b0", ["!", "b0"], ["&", "b0", "b1"], ["|", "b1", ["!", "b2"]]]


def record(**fields):
    return ["record", [[name, fields[name]] for name in sorted(fields)]]


INT1, INT2, INT3 = ["int", 1], ["int", 2], ["int", 3]
STR = ["string", "s"]
NO, YES = ["boolean", False], ["boolean", True]
KEYS = [
    "a", "b", INT1, INT2, ["int", -7], STR, ["string", "it's"], NO, YES,
    record(f=INT1), record(f=STR), record(f=INT1, g="a"),
    ["tuple", [INT1, STR]], ["tuple", [STR, INT1]], ["tuple", []],
    ["subset", [INT1, INT2]], ["subset", [STR]], ["subset", []],
    ["padding", 3],
]


def atom(*pairs):
    return {"atom": [list(pair) for pair in pairs]}


def members(*pairs, enumeration="UNPROVED"):
    return {"members": [list(pair) for pair in pairs], "enumeration": enumeration}


def function(*pairs):
    return {"function": [list(pair) for pair in pairs]}


B0, NOT_B0, BOTH, EITHER = GUARDS[2], GUARDS[3], GUARDS[4], GUARDS[5]
ONE_TWO = members((INT1, "T"), (INT2, "T"), enumeration="REDUCIBLE")
BOOLEANS = members((NO, "T"), (YES, "T"), enumeration="UNIQUE")
VALUES = [
    {"bdd": "T"}, {"bdd": B0}, {"bdd": EITHER},
    # Scalars.
    atom(), atom((INT1, "T")), atom((INT2, "T")), atom((INT1, B0), (INT2, NOT_B0)),
    atom((INT2, NOT_B0), (INT1, B0), (INT3, "F")), atom((INT1, B0)), atom((INT1, "F"), (INT2, "T")),
    atom(("a", "T")), atom(("a", BOTH), (INT1, EITHER)), atom((STR, "T")),
    atom((NO, NOT_B0), (YES, B0)), atom((YES, "T")), atom((NO, "T"), (INT1, "F")),
    atom((record(f=INT1), "T")), atom((record(f=STR), B0)), atom((record(f=INT1, g="a"), "T")),
    atom((["tuple", [INT1, STR]], "T")), atom((["tuple", [STR, INT1]], "T")),
    atom((["subset", [INT1, INT2]], "T")), atom((["subset", [STR]], "T")),
    atom((["padding", 3], B0), (STR, NOT_B0)),
    # Sets.
    members(), ONE_TWO, members((INT2, "T"), (INT1, "T"), (INT3, B0), enumeration="UNIQUE"),
    members((INT1, "F"), (INT2, "T")), members((INT1, BOTH), (INT3, EITHER)),
    members(("b", "T"), ("a", EITHER)), members((STR, "T"), ("a", "T")), BOOLEANS,
    members((["subset", [INT1, INT2]], "T"), (["subset", []], B0)),
    members((["subset", [STR]], "T")), members((record(f=INT1), "T"), (record(f=STR), "T")),
    members((["tuple", [INT1, STR]], B0), (["tuple", []], "T")),
    # Functions.
    function(), function((INT1, atom((INT1, "T"))), (INT2, atom((INT2, "T")))),
    function((INT2, atom((INT1, B0), (INT2, NOT_B0))), (INT1, atom((INT1, "T")))),
    function((INT1, atom((INT1, "T")))), function((INT1, {"bdd": B0}), (INT2, {"bdd": "T"})),
    function((INT1, atom((NO, NOT_B0), (YES, B0))), (INT2, atom((YES, "T")))),
    function((INT1, atom(("a", "T"))), (INT2, ONE_TWO)),
    function((INT1, ONE_TWO), (INT2, members((INT1, B0)))),
    function(("a", function((INT1, atom((INT1, "T"))), (INT2, atom((INT2, B0), (INT1, NOT_B0)))))),
    function(("a", function((INT1, atom((INT2, "T"))), (INT2, atom((INT1, "T")))))),
    function((INT1, atom((INT1, "T"))), (STR, atom((INT1, "T")))),
    # Sets of functions and of sets.
    {"function_space": [ONE_TWO, ONE_TWO]}, {"function_space": [ONE_TWO, BOOLEANS]},
    {"function_space": [members(("a", "T")), {"function_space": [ONE_TWO, ONE_TWO]}]},
    {"function_space": [ONE_TWO, {"powerset": ONE_TWO}]},
    {"function_space": [{"powerset": ONE_TWO}, ONE_TWO]},
    {"powerset": ONE_TWO}, {"powerset": members((STR, "T"))}, {"powerset": {"powerset": ONE_TWO}},
    {"integer_update": [False, 3]}, {"integer_update": [True, 1]},
]

LITERALS = [
    "true", "false", "0", "-1", "2147483647", "2147483648", "-2147483648", "-2147483649",
    "18446744073709551615", "1.5", "1.0", "1e3", "null", "[1]", '"s"', '""', '"it\'s"',
    '{"model": "a"}', '{"model": ""}', '{"model": "_"}', '{"model": "a_"}', '{"model": "a_1"}',
    '{"model": "_x"}', '{"model": "__x"}', '{"model": "\\u00e9_1"}', '{"model": "ab_c"}',
    '{"set": []}', '{"set": [1, 2, 1]}', '{"set": [2, {"model": "a"}, "s", 2]}',
    '{"set": [true]}', '{"set": [{"set": [1]}]}', '{"set": [{"set": [1.5]}]}',
    '{"set": [1, {"int": "5"}]}', '{"set": [2147483648]}', '{"set": [{"model": "a_1"}]}',
    '{"set": [1, null]}', "{}", '{"model": "a", "set": []}', '{"int": "5"}', '{"seq": [1]}',
    '{"record": {}}', '{"fcn": []}', '{"unbound": "C"}',
    '{"record": {"a": 1, "b": {"set": ["x"]}}}', '{"record": 5}', '{"record": {"a": 1.5}}',
    '{"fcn": [[1, 2], [{"model": "a"}, true]]}', '{"fcn": [[{"set": [1]}, 1]]}', '{"fcn": [[1]]}',
    '{"fcn": [[1, 1.5], 7]}', '{"fcn": [["s", {"fcn": [[1, 2]]}]]}',
    '{"seq": []}', '{"seq": [1, true, "s", {"model": "a"}]}', '{"seq": [{"seq": [1]}, 2]}',
    '{"seq": [{"set": [1]}]}', '{"seq": [{"fcn": [[1, 2]]}]}', '{"seq": 5}', '{"set": [{"seq": [1, 2]}]}',
    '{"seq": [1.5]}',
]

INTEGERS = ["0", "-2147483648", "2147483647", "2147483648", "-2147483649", "36893488147419103232"]

SELECTORS = [3]


def tuples(key):
    return tuple(tuples(item) for item in key) if isinstance(key, list) else key


class Bench:
    def __init__(self):
        self.model = object.__new__(engine.SourceModel)
        self.model.doc = {"profile": "tlc", "symmetry": None}
        self.model.b = cudd.BDD()
        self.model.b.configure(reordering=False)
        for bit in range(3):
            self.model.b.declare(f"b{bit}", f"b{bit}_next")
        self.stream = probe.Stream({"entry": "value-ops", "kind": "source"}, None, None, None, None, None, None)

    def guard(self, spec):
        b = self.model.b
        if spec == "T":
            return b.true
        if spec == "F":
            return b.false
        if isinstance(spec, str):
            return b.var(spec)
        if spec[0] == "!":
            return ~self.guard(spec[1])
        left, right = self.guard(spec[1]), self.guard(spec[2])
        return left & right if spec[0] == "&" else left | right

    def value(self, spec):
        tag = next(iter(spec))
        body = spec[tag]
        if tag == "bdd":
            return self.guard(body)
        if tag == "atom":
            return engine.Atom((tuples(key), self.guard(when)) for key, when in body)
        if tag == "members":
            return engine.Members(((tuples(key), self.guard(when)) for key, when in body),
                                  enumeration=engine.Enumeration[spec["enumeration"]])
        if tag == "function":
            return engine.Function((tuples(key), self.value(member)) for key, member in body)
        if tag == "function_space":
            return engine.FunctionSpace(self.value(body[0]), self.value(body[1]))
        if tag == "powerset":
            return engine.PowerSet(self.value(body))
        return property_proof.IntegerUpdate(*body)

    def encoded(self, value):
        return json.dumps(self.stream.value(value))


def build():
    bench = Bench()
    model = bench.model
    results = {}

    def outcome(run, show):
        # Only a refusal the engine words is an outcome; any other exception
        # is a case the port must name, so it stops the generator.
        try:
            text = "=" + show(run())
        except engine.Unsupported as refusal:
            text = "!" + str(refusal)
        if len(text) > 96:
            text = "#" + hashlib.sha256(text.encode()).hexdigest()[:24]
        return results.setdefault(text, len(results))

    def reprs(keys):
        return json.dumps([repr(key) for key in keys])

    guards = [bench.guard(spec) for spec in GUARDS]
    values = [bench.value(spec) for spec in VALUES]
    keys = [tuples(key) for key in KEYS]
    tables = {}
    for name in ("same", "subset", "contains"):
        method = getattr(model, name)
        tables[name] = [outcome(lambda: method(a, b), bench.encoded) for a in values for b in values]
    tables["select"] = [outcome(lambda: model.select(guards[g], a, b), bench.encoded)
                        for g in SELECTORS for a in values for b in values]
    tables["key"] = [outcome(lambda: model.key(a), repr) for a in values]
    tables["static_set"] = [outcome(lambda: model.static_set(a), reprs) for a in values]
    tables["boolean"] = [outcome(lambda: model.boolean(a), bench.encoded) for a in values]
    tables["bound_value"] = [outcome(lambda: model.bound_value(k), bench.encoded) for k in keys]
    tables["boolean_atom"] = [outcome(lambda: model.boolean_atom(g), bench.encoded) for g in guards]
    tables["literal"] = [outcome(lambda: model.literal(json.loads(text)), bench.encoded) for text in LITERALS]
    tables["integer"] = [outcome(lambda: model.integer(int(text)), repr) for text in INTEGERS]
    return {
        "bits": 3, "guards": GUARDS, "keys": KEYS, "values": VALUES, "literals": LITERALS,
        "integers": INTEGERS, "selectors": SELECTORS, "results": list(results), **tables,
    }


def main():
    text = json.dumps(build(), separators=(",", ":")) + "\n"
    if "--check" in sys.argv[1:]:
        if OUTPUT.read_text() != text:
            sys.exit(f"{OUTPUT.name} is stale: run {Path(__file__).name}")
        return
    OUTPUT.write_text(text)


if __name__ == "__main__":
    main()
