#!/usr/bin/env python3
"""Compare `dive check --strategy smt` with TLC on generated comparisons.

Each case is a one-state model whose invariant compares values built around
the state variable. TLC raises an error for many comparisons of values of
different kinds. Wherever it does, neither a bounded check nor induction may
report success or a counterexample. Wherever TLC answers, dive must give the
same verdict or report that it has none.

CI has neither TLC nor an SMT solver, so run this where both are installed::

    cargo build --release -p dive-cli
    scripts/symbolic/smt-definedness.py --solver "$(command -v z3)" \\
        --tlc "java -cp tla2tools.jar tlc2.TLC"
"""

from __future__ import annotations

import argparse
import itertools
import json
import re
import shlex
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

#: A wrapper puts one atom inside a value.
WRAPPERS = (
    "{}",
    "<<{}>>",
    "<<{}, 1>>",
    "[a |-> {}]",
    "[i \\in {{1}} |-> {}]",
    "{{{}}}",
    "{{<<{}>>}}",
)

#: What the state variable, which is 1, is compared with.
ATOMS = ("1", "2", '"a"', "TRUE", "{1}", "<<1>>", "a1")

#: Each operator compares its operands.
OPERATORS = (
    "{0} = {1}",
    "{0} # {1}",
    "{0} \\in {{{1}}}",
    "{0} \\notin {{{1}}}",
    "{{{0}}} \\cap {{{1}}} = {{}}",
    "{{{0}}} \\ {{{1}}} # {{}}",
    "{{{0}}} \\subseteq {{{1}}}",
    "Cardinality({{{0}, {1}}}) = 2",
)

#: Comparisons the wrappers do not produce.
SPECIAL = (
    r'[a |-> x,b |-> x] \notin [a : {"a"}, b : {}]',
    r'<<x,x>> \notin ({"a"} \X {})',
    r'[a |-> x,b |-> x] \notin [a : {}, b : {"a"}]',
    r'<<x,x>> \notin ({} \X {"a"})',
    r'x \notin UNION {[a : {}]}',
    r'[i \in {2} |-> x] \notin ({} \X {1})',
    r'{x} \cap [a : {}] = {}',
    r'[a : {}] \cap {x} = {}',
    r'{x} \cap ({} \X {1}) = {}',
    r'({} \X {1}) \cap {x} = {}',
    r'x \notin [a : {}]',
    r'x \notin ({} \X {x})',
    r'<<x>> \notin [a : {}]',
    r'[a |-> x] \notin ({} \X {x})',
    r'{x} \ [a : {}] = {x}',
    r'x \notin (IF x = 1 THEN [a : {}] ELSE {})',
    r'x \notin (IF x = 0 THEN [a : {}] ELSE {})',
    r'x \notin {[a |-> y] : y \in {}}',
    r'x \notin {<<y, x>> : y \in {}}',
    r'[a |-> x] \notin [a : {}]',
    r'<<x, x>> \notin ({} \X {x})',
    r'x = 1 /\ m2 \notin [a : {}]',
    r'x = 1 /\ m2 \notin ({} \X {x})',
    '[a |-> 0] # <<0>>',
    '[a |-> x] = [b |-> x]',
    '<<x, x>> = <<"a">>',
    '{x} = {"a", "b"}',
    '{x} \\notin SUBSET {"a"}',
    '{x} \\in SUBSET {1, 2}',
    'x \\notin [{1} -> {2}]',
    '<<x>> \\in [{1} -> {"a"}]',
    '<<x>> \\in [{"a"} -> {1}]',
    '[{x} -> {2}] # {}',
    '~({x} \\cap {"a"} # {})',
    '({x} \\cap {"a"} # {}) => FALSE',
    '{<<x, "a">>, <<"a", x>>} # {}',
    '{<<x, "a">>, <<2, "b">>} # {}',
    '<<"a">> # <<(x = 1)>>',
    '{} \\subseteq {v \\in {<<x + 1>>, <<"a">>} : x = x}',
    '{} \\subseteq (x .. "a")',
    'x \\in {1} \\cup (x .. "a")',
    'x \\in {1} \\cup {v \\in {<<x + 1>>, <<"a">>} : x = x}',
    '{} \\subseteq SUBSET (x .. "a")',
    '<<>> \\in [{} -> x .. "a"]',
    'Append(<<>>, 0 - x) # <<(x = 1)>>',
    '{<<x + 1>>} # {0 - x}',
    '[p |-> "a", q |-> (x = 1)] \\notin [p : 0..3, q : BOOLEAN]',
    '<<x>> \\notin {m2, <<2>>}',
    '<<"a">> \\in {<<{}>>, <<"a">>}',
    'Cardinality({<<"b">>, 1}) \\in Int',
    '{"a"} \\subseteq ({[i \\in {} |-> "a"]} \\cup {"a"})',
    '{<<(0..1)>>, <<"a">>} # {<<"b">>}',
    '[a |-> x] \\in (Int \\cup [a : {x}]) \\/ TRUE',
    '[a |-> x] \\notin (Nat \\cup [a : {x}]) \\/ TRUE',
    '{} \\in (Nat \\cup ({m2} \\cup UNION {SUBSET {x}})) \\/ TRUE',
    '{} \\in ([{1} -> Nat] \\cup UNION {SUBSET {x}}) \\/ TRUE',
    '\\A v \\in ({} \\cap ({"a"} \\ {x})) : TRUE',
    '\\A v \\in ({x} \\cup {"a"}) : TRUE',
    '\\E v \\in ({} \\cap ({"a"} \\ {x})) : TRUE',
    '"a" \\in (Nat \\cup {v : v \\in {"a"}}) \\/ TRUE',
    'x \\in (Nat \\cup {{x}}) \\/ TRUE',
    'x \\in ({x} \\cup Nat) \\/ TRUE',
    '"a" \\in (Nat \\cup {"a"}) \\/ TRUE',
    'x \\in ({m2} \\ SUBSET {x}) \\/ TRUE',
    '({m2} \\ SUBSET {x}) = {m2} \\/ TRUE',
    '\\A y \\in (SUBSET {x} \\cap {m2}) : TRUE',
    'x \\in ({m2} \\ [{x} -> {x}]) \\/ TRUE',
    'x \\in ({m2} \\ Nat) \\/ TRUE',
    '\\A a \\in {}, b \\in Nat : a = b',
    '{a : a \\in {}, b \\in Nat} = {}',
    '\\E a \\in {}, b \\in Nat : TRUE',
    '\\A a \\in {} : \\A b \\in Nat : TRUE',
    '\\A a \\in {}, b \\in [{} -> Nat] : TRUE',
    '\\A a \\in {}, b \\in Nat \\X {} : TRUE',
    'x = 1 /\\ a1 # a2',
    'x = 1 /\\ a1 # m2',
    'x = 1 /\\ a1 # b1',
    'x = 1 /\\ a1 # "a"',
    'x = 1 /\\ a1 \\notin {a2, m2}',
    'x = 1 /\\ a1 \\notin {b1}',
    'x = 1 /\\ (a1 \\notin {b1, a1} \\/ TRUE)',
    'x = 1 /\\ a1 \\notin Nat',
    'x = 1 /\\ a1 \\notin SUBSET {x}',
    'x = 1 /\\ a1 \\notin [a : {}]',
    'x = 1 /\\ a1 \\notin ({} \\X {x})',
    'x = 1 /\\ [v \\in {a1} |-> x][b1] = x',
    'x = 1 /\\ [v \\in {a1} |-> x][a1] = x',
)

#: TLC exit codes: no error, a false invariant, and an evaluation error.
HOLDS, VIOLATED, ERRORS = 0, 12, (75, 76)
#: TLC's exit for a configuration error, such as a constant invariant that is
#: not TRUE.
CONFIG_ERROR = 151


#: Operands whose elements may not compare with one another's.
OPERANDS = ("{x}", "{x = 0}", '{"a"}', "{2}", "{}", "{<<x>>}", "(x .. \"a\")", "Nat", "{{x}}", "SUBSET {x}", "{m2}")

#: The set operators, which compare across their operands.
SET_OPERATORS = ("\\cup", "\\cap", "\\")

#: Places that build a set without looking much into it.
CONTEXTS = (
    "{{}} \\subseteq ({0})",
    "x \\notin ({{}} \\cap ({0}))",
    "x \\in {{1}} \\cup ({0})",
    "{{}} \\subseteq SUBSET ({0})",
    "x \\in ({0}) \\/ TRUE",
)

#: Products and bounds with an empty domain before one that fails.
PRODUCTS = (
    "[a |-> x] \\notin [a : {{}}, b : ({0})]",
    "<<x, x>> \\notin (({{}}) \\X ({0}))",
    "\\A a \\in {{}}, b \\in ({0}) : a = b",
    "{{a : a \\in {{}}, b \\in ({0})}} = {{}}",
    "~(\\E a \\in {{}}, b \\in ({0}) : a = b)",
)

#: The sets those products and bounds are taken over.
DOMAINS = (
    'x .. "a"',
    '{x} \\cup {"a"}',
    "{x}",
    "Nat",
    "Nat \\ {x}",
    "{x} \\cap Nat",
    "SUBSET Nat",
    "Nat \\cup {x}",
)


def cross() -> list[str]:
    """Set operators over operands of mixed kinds, where little is asked."""
    sets = [
        f"{left} {operator} {right}"
        for left, operator, right in itertools.product(OPERANDS, SET_OPERATORS, OPERANDS)
    ]
    built = (context.format(one) for context, one in itertools.product(CONTEXTS, sets))
    products = (
        product.format(one)
        for product, one in itertools.product(PRODUCTS, DOMAINS)
    )
    # Reading x keeps TLC from deciding the invariant before the first state.
    return [f"x = 1 /\\ ({case})" for case in (*built, *products)]


#: Marks a case whose predicate guards an action instead of being invariant.
ACTION = "ACTION "

#: Marks a case whose constant predicate reaches the model through a constant
#: the configuration replaces (read by an invariant, alone or beside a state
#: conjunct), or as a constraint.
REPLACED, GUARDED, CONSTRAINT = "REPLACED ", "GUARDED ", "CONSTRAINT "


def cases() -> list[str]:
    """Every predicate, in a fixed order."""
    generated = (
        operator.format(wrapper.format("x"), wrapper.format(atom))
        for wrapper, atom, operator in itertools.product(WRAPPERS, ATOMS, OPERATORS)
    )
    actions = (ACTION + case for case in (*SPECIAL, *cross()))
    # With 1 for x each case is a constant-level invariant.
    constants = (re.sub(r"\bx\b", "1", case.removeprefix("x = 1 /\\ ")) for case in cross())
    constants = list(constants)
    fixed = [case for case in (*SPECIAL, *constants) if not re.search(r"\bx\b", case)]
    written = (mark + case for mark in (REPLACED, GUARDED, CONSTRAINT) for case in fixed)
    return list(dict.fromkeys([*SPECIAL, *generated, *cross(), *actions, *constants, *written]))


def module(predicate: str) -> tuple[str, str]:
    """The module and configuration of one case."""
    constants, extra, lines = "m2, a1, a2, b1", "", ""
    inv, step = predicate, "x' = x"
    if predicate.startswith(ACTION):
        # The second disjunct keeps a false predicate from being a deadlock.
        inv, step = "TRUE", f"(({predicate.removeprefix(ACTION)}) /\\ x' = x) \\/ x' = x"
    for mark, reads in ((REPLACED, "K"), (GUARDED, "K /\\ x >= 0"), (CONSTRAINT, "TRUE")):
        if predicate.startswith(mark):
            extra, inv = f"Bad == {predicate.removeprefix(mark)}\n", reads
            if mark == CONSTRAINT:
                lines = "CONSTRAINT Bad\n"
            else:
                constants, lines = "m2, a1, a2, b1, K", "CONSTANT K <- Bad\n"
    text = (
        "---- MODULE Case ----\n"
        "EXTENDS Integers, Sequences, FiniteSets\n"
        f"CONSTANT {constants}\n"
        "VARIABLE x\n"
        "TypeOK == x \\in {1}\n"
        f"{extra}"
        f"Inv == {inv}\n"
        "Init == x = 1\n"
        f"Next == {step}\n"
        "====\n"
    )
    config = "CONSTANTS m2 = m2 a1 = A_1 a2 = A_2 b1 = B_1\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n"
    return text, config + lines


def judge(tlc: int, bounded: str | None, induction: str | None) -> str:
    """``agree``, ``conservative`` (dive has no verdict) or what is wrong."""
    none = ("inconclusive", "unsupported")
    if tlc == CONFIG_ERROR:
        # dive reports the configuration error itself, with no verdict.
        wrong = [a for a in (bounded, induction) if a in ("bounded-safe", "inductive")]
        return f"TLC errors, dive reports {wrong[0]}" if wrong else "agree"
    if tlc in ERRORS:
        wrong = [answer for answer in (bounded, induction) if answer not in none]
        return f"TLC errors, dive reports {wrong[0]}" if wrong else "agree"
    if tlc not in (HOLDS, VIOLATED):
        return f"TLC exit {tlc}: the case is broken"
    want = ("bounded-safe", "inductive") if tlc == HOLDS else ("invariant-violation",) * 2
    for got, expected in zip((bounded, induction), want):
        # Induction reports a false initial state as the violation it is.
        if got not in (expected, *none):
            return f"TLC exit {tlc}, dive reports {got}"
    return "agree" if (bounded, induction) == want else "conservative"


def verdict(command: list[str]) -> str | None:
    """The verdict of one dive run."""
    done = subprocess.run(command, capture_output=True, text=True, check=False)
    try:
        return json.loads(done.stdout.strip().splitlines()[-1]).get("verdict")
    except (IndexError, ValueError):
        return None


def run(predicate: str, dive: Path, tlc: list[str], solver: list[str]) -> str:
    """Judge one case."""
    text, config = module(predicate)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Case.tla"
        path.write_text(text, encoding="utf-8")
        path.with_suffix(".cfg").write_text(config, encoding="utf-8")
        oracle = subprocess.run(
            [*tlc, "-config", "Case.cfg", "Case.tla"],
            cwd=directory,
            capture_output=True,
            check=False,
        )
        check = [str(dive), "check", str(path), "--strategy", "smt", *solver]
        return judge(
            oracle.returncode,
            verdict([*check, "--path-bound", "1"]),
            verdict([*check, "--prove-inductive"]),
        )


def main(argv: list[str] | None = None) -> int:
    """Judge every case; exit 1 when dive answers where it must not."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dive", type=Path, default=ROOT / "target/release/dive", help="the dive binary")
    parser.add_argument("--tlc", required=True, help="the command that runs the pinned TLC")
    parser.add_argument("--solver", help="a Z3-compatible binary; default: sail on PATH")
    parser.add_argument("--jobs", type=int, default=8, help="cases run at once")
    arguments = parser.parse_args(argv)
    solver = ["--solver", arguments.solver] if arguments.solver else []
    tlc = shlex.split(arguments.tlc)
    predicates = cases()
    with ThreadPoolExecutor(arguments.jobs) as pool:
        results = list(pool.map(lambda p: run(p, arguments.dive.resolve(), tlc, solver), predicates))
    counts = {"agree": 0, "conservative": 0, "wrong": 0}
    for predicate, result in zip(predicates, results):
        counts[result if result in counts else "wrong"] += 1
        if result != "agree":
            print(f"{result}: {predicate}")
    print(f"{len(predicates)} cases: {counts}")
    return 1 if counts["wrong"] else 0


if __name__ == "__main__":
    sys.exit(main())
