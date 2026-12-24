#!/usr/bin/env python3
"""Compare `dive check --strategy smt` with TLC on random small models.

Each model has two variables, up to three guarded actions, invariants, and
sometimes a constraint or a comparison of nested values of mixed kinds. Models
deadlock, violate an invariant, fail to evaluate or hold. dive must never
report success where TLC does not, never report a counterexample where TLC
succeeds, and never fail internally.

CI has neither TLC nor an SMT solver, so run this where both are installed::

    cargo build --release -p dive-cli
    scripts/symbolic/smt-random.py --solver "$(command -v z3)" \\
        --tlc "java -cp tla2tools.jar tlc2.TLC"
"""

from __future__ import annotations

import argparse
import collections
import json
import random
import shlex
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BOUND = 20

#: TLC exit codes: no error, deadlock, a false invariant, and evaluation errors.
#: TLC exits 150 or 151 when an invariant without variables fails to evaluate.
HOLDS, DEADLOCK, VIOLATED, ERRORS = 0, 11, 12, (75, 76, 150, 151)


def value(rng: random.Random, depth: int) -> str:
    """A value expression over the variables."""
    atoms = ["x", "y", "0", "1", '"a"', '"b"', "TRUE", "(x = 1)", "(x + 1)", "(0 - x)", "m1", "m2", "<<>>", "{}"]
    if depth == 0 or rng.random() < 0.4:
        return rng.choice(atoms)
    one, two = value(rng, depth - 1), value(rng, depth - 1)
    return rng.choice(
        [
            f"<<{one}>>",
            f"<<{one}, {two}>>",
            f"[p |-> {one}]",
            f"[p |-> {one}, q |-> {two}]",
            f"{{{one}}}",
            f"{{{one}, {two}}}",
            f"[i \\in {{1}} |-> {one}]",
            f"Append(<<>>, {one})",
        ]
    )


def comparison(rng: random.Random) -> str:
    """A predicate that compares values."""
    one, two, three = value(rng, 2), value(rng, 2), value(rng, 1)
    return rng.choice(
        [
            f"{one} = {two}",
            f"{one} # {two}",
            f"{one} \\in {{{two}, {three}}}",
            f"{one} \\notin {{{two}, {three}}}",
            f"{{{one}}} \\cap {{{two}}} = {{}}",
            f"{{{one}}} \\ {{{two}}} # {{}}",
            f"{{{one}}} \\subseteq {{{two}, {three}}}",
            f"{one} \\notin SUBSET {{{two}}}",
            f"{one} \\notin [{{1}} -> {{{two}}}]",
            f"{one} \\notin [p : 0..3, q : BOOLEAN]",
            f"Cardinality({{{one}, {two}}}) = 2",
        ]
    )


def guard(rng: random.Random) -> str:
    """The guard of an action."""
    number = rng.randrange(4)
    return rng.choice(
        [
            f"x < {number}",
            f"y < {number}",
            f"x # {number}",
            f"x + y < {number + 2}",
            "x <= y",
            "TRUE",
            "FALSE",
            "\\E i \\in {} : i = 0",
            f"\\E i \\in 0..{number} : i = x",
        ]
    )


def update(rng: random.Random, name: str) -> str:
    """The new value of a variable."""
    return rng.choice(
        [
            f"{name}' = {name}",
            f"{name}' = {name} + 1",
            f"{name}' = (IF {name} < 3 THEN {name} + 1 ELSE 0)",
            f"{name}' = {rng.randrange(4)}",
            f"{name}' \\in {{0, {rng.randrange(4)}}}",
            f"UNCHANGED {name}",
        ]
    )


def stored(rng: random.Random) -> str:
    """The new value of a variable that only carries structured values."""
    return rng.choice(
        [
            "w' = w",
            "w' = <<x, y>>",
            "w' = {x, y}",
            "w' = {{x}, {}}",
            "w' = [p |-> x, q |-> {y}]",
            "w' = [i \\in {x} |-> y]",
            "w' = <<>>",
            "w' = {}",
            'w\' = "a"',
            "w' = m1",
            "w' = (x = y)",
            "w' = <<m2, \"b\", 0 - x>>",
            "w' = [i \\in 0..x |-> <<i>>]",
        ]
    )


def model(seed: int) -> tuple[str, str]:
    """The module and configuration of one seed."""
    rng = random.Random(seed)
    actions = [
        [guard(rng), update(rng, "x"), update(rng, "y")] for _ in range(rng.randint(1, 3))
    ]
    invariant = rng.choice([f"x + y < {rng.randrange(2, 8)}", f"x <= {rng.randrange(1, 5)}", "TRUE"])
    place = rng.random()
    if place < 0.25:
        invariant = comparison(rng)
    elif place < 0.4:
        rng.choice(actions)[0] += f" /\\ ({comparison(rng)})"
    # Half the models carry a third variable, so counterexamples hold
    # structured values.
    carries = rng.random() < 0.5
    if carries:
        for action in actions:
            action.append(stored(rng))
    constraint = f"x + y < {rng.randrange(1, 6)}" if rng.random() < 0.15 else None
    next_state = " \\/ ".join("(" + " /\\ ".join(f"({part})" for part in action) + ")" for action in actions)
    text = (
        "---- MODULE Case ----\n"
        "EXTENDS Integers, Sequences, FiniteSets\n"
        "CONSTANTS m1, m2\n"
        f"VARIABLES x, y{', w' if carries else ''}\n"
        "TypeOK == x \\in 0..3 /\\ y \\in 0..3\n"
        f"Inv == {invariant}\n"
        f"Init == x = {rng.randrange(3)} /\\ y \\in {{0, {rng.randrange(3)}}}"
        + (" /\\ w = <<>>\n" if carries else "\n")
        + f"Next == {next_state}\n"
        + (f"Con == {constraint}\n" if constraint else "")
        + "====\n"
    )
    config = "CONSTANTS m1 = m1 m2 = m2\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n"
    if constraint:
        config += "CONSTRAINT Con\n"
    if rng.random() < 0.1:
        config += "CHECK_DEADLOCK FALSE\n"
    return text, config


def judge(tlc: int, bounded: tuple[int, str | None], induction: tuple[int, str | None]) -> str:
    """``agree``, ``conservative`` (dive has no verdict) or what is wrong."""
    if tlc not in (HOLDS, DEADLOCK, VIOLATED, *ERRORS):
        return f"broken: TLC exit {tlc}"
    for mode, (code, verdict) in (("bounded", bounded), ("induction", induction)):
        # dive reports a constant invariant that cannot be evaluated as TLC does.
        same_error = tlc in (150, 151) and code == tlc
        if code not in (0, 3, 11, 12) and not same_error:
            return f"wrong: {mode} exits {code} ({verdict})"
        if code == 0 and tlc != HOLDS:
            return f"wrong: {mode} succeeds, TLC exit {tlc}"
        if code in (11, 12) and tlc == HOLDS:
            return f"wrong: {mode} exits {code}, TLC succeeds"
    want = {HOLDS: 0, DEADLOCK: 11, VIOLATED: 12}.get(tlc, 3)
    # A breadth-first level may hold both a deadlock and a violation, and a
    # replayed counterexample may precede the state TLC fails on.
    if bounded[0] == want or (bounded[0] in (11, 12) and tlc != HOLDS):
        return "agree"
    return "conservative"


def outcome(command: list[str]) -> tuple[int, str | None]:
    """The exit code and verdict of one dive run."""
    done = subprocess.run(command, capture_output=True, text=True, check=False)
    try:
        row = json.loads(done.stdout.strip().splitlines()[-1])
    except (IndexError, ValueError):
        return done.returncode, None
    return done.returncode, row.get("verdict")


def run(seed: int, dive: Path, tlc: list[str], solver: list[str]) -> tuple[int, int, str]:
    """Judge one seed: the seed, TLC's exit and the judgment."""
    text, config = model(seed)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Case.tla"
        path.write_text(text, encoding="utf-8")
        path.with_suffix(".cfg").write_text(config, encoding="utf-8")
        oracle = subprocess.run(
            [*tlc, "-workers", "1", "-config", "Case.cfg", "Case.tla"],
            cwd=directory,
            capture_output=True,
            check=False,
        )
        check = [str(dive), "check", str(path), "--strategy", "smt", "--time-limit", "120s", *solver]
        judgment = judge(
            oracle.returncode,
            outcome([*check, "--path-bound", str(BOUND)]),
            outcome([*check, "--prove-inductive"]),
        )
    return seed, oracle.returncode, judgment


def main(argv: list[str] | None = None) -> int:
    """Judge every seed; exit 1 when dive is wrong on any."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dive", type=Path, default=ROOT / "target/release/dive", help="the dive binary")
    parser.add_argument("--tlc", required=True, help="the command that runs the pinned TLC")
    parser.add_argument("--solver", help="a Z3-compatible binary; default: sail on PATH")
    parser.add_argument("--jobs", type=int, default=8, help="models run at once")
    parser.add_argument("--count", type=int, default=2000, help="models to generate")
    parser.add_argument("--first", type=int, default=0, help="the first seed")
    parser.add_argument("--show", type=int, help="print the model of one seed and stop")
    arguments = parser.parse_args(argv)
    if arguments.show is not None:
        print(*model(arguments.show), sep="\n")
        return 0
    solver = ["--solver", arguments.solver] if arguments.solver else []
    tlc = shlex.split(arguments.tlc)
    seeds = range(arguments.first, arguments.first + arguments.count)
    with ThreadPoolExecutor(arguments.jobs) as pool:
        results = list(pool.map(lambda s: run(s, arguments.dive.resolve(), tlc, solver), seeds))
    counts: collections.Counter[str] = collections.Counter()
    for seed, code, judgment in results:
        kind = judgment.split(":")[0]
        counts[f"TLC {code} {kind}"] += 1
        if kind in ("wrong", "broken"):
            print(f"seed {seed}: {judgment}")
    print(f"{len(results)} models: {dict(sorted(counts.items()))}")
    return 1 if any(key.endswith(("wrong", "broken")) for key in counts) else 0


if __name__ == "__main__":
    sys.exit(main())
