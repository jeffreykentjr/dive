#!/usr/bin/env python3
"""Random models with recursive functions, checked against the pinned TLC.

``generate DIR`` writes ``NAME.tla`` and ``NAME.cfg`` for each seed. The
functions recurse on an integer, at times over all of them, or on a set, return
integers, Booleans, sets or functions, read the state, captured operator
parameters and ``LET`` values, and may be undefined at some argument or be
applied outside their domain. They are used in ``Init``, guards, quantifiers'
sets, primed expressions, assignments, invariants and as whole values.

``check DIR --dive PATH`` runs TLC and the symbolic strategies on every model.
Where TLC succeeds, a strategy must report the same counts or refuse. Where TLC
finds a violation, it must name the same one or refuse. Where TLC stops with an
error, no strategy may report success or a violation of a property. Core, which
``auto`` falls back to, takes a recursive guard as one Boolean (D-029): it may
generate fewer states, and may pass over an application outside the domain that
TLC meets in an arm it need not read. Such answers are counted as registered.

The oracle comes from the conformance cache that ``dive-conformance oracle
fetch`` fills. Exit status: 0 when nothing disagrees, 1 otherwise, 2 when the
oracle or the models are missing.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import random_tlc  # noqa: E402

STRATEGIES = ("symbolic", "compiled", "symbolic-path", "auto")
PATH_BOUND = 12
CONFIG = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANTS TypeOK Inv\n"


class Model:
    """One random model. ``x`` is in ``0..3``, ``s`` a subset of ``1..3``, ``m`` in ``[1..3 -> 0..2]``."""

    def __init__(self, seed: int) -> None:
        self.random = random.Random(seed)
        self.name = f"R{seed}"
        self.definitions: list[str] = []
        self.functions: dict[str, list[tuple[str, str]]] = {"int": [], "bool": [], "set": [], "map": []}

    def pick(self, *options: str) -> str:
        """One of ``options``."""
        return self.random.choice(options)

    def integer(self, index: str) -> str:
        """An integer in ``0..2`` that may read the state."""
        return self.pick(
            "0", "1", "(x % 3)", "m[1]", "m[(x % 3) + 1]", "(Cardinality(s) % 3)", f"({index} % 3)",
            f"(IF {index} \\in s THEN 1 ELSE 0)",
        )

    def boolean(self, index: str) -> str:
        """A Boolean that may read the state."""
        return self.pick(
            f"{index} \\in s", f"x = {index}", f"x < {index}", f"m[1] = {index} % 3", "s = {}", "x # 1",
            f"(x = {index} \\/ {index} \\in s)",
        )

    def partial(self, value: str, index: str) -> str:
        """``value``, at times undefined at one argument."""
        if self.random.random() < 0.15:
            hole = self.random.randrange(4)
            return f"(IF {index} = {hole} THEN 1 \\div ({index} - {hole}) ELSE {value})"
        return value

    def body(self, kind: str, again: str, index: str) -> str:
        """The recursive case: ``again`` is the function at the next argument."""
        if kind == "int":
            term = self.partial(self.integer(index), index)
            return self.pick(
                f"({again} + {term}) % 3", f"IF {self.boolean(index)} THEN {term} ELSE {again}",
                f"LET r == {again} IN (r + r + {term}) % 3", again,
            )
        if kind == "bool":
            test = self.boolean(index)
            return self.pick(
                f"{test} \\/ {again}", f"{test} /\\ {again}", f"~{again}", f"{test} => {again}",
                f"IF {test} THEN {again} ELSE {self.boolean(index)}", f"({test} /\\ {again}) \\/ {test}",
                f"\\E k \\in 1..2 : k = {index} \\/ {again}",
            )
        if kind == "set":
            return self.pick(
                f"{again} \\cup {{{self.integer(index)}}}", f"{{((e + 1) % 3) : e \\in {again}}}",
                f"IF {self.boolean(index)} THEN {again} ELSE {{1}}", f"{{e \\in {again} : e # {self.integer(index)}}} \\cup {{0}}",
            )
        return self.pick(
            f"[{again} EXCEPT ![1] = {self.integer(index)}]", f"[k \\in 1..3 |-> ({again}[k] + {self.integer(index)}) % 3]",
            f"IF {self.boolean(index)} THEN {again} ELSE m",
        )

    def base(self, kind: str) -> str:
        """The value where the recursion ends."""
        return {
            "int": self.pick("0", "1", "(x % 3)", "m[2]"),
            "bool": self.pick("TRUE", "FALSE", "x = 1", "(x = 1 \\/ x < 2)"),
            "set": self.pick("{0}", "{x % 3}", "{0, 2}"),
            "map": self.pick("m", "[k \\in 1..3 |-> 0]"),
        }[kind]

    def function(self, name: str, kind: str, by_set: bool) -> str:
        """``name[...] == ...`` recursing on an integer or on a set."""
        if by_set:
            index = "Cardinality(t)"
            chosen = "CHOOSE e \\in t : \\A d \\in t : e <= d" if self.random.random() < 0.5 else "CHOOSE e \\in t : TRUE"
            again = f"{name}[t \\ {{p}}]"
            body = self.body(kind, again, "p")
            return (
                f"{name}[t \\in SUBSET (1..3)] == IF {index} = 0 THEN {self.base(kind)} "
                f"ELSE LET p == {chosen} IN {body}"
            )
        high = 3 if self.random.random() < 0.9 else 2
        step = 1 if self.random.random() < 0.9 else 2
        domain = f"0..{high}" if self.random.random() < 0.7 else self.pick("Nat", "Int", "{k \\in Nat : k < 9}")
        body = self.body(kind, f"{name}[n - {step}]", "n")
        if kind == "bool" and self.random.random() < 0.4:
            again = f"{name}[n - {step}]"
            # As a guard, every arm is read: unguarded, this one leaves the domain.
            last = again if self.random.random() < 0.2 else f"(n > 0 /\\ {again})"
            return f"{name}[n \\in {domain}] == n = 0 \\/ {self.boolean('n')} \\/ {last}"
        return f"{name}[n \\in {domain}] == IF n = 0 THEN {self.base(kind)} ELSE {body}"

    def define(self, number: int) -> None:
        """Adds one definition: top-level, in a ``LET``, or in an operator that captures its parameter."""
        kind = self.pick("int", "bool", "set", "map")
        by_set = self.random.random() < 0.4
        name, argument = f"f{number}", "s" if by_set else self.pick("x", "x", "m[1]", "2", "3")
        placed = self.random.random()
        if placed < 0.5:
            self.definitions.append(self.function(name, kind, by_set))
            self.functions[kind].append((f"{name}[{argument}]", name if not by_set and kind == "int" else ""))
            return
        text = self.function("g", kind, by_set)
        if placed < 0.75:
            self.definitions.append(f"{name}(a) == LET {text} IN g[a]")
            self.functions[kind].append((f"{name}({argument})", ""))
            return
        changed = text.replace("x = ", "c = ").replace("m[1]", "(c % 3)")
        self.definitions.append(f"{name}(c, a) == LET k0 == c {changed} h == g IN h[a]")
        self.functions[kind].append((f"{name}({self.pick('x', '1', 'm[2]')}, {argument})", ""))

    def use(self, kind: str) -> str | None:
        """An application of a function of ``kind``, if there is one."""
        uses = self.functions[kind]
        return self.random.choice(uses)[0] if uses else None

    def next(self) -> str:
        """The next-state relation."""
        arms = []
        for _ in range(self.random.randint(1, 3)):
            guards = [self.use("bool")] if self.random.random() < 0.7 else []
            integer, members, table = self.use("int"), self.use("set"), self.use("map")
            whole = [w for _, w in self.functions["int"] if w]
            x = self.pick("(x + 1) % 4", "x", f"({integer} + 1) % 4" if integer else "0")
            s = self.pick("s", "s \\cup {(x % 3) + 1}", "s \\ {1}")
            m = "m"
            if table and self.random.random() < 0.6:
                m = table
            elif whole and self.random.random() < 0.3:
                m = f"[k \\in 1..3 |-> {self.random.choice(whole)}[k - 1]]"
            elif self.random.random() < 0.5:
                m = f"[m EXCEPT ![1] = {integer or '1'}]"
            lines = [g for g in guards if g]
            if members and self.random.random() < 0.6:
                x = "e"
                lines.append(f"\\E e \\in {members} : x' = e")
            else:
                lines.append(f"x' = {x}")
            lines += [f"s' = {s}", f"m' = {m}"]
            if whole and self.random.random() < 0.2:
                lines.append(f"{self.random.choice(whole)}[x'] \\in 0..2")
            arms.append("(" + " /\\ ".join(lines) + ")")
        return " \\/ ".join(arms)

    def invariant(self) -> str:
        """A property that holds more often than not."""
        parts = ["TRUE"]
        if integer := self.use("int"):
            parts.append(self.pick(f"{integer} \\in 0..2", f"{integer} < 2 \\/ x < 3"))
        if members := self.use("set"):
            parts.append(self.pick(f"{members} \\subseteq 0..2", f"0 \\in {members} \\/ x # 2"))
        if boolean := self.use("bool"):
            parts.append(self.pick(f"{boolean} \\in BOOLEAN", f"({boolean} \\/ x < 3)"))
        whole = [w for _, w in self.functions["int"] if w]
        if whole and self.random.random() < 0.2:
            parts.append(f"{self.random.choice(whole)} # [n \\in 0..3 |-> 7]")
        return " /\\ ".join(f"({part})" for part in parts)

    def source(self) -> str:
        """The module."""
        for number in range(self.random.randint(1, 3)):
            self.define(number)
        initial = ["x \\in 0..1", self.pick("s = {}", "s \\in SUBSET {1, 2}"), "m = [k \\in 1..3 |-> 0]"]
        if self.random.random() < 0.4 and (test := self.use("bool")):
            initial.append(test)
        start, relation, invariant = " /\\ ".join(initial), self.next(), self.invariant()
        return "\n".join([
            f"---- MODULE {self.name} ----", "EXTENDS Integers, FiniteSets", "VARIABLES x, s, m",
            *self.definitions,
            "TypeOK == x \\in 0..3 /\\ s \\in SUBSET (1..3) /\\ m \\in [1..3 -> 0..2]",
            f"Init == {start}", f"Next == {relation}", f"Inv == {invariant}", "====", "",
        ])


def generate(directory: Path, first: int, count: int) -> None:
    """Writes ``count`` models from seed ``first`` on."""
    directory.mkdir(parents=True, exist_ok=True)
    for seed in range(first, first + count):
        model = Model(seed)
        (directory / f"{model.name}.tla").write_text(model.source())
        (directory / f"{model.name}.cfg").write_text(CONFIG)


def registered(tlc: dict[str, object], ours: dict[str, object]) -> bool:
    """Whether Core's answer differs from TLC's only as D-029 says.

    Past a guard whose unread arm stops TLC, Core goes on to a success or to a
    violation, which counts only with an independently validated trace.
    """
    verdict = str(ours.get("verdict"))
    if tlc["verdict"] == "none":
        output = str(tlc.get("output"))
        if "In applying the function" not in output and "StackOverflowError" not in output:
            return False
        shown = ours.get("counterexample")
        valid = isinstance(shown, dict) and shown.get("validation") == "valid"
        return verdict == "success" or (verdict.endswith("violation") and valid)
    if verdict != "success":
        return False
    return (
        tlc["verdict"] == "success"
        and str(ours.get("distinct")) == str(tlc["distinct"])
        and int(str(ours.get("generated"))) < int(str(tlc["generated"]))
    )


def compare(tlc: dict[str, object], ours: dict[str, object], code: int) -> tuple[str, bool]:
    """The class of a strategy's answer, and whether it contradicts TLC's."""
    verdict = str(ours.get("verdict"))
    if code == 150:
        # Neither parses it: a fault of the generator.
        return "rejected", True
    if code == 4 or verdict == "None":
        return "internal", True
    if verdict in ("unsupported", "stopped"):
        return "refused", False
    if verdict in ("evaluation-error", "model-error"):
        return "error", tlc["verdict"] != "none"
    if verdict in ("bounded-safe", "executions-too-short"):
        deeper = tlc["verdict"] == "violation" and int(str(tlc["depth"])) > PATH_BOUND + 1
        return "bounded", tlc["verdict"] != "success" and not deeper
    if verdict == "success":
        same = tlc["verdict"] == "success" and all(
            ours.get(key) is None or str(ours[key]) == str(tlc[key]) for key in ("distinct", "generated")
        )
        return "success", not same
    same = tlc["verdict"] == "violation" and str(ours.get("depth")) in (str(tlc["depth"]), "None")
    return "violation", not same


def flat(report: dict[str, object]) -> dict[str, object]:
    """A strategy's answer with the counts of either report format on top."""
    counts = report.get("statistics")
    merged = {**counts, **report} if isinstance(counts, dict) else dict(report)
    for short, long in (("distinct", "distinct_states"), ("generated", "states_generated")):
        if merged.get(short) is None:
            merged[short] = merged.get(long)
    return merged


def ask(dive: Path, model: Path, strategy: str, timeout: float) -> tuple[dict[str, object], int]:
    """``dive check`` of ``model`` with one strategy."""
    command = [
        str(dive), "check", str(model), "--config", str(model.with_suffix(".cfg")),
        "--strategy", strategy, "--output", "json", "--time-limit", f"{int(timeout)}s",
    ]
    if strategy == "symbolic-path":
        command += ["--path-bound", str(PATH_BOUND)]
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=2 * timeout, check=False)
    except subprocess.TimeoutExpired:
        return {"verdict": "stopped"}, 0
    try:
        return flat(json.loads(done.stdout.strip().splitlines()[-1])), done.returncode
    except (IndexError, ValueError):
        return {"output": (done.stdout + done.stderr)[-400:]}, done.returncode


def check(directory: Path, dive: Path, cache: Path, jobs: int, timeout: float) -> int:
    """Compares every model of ``directory`` and prints each disagreement."""
    models = sorted(directory.glob("*.tla"))
    if not models:
        print("no models", file=sys.stderr)
        return 2
    try:
        jar, java = random_tlc.oracle(cache)
    except (OSError, StopIteration) as error:
        print(error, file=sys.stderr)
        return 2

    def one(model: Path) -> tuple[str, list[tuple[str, str, bool, dict[str, object]]]]:
        try:
            output = random_tlc.run(model, jar, java, timeout)
            tlc = random_tlc.parse(output)
            if tlc["verdict"] == "none":
                tlc["output"] = " ".join(output.split("Error:", 1)[-1].split())[:300]
        except subprocess.TimeoutExpired:
            return "timeout", []
        rows = []
        for strategy in STRATEGIES:
            ours, code = ask(dive, model, strategy, timeout)
            kind, wrong = compare(tlc, ours, code)
            if wrong and strategy == "auto" and registered(tlc, ours):
                kind, wrong = "registered (D-029)", False
            rows.append((strategy, kind, wrong, {"tlc": tlc, "exit": code, "dive": ours}))
        return str(tlc["verdict"]), rows

    classes: Counter[str] = Counter()
    reasons: Counter[str] = Counter()
    wrong = 0
    with ThreadPoolExecutor(max_workers=max(jobs, 1)) as pool:
        for model, (oracle, rows) in zip(models, pool.map(one, models)):
            for strategy, kind, bad, detail in rows:
                classes[f"{strategy}: TLC {oracle}, {kind}"] += 1
                if kind == "refused":
                    reasons[f"{strategy}: {str(detail['dive'].get('reason'))[:160]}"] += 1
                if bad:
                    wrong += 1
                    print(f"{model.stem} {strategy}: {json.dumps(detail)[:900]}")
    for name, count in sorted(classes.items()):
        print(f"{count:6} {name}")
    for name, count in reasons.most_common(40):
        print(f"{count:6} {name}")
    print(f"{len(models)} models, {wrong} disagreements")
    return 1 if wrong else 0


def main(argv: list[str] | None = None) -> int:
    """Runs one of the two commands."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    making = commands.add_parser("generate", help="write models")
    making.add_argument("directory", type=Path)
    making.add_argument("--seed", type=int, default=0, help="the first seed")
    making.add_argument("--count", type=int, default=100)
    checking = commands.add_parser("check", help="compare the answers on written models")
    checking.add_argument("directory", type=Path)
    checking.add_argument("--dive", type=Path, required=True, help="the dive binary")
    checking.add_argument(
        "--cache", type=Path, default=Path(os.environ.get("DIVE_CACHE_DIR") or Path.home() / ".cache" / "dive"),
    )
    checking.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    checking.add_argument("--timeout", type=float, default=60.0, help="seconds per run")
    args = parser.parse_args(argv)
    if args.command == "generate":
        generate(args.directory, args.seed, args.count)
        return 0
    return check(args.directory, args.dive.resolve(), args.cache, args.jobs, args.timeout)


if __name__ == "__main__":
    sys.exit(main())
