#!/usr/bin/env python3
"""Exercise an installed `dive` outside the checkout with an empty environment.

    installed-smoke.py PATH/TO/dive

The symbolic strategies, predicate files, proof receipts, `auto` routing and
budget stops run through the installed CLI with `env -i PATH=/nonexistent`,
in a temporary directory. Each check is named; the first one that fails is
printed with its command, exit status and output, and the script exits 1.
An installation that ships the companion worker (`libexec/dive-symbolic`
beside the binary) is refused with exit 1. Usage errors exit 2.

Every run asserts its exact exit status, Core's for the same outcome under
the default TLC convention (ADR 0173): 0 for a result, 12 for a validated
invariant violation, 13 for a liveness violation, 2 for a usage error, 3 for a
refusal, an inconclusive proof or a resource limit, and 5 for a budget stop.
`test-installed-smoke.py` holds its offline tests.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Callable, Protocol

INVARIANT, INCONCLUSIVE, STOPPED = 12, 3, 5

REPO = Path(__file__).resolve().parents[2]
KVS = REPO / "crates/dive-api/tests/fixtures/symbolic-kvs"

RECEIPTS = """---- MODULE Receipts ----
CONSTANT IDs
VARIABLE got
TypeInvariant == got \\subseteq IDs
Init == got = {}
Next == \\/ \\E i \\in IDs \\ got : got' = got \\cup {i}
        \\/ UNCHANGED got
Empty == got = {}
====
"""
RECEIPTS_CFG = """CONSTANT IDs = {red, green, blue}
INIT Init
NEXT Next
INVARIANT TypeInvariant
"""
WHOLE = r"""---- MODULE Whole ----
VARIABLE item
TypeInvariant == item \in [members: SUBSET {"a","b"}, stage: {"set","empty"}]
Init == /\ TypeInvariant
        /\ item = [members |-> {}, stage |-> "empty"]
Next == /\ item.stage = "empty"
        /\ item' = [members |-> {"b"}, stage |-> "set"]
Bounded == item.members # {"a", "b"}
====
"""
WHOLE_CFG = """INIT Init
NEXT Next
INVARIANTS TypeInvariant Bounded
CHECK_DEADLOCK FALSE
"""
MACHINES = """---- MODULE Machines ----
CONSTANT Ids
VARIABLE mode
TypeInvariant == mode \\in [Ids -> {"off","on"}]
Init == mode = [i \\in Ids |-> "off"]
Next == \\E i \\in Ids : mode' = [mode EXCEPT ![i] = "on"]
AllOff == \\A i \\in Ids : mode[i] = "off"
====
"""
MACHINES_CFG = """CONSTANT Ids = {a,b}
INIT Init NEXT Next INVARIANT TypeInvariant
"""
BOUNDED = """---- MODULE Bounded ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
InDomain == x < 2
Nonnegative == x >= 0
====
"""
BOUNDED_CFG = """INIT Init
NEXT Next
CONSTRAINT InDomain
INVARIANT Nonnegative
CHECK_DEADLOCK FALSE
"""
STEPS = """---- MODULE Steps ----
VARIABLE x
TypeInvariant == x \\in {0,1,2}
Init == x = 0
Next == \\/ /\\ x = 0 /\\ x' = 1
        \\/ /\\ x = 1 /\\ x' = 0
Safe == x # 2
====
"""
IMPORTED = """---- MODULE Imported ----
EXTENDS Steps
====
"""
MCKVS_CFG = """CONSTANTS
    Key = {k1,k2,k3}
    Val = {v1,v2,v3}
    TxId = {t1,t2}
    NoVal = NoVal
SYMMETRY TxIdSymmetric
SPECIFICATION Spec
INVARIANTS TypeInvariant TxLifecycle
"""


class Failure(Exception):
    """A named check failed."""


class Runner(Protocol):
    """Runs the installed dive: (name, argv after dive, extra env, cwd) -> (status, stdout, stderr)."""

    def __call__(self, name: str, argv: list[str], env: dict[str, str], cwd: Path) -> tuple[int, str, str]: ...


def process_runner(dive: Path) -> Runner:
    """The runner that executes `dive` with only PATH=/nonexistent and `env`."""

    def run(name: str, argv: list[str], env: dict[str, str], cwd: Path) -> tuple[int, str, str]:
        done = subprocess.run([str(dive), *argv], cwd=cwd, env={"PATH": "/nonexistent", **env},
                              capture_output=True, text=True, check=False)
        return done.returncode, done.stdout, done.stderr

    return run


def field(row: Any, path: str) -> Any:
    """`row` at a dotted path, with integer steps for lists; None where it is missing."""
    for step in path.split("."):
        if isinstance(row, list) and step.isdigit() and int(step) < len(row):
            row = row[int(step)]
        elif isinstance(row, dict) and step in row:
            row = row[step]
        else:
            return None
    return row


Check = Callable[[Any], bool]


def equal(path: str, value: Any) -> tuple[str, Check]:
    return f"{path} == {value!r}", lambda row: field(row, path) == value


def truthy(path: str) -> tuple[str, Check]:
    return f"{path} is true", lambda row: bool(field(row, path))


def falsy(path: str) -> tuple[str, Check]:
    return f"{path} is false or missing", lambda row: not field(row, path)


def absent(path: str) -> tuple[str, Check]:
    parent, _, key = path.rpartition(".")
    return f"no {path}", lambda row: key not in (field(row, parent) if parent else row)


def length(path: str, value: int) -> tuple[str, Check]:
    return f"len({path or 'rows'}) == {value}", lambda row: len(field(row, path) if path else row) == value


def success(distinct: int, generated: int, depth: int) -> list[tuple[str, Check]]:
    return [equal("verdict", "success"), equal("distinct", distinct), equal("generated", generated),
            equal("depth", depth)]


class Smoke:
    """The installed-binary smoke: each step one dive run with a named expectation."""

    def __init__(self, work: Path, runner: Runner, key_bytes: Callable[[], bytes] = lambda: os.urandom(32)):
        self.work = work
        self.runner = runner
        self.key_bytes = key_bytes
        self.key: Path | None = None
        self.passed: list[str] = []

    def write(self, name: str, text: str) -> None:
        (self.work / name).write_text(text)

    def append(self, name: str, line: str) -> None:
        with (self.work / name).open("a") as file:
            file.write(line + "\n")

    def replace(self, name: str, old: str, new: str) -> None:
        text = (self.work / name).read_text()
        if old not in text:
            raise Failure(f"{name} has no {old!r} to replace")
        (self.work / name).write_text(text.replace(old, new, 1))

    def check(self, name: str, argv: list[str], status: int | Callable[[Any], int], *checks: tuple[str, Check],
              rows: bool = False, env: dict[str, str] | None = None) -> Any:
        """Run `argv`; require the exit status and every check on the JSON report (`rows`: one per line)."""
        code, out, err = self.runner(name, argv, dict(env or {}), self.work)
        report: Any = None
        try:
            report = [json.loads(line) for line in out.splitlines() if line.strip()] if rows else json.loads(out)
        except ValueError:
            if checks or callable(status):
                raise Failure(self.explain(name, argv, code, out, err, "the output is not JSON")) from None
        want = status(report) if callable(status) else status
        if code != want:
            raise Failure(self.explain(name, argv, code, out, err, f"exit status {code}, expected {want}"))
        for text, holds in checks:
            try:
                ok = holds(report)
            except (TypeError, KeyError):
                ok = False
            if not ok:
                raise Failure(self.explain(name, argv, code, out, err, f"expected {text}"))
        self.passed.append(name)
        return report

    @staticmethod
    def explain(name: str, argv: list[str], code: int, out: str, err: str, problem: str) -> str:
        return (f"{name}: {problem}\n  command: dive {' '.join(argv)}\n  exit: {code}\n"
                f"  stdout: {out[-1500:].strip()}\n  stderr: {err[-1500:].strip()}")

    def require(self, name: str, holds: bool, problem: str) -> None:
        if not holds:
            raise Failure(f"{name}: {problem}")
        self.passed.append(name)

    def run(self) -> None:
        self.receipts()
        self.whole_values()
        self.machines()
        self.bounded()
        self.receipts_proofs()
        self.auto()
        self.budgets()
        self.repairs()

    def symbolic(self, *extra: str) -> list[str]:
        return ["check", "Receipts.tla", "--strategy", "symbolic", "--output", "json", *extra]

    def receipts(self) -> None:
        self.write("Receipts.tla", RECEIPTS)
        self.write("Receipts.cfg", RECEIPTS_CFG)
        self.check("fresh", self.symbolic("--write-predicate", "closed.json"), 0, *success(8, 21, 4))
        self.check("parallel", self.symbolic("--workers", "4"), 0, *success(8, 21, 4))
        self.check("compiled", ["check", "Receipts.tla", "--strategy", "compiled", "--workers", "2"], 0,
                   *success(8, 21, 4))
        self.check("bounded", ["check", "Receipts.tla", "--strategy", "symbolic-path", "--path-bound", "2"], 0,
                   equal("verdict", "bounded-safe"), equal("model_proved", False),
                   equal("completed_bounds.0.admitted_states", 7))
        self.check("proof", self.symbolic("--verify-predicate", "closed.json", "--time-limit", "10s"), 0,
                   equal("proof", "inductive-safety"), absent("distinct"))
        self.check("tlc-profile", self.symbolic("--compat=tlc"), 0, equal("profile", "tlc"), *success(8, 21, 4))
        self.check("direct", self.symbolic("--prove-inductive"), 0,
                   equal("proof", "inductive-safety"), absent("distinct"))
        self.path_proof()
        self.write("OnlyEmpty.cfg", RECEIPTS_CFG + "INVARIANT Empty\n")
        self.check("edit-session", self.symbolic("--refine-domains", "--recheck", "Receipts.tla", "Receipts.cfg",
                                                 "--recheck", "Receipts.tla", "OnlyEmpty.cfg"), INVARIANT,
                   length("", 3), equal("0.distinct", 8), truthy("1.reused"), equal("1.generated", 21),
                   truthy("2.trace_validated"), equal("2.ending.name", "Empty"), falsy("2.reused"), rows=True)
        self.check("saved-traces", self.symbolic("--config", "OnlyEmpty.cfg", "--recheck", "Receipts.tla",
                                                 "OnlyEmpty.cfg", "--trace", "Keep.json"), INVARIANT,
                   length("", 2), equal("0.trace_file", "Keep.json"), absent("1.trace_file"),
                   equal("1.trace.ending.name", "Empty"), rows=True)
        before = (self.work / "Receipts.cfg").read_bytes()
        (self.work / "before.cfg").write_bytes(before)
        self.check("trace-onto-input", self.symbolic("--recheck", "Receipts.tla", "Receipts.cfg",
                                                     "--trace", "Receipts.cfg"), 2)
        self.require("trace-onto-input-unchanged", (self.work / "Receipts.cfg").read_bytes() == before,
                     "--trace onto an input file changed it")
        self.append("Receipts.cfg", "INVARIANT Empty")
        self.check("false-row", self.symbolic("--max-memory", "1g"), INVARIANT, truthy("trace_validated"),
                   equal("depth", 2), equal("ending.name", "Empty"))
        self.check("false-row-native", self.symbolic("--exit-codes", "native"), 10, truthy("trace_validated"),
                   equal("ending.name", "Empty"))

    def path_proof(self) -> None:
        args = ["check", "Receipts.tla", "--strategy", "symbolic-path", "--path-bound", "2",
                "--output", "json", "--k-induction"]
        proof = [equal("verdict", "inductive-safety"), equal("model_proved", True), equal("induction.bound", 2),
                 equal("induction.base", "unsat"), equal("induction.step", "unsat"), absent("trace")]
        self.check("path-proof", [*args, "2", "--write-path-receipt", "path.json"], 0, *proof)
        verify = ["--verify-path-receipt", "path.json"]
        self.check("path-recheck", [*args, "2", *verify], 0, *proof, equal("receipt_rechecked", True))
        self.check("path-wrong-k", [*args, "1", *verify], 3, equal("verdict", "unsupported"),
                   equal("reason", "path receipt does not match the bound query"))

    def whole_values(self) -> None:
        args = ["check", "Whole.tla", "--strategy", "symbolic", "--output", "json"]
        self.write("Whole.tla", WHOLE)
        self.write("Whole.cfg", WHOLE_CFG)
        self.check("whole", [*args, "--write-predicate", "whole.json"], 0,
                   equal("encoding", "whole-values"), *success(2, 2, 2))
        self.check("whole-recheck", [*args, "--verify-predicate", "whole.json"], 0,
                   equal("encoding", "whole-values"), equal("proof", "inductive-safety"),
                   equal("authorized_closure", False), absent("distinct"))

    def occupancy(self, *extra: str) -> list[str]:
        return ["check", "Machines.tla", "--strategy", "occupancy", "--output", "json", *extra]

    def machines(self) -> None:
        self.write("Machines.tla", MACHINES)
        self.write("Machines.cfg", MACHINES_CFG)
        self.check("population", self.occupancy("--time-limit", "10s", "--write-predicate", "support.json"), 0,
                   *success(4, 9, 3), equal("occupancies", 3))
        self.check("verified-support", self.occupancy("--verify-predicate", "support.json"), 0,
                   equal("proof", "inductive-safety"), equal("failed_obligation", None), absent("distinct"))
        self.append("Machines.cfg", "INVARIANT AllOff")
        self.check("unproved-support", self.occupancy("--verify-predicate", "support.json"), INCONCLUSIVE,
                   equal("proof", "inconclusive"), equal("failed_obligation", "AllOff"), absent("trace"))
        self.check("population-bad", self.occupancy("--trace", "population-trace.json"), INVARIANT,
                   truthy("trace_validated"), equal("depth", 2), equal("ending.name", "AllOff"),
                   equal("trace_file", "population-trace.json"))

    def bounded(self) -> None:
        self.write("Bounded.tla", BOUNDED)
        self.write("Bounded.cfg", BOUNDED_CFG)
        self.check("induction", ["check", "Bounded.tla", "--strategy", "finite-induction",
                                 "--write-predicate", "finite.json"], 0,
                   equal("proof", "inductive-safety"), absent("distinct"))
        finite = self.work / "finite.json"
        self.require("induction-predicate", finite.is_file() and finite.stat().st_size > 0,
                     "finite.json is missing or empty")

    def proof(self, *extra: str) -> list[str]:
        return ["check", "Imported.tla", "--config", "Imported.cfg", "--strategy", "symbolic",
                "--property-proof", "Safe", *extra]

    def proved(self, name: str, argv: list[str], status: int, *checks: tuple[str, Check]) -> Any:
        """`check` with the current proof key in DIVE_SYMBOLIC_PROOF_KEY, as the receipt runs need."""
        return self.check(name, argv, status, *checks, env={"DIVE_SYMBOLIC_PROOF_KEY": str(self.key)})

    def new_key(self, name: str) -> Path:
        path = self.work / name
        path.write_bytes(self.key_bytes())
        path.chmod(0o600)
        return path

    def receipts_proofs(self) -> None:
        """Imported action edits, damaged receipts and a different trust key."""
        self.write("Steps.tla", STEPS)
        self.write("Imported.tla", IMPORTED)
        self.write("Imported.cfg", "INIT Init\nNEXT Next\nINVARIANT Safe\n")
        key = self.key = self.new_key("proof.key")
        self.proved("established", self.proof("--write-predicate", "proven.json"), 0)
        proven = json.loads((self.work / "proven.json").read_text())
        self.require("established-receipt", len(field(proven, "closure_receipt.actions") or []) == 2,
                     "proven.json's closure receipt does not name 2 actions")
        key.chmod(0o700)
        self.proved("key-0700", self.proof("--verify-predicate", "proven.json"), 0,
                   equal("proof", "inductive-safety"), equal("reused_obligations", 0))
        key.chmod(0o400)
        self.proved("key-0400", self.proof("--verify-predicate", "proven.json"), 0, equal("reused_obligations", 2))
        damaged = dict(proven, closure_receipt=dict(proven["closure_receipt"], mac="bad"))
        (self.work / "damaged.json").write_text(json.dumps(damaged, indent=2) + "\n")
        self.proved("damaged-receipt", self.proof("--verify-predicate", "damaged.json"), 0,
                   equal("proof", "inductive-safety"), equal("reused_obligations", 0))
        self.key = self.new_key("other.key")
        self.proved("other-key", self.proof("--verify-predicate", "proven.json"), 0,
                    equal("proof", "inductive-safety"), equal("reused_obligations", 0))
        self.key = key
        # The changed step reaches x=2: neither the authentic subset nor a
        # tampered predicate can certify it, and a fresh run replays the trace.
        self.replace("Steps.tla", "x' = 0", "x' = 2")
        self.proved("partial", self.proof("--verify-predicate", "proven.json"), INCONCLUSIVE,
                   equal("proof", "inconclusive"), equal("failed_obligation", "Next closure"))
        self.proved("broken", self.proof(), INVARIANT, truthy("trace_validated"), equal("depth", 3),
                   equal("ending.name", "Safe"))

    @staticmethod
    def auto_args(*extra: str) -> list[str]:
        return ["check", *extra, "--strategy", "auto", "--output", "json"]

    def auto(self) -> None:
        """Auto checks the whole cfg, including obligations finite safety refuses."""
        self.check("auto-population", self.auto_args("Machines.tla", "--time-limit", "10s"), INVARIANT,
                   equal("strategy", "occupancy"), equal("ending.name", "AllOff"), truthy("trace_validated"))
        self.check("auto-receipts", self.auto_args("Receipts.tla"), INVARIANT,
                   equal("strategy", "symbolic"), equal("ending.name", "Empty"), truthy("trace_validated"))
        shutil.copyfile(self.work / "before.cfg", self.work / "Temporal.cfg")
        text = (self.work / "Receipts.tla").read_text().splitlines()
        self.write("Receipts.tla", "\n".join([*text[:-1], "EventuallyEmpty == []<>(got = {})", "===="]) + "\n")
        self.append("Temporal.cfg", "PROPERTY EventuallyEmpty")
        self.check("auto-temporal", self.auto_args("Receipts.tla", "--config", "Temporal.cfg"), 13,
                   equal("verdict", "liveness-violation"), equal("counterexample.validation", "valid"))
        self.check("auto-limit", self.auto_args("Machines.tla", "--config", "Machines.cfg", "--max-states", "1"),
                   lambda report: {"stopped": 5, "resource-limit": 3}.get(field(report, "verdict"), -1),
                   ("verdict is stopped or resource-limit",
                    lambda row: field(row, "verdict") in ("stopped", "resource-limit")))
        self.check("auto-duplicate", self.auto_args("Receipts.tla", "--strategy", "compiled"), 2)

    def budgets(self) -> None:
        """KVS Medium exercises both budget stops beyond the tiny smoke models."""
        for name in ("MCKVS.tla", "KeyValueStore.tla"):
            shutil.copyfile(KVS / name, self.work / name)
        self.write("MCKVS.cfg", MCKVS_CFG)
        self.check("memory-stop", ["check", "MCKVS.tla", "--strategy", "symbolic", "--max-memory", "1m"], STOPPED,
                   equal("verdict", "stopped"), equal("reason", "memory exhausted"), absent("distinct"))
        self.check("auto-time-stop", self.auto_args("MCKVS.tla", "--time-limit", "1ms"), STOPPED,
                   equal("verdict", "stopped"), equal("reason", "time limit"), absent("distinct"))

    def repairs(self) -> None:
        """A malformed hypothesis and a fresh search share one bound source."""
        self.write("malformed.json", '{"broken":true}\n')
        self.proved("broken-repair", self.proof("--verify-predicate", "malformed.json",
                                               "--write-predicate", "repaired.json"), INVARIANT,
                   truthy("trace_validated"), equal("depth", 3))
        self.require("broken-repair-staged-nothing", not (self.work / "repaired.json").exists(),
                     "a failed repair wrote repaired.json")
        self.replace("Steps.tla", "x' = 2", "x' = 0")
        self.proved("repair", self.proof("--verify-predicate", "malformed.json", "--write-predicate", "repaired.json"),
                   0, equal("proof", "inductive-safety"),
                   ("closure_sweeps > 0", lambda row: (field(row, "closure_sweeps") or 0) > 0))
        self.proved("repaired", self.proof("--verify-predicate", "repaired.json", "--write-predicate",
                                          "rechecked.json"), 0,
                   equal("proof", "inductive-safety"), equal("closure_sweeps", 0))
        self.proved("rechecked", self.proof("--verify-predicate", "rechecked.json"), 0,
                   equal("proof", "inductive-safety"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("dive", type=Path, help="the installed dive executable")
    args = parser.parse_args(argv)
    dive = args.dive.resolve()
    worker = dive.parent / "libexec/dive-symbolic"
    if worker.exists() or worker.is_symlink():
        print("symbolic smoke needs an installation without the companion worker", file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory(prefix="dive-installed-") as work:
        smoke = Smoke(Path(work), process_runner(dive))
        try:
            smoke.run()
        except Failure as failure:
            print(f"installed smoke failed after {len(smoke.passed)} checks: {failure}", file=sys.stderr)
            return 1
    print(f"installed smoke: {len(smoke.passed)} checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
