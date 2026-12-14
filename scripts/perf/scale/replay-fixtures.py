#!/usr/bin/env python3
"""Export one native symbolic replay fixture into a new directory and replay it.

    replay-fixtures.py RUNG NEW-RESULT-DIRECTORY

Run one rung at a time inside the host's memory cgroup. Rungs:

  kvs-small kvs-medium kvs-large   KeyValueStore's published safety configurations
  kvs-2tx-KEYS kvs-3tx-KEYS        Medium (two transactions) or Large (three) with KEYS keys
  tcommit-MANAGERS                 TCommit with MANAGERS resource managers
  emergency-f1 .. emergency-f4     EmergencyCall's published configurations
  emergency-full                   EmergencyCall with every invariant
  emergency-local-1 .. -3          emergency-full with 1 to 3 extra local numbers
  emergency-ordinary-1 .. -2       emergency-full with 1 or 2 extra ordinary numbers
  ewd998-NODES                     EWD998 on a ring of 2 to 5 nodes

Each phase runs under `/usr/bin/time`, writing its wall seconds and peak KiB:
the capture (`export_replay`, or `ewd998_ring --replay-fixture`) to
capture-time-and-rss, the fixture export (`replay capture.json --record
fixture.json`) to export-time-and-rss, and a replay of the fixture in a fresh
process (`replay fixture.json --follow`) to replay-time-and-rss. It then prints
one JSON summary line: the fixture's shape and counts, the engine's bind and
check times, and the replay's times, peak memory and whether it matched.

Environment:
  EXAMPLES         `specifications` directory of the pinned tlaplus/Examples checkout
  EMERGENCY        `model` directory of the pinned FormalCellular/EmergencyCall checkout
  MODULES          `modules` directory of the pinned CommunityModules checkout (ewd998 only)
  REPLAY_EXPORTER  export_replay binary (default target/release/examples/export_replay)
  REPLAY           replay binary (default target/release/examples/replay)
  RING             ewd998_ring binary (default target/release/examples/ewd998_ring)
  PY               a Python with dd==0.6.0: replay with replay_reference.py (CUDD) instead
  SKIP_ENGINE_CHECK=1  bind once and take expected results from the fixture's own schedule

Exits 0 when every phase succeeded, 1 when one failed, and 2 on a usage error.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from collections.abc import Callable, Mapping, Sequence
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
FULL_CFG = "INIT Init\nNEXT Next\nINVARIANTS TypeInvariant SetInvariant\n"
EMERGENCY_MODULE = "EmergencyCall_Model_auto.tla"


class Usage(Exception):
    pass


class Failed(Exception):
    pass


def keys(count: int) -> str:
    return ", ".join(f"k{i}" for i in range(1, count + 1))


def need(env: Mapping[str, str], name: str) -> Path:
    value = env.get(name)
    if not value:
        raise Usage(f"set {name}")
    return Path(value)


def substitute(source: Path, target: Path, old: str, new: str, check: str) -> None:
    """Copy `source` with the first `old` on each line replaced, and require `check` in the copy."""
    text = "".join(line.replace(old, new, 1) for line in source.read_text(encoding="utf-8").splitlines(keepends=True))
    if check not in text:
        raise Failed(f"{source}: `{check}` not produced; the published configuration changed")
    target.write_text(text, encoding="utf-8")


def emergency_edit(emergency: Path, output: Path, name: str, first: str, prefix: str, count: int) -> Path:
    """The model with one published one-member set literal widened by `count` test members."""
    members = ", ".join([f'"{first}"'] + [f'"{prefix}-test-{i}"' for i in range(2, count + 2)])
    source = (emergency / EMERGENCY_MODULE).read_text(encoding="utf-8")
    pattern = re.compile(rf'^{re.escape(name)} == \{{"{re.escape(first)}"\}}$', re.MULTILINE)
    edited = pattern.sub(f"{name} == {{{members}}}", source)
    if edited == source:
        raise Failed(f"the published {name} literal was not found")
    module = output / EMERGENCY_MODULE
    module.write_text(edited, encoding="utf-8")
    return module


def number(rung: str, prefix: str, allowed: range | None = None) -> int:
    tail = rung[len(prefix):]
    if not tail.isdigit() or int(tail) < 1 or (allowed is not None and int(tail) not in allowed):
        raise Usage(f"unknown rung {rung}")
    return int(tail)


def inputs(rung: str, output: Path, env: Mapping[str, str]) -> tuple[Path, Path, list[str], int | None]:
    """Module, configuration, extra capture options and ring size for a rung; writes edited inputs to output."""
    if rung in ("kvs-small", "kvs-medium", "kvs-large"):
        examples = need(env, "EXAMPLES")
        size = rung[len("kvs-"):].capitalize()
        return examples / "KeyValueStore/MCKVS.tla", examples / f"KeyValueStore/MCKVSSafety{size}.cfg", [], None
    if rung.startswith(("kvs-2tx-", "kvs-3tx-")):
        count = number(rung, rung[:8])
        examples = need(env, "EXAMPLES")
        size = "Medium" if rung.startswith("kvs-2tx-") else "Large"
        config = output / "keys.cfg"
        substitute(examples / f"KeyValueStore/MCKVSSafety{size}.cfg", config, "k1, k2, k3", keys(count), f"Key = {{{keys(count)}}}")
        return examples / "KeyValueStore/MCKVS.tla", config, [], None
    if rung.startswith("tcommit-"):
        count = number(rung, "tcommit-")
        examples = need(env, "EXAMPLES")
        managers = ", ".join(f"r{i}" for i in range(1, count + 1))
        config = output / "TCommit.cfg"
        substitute(examples / "transaction_commit/TCommit.cfg", config, "RM = {r1, r2, r3}", f"RM = {{{managers}}}", f"RM = {{{managers}}}")
        return examples / "transaction_commit/TCommit.tla", config, ["--type-invariant", "TCTypeOK"], None
    if re.fullmatch(r"emergency-f[1-4]", rung):
        emergency = need(env, "EMERGENCY")
        return emergency / EMERGENCY_MODULE, emergency / f"config/{rung[len('emergency-'):]}.cfg", [], None
    if rung == "emergency-full" or re.fullmatch(r"emergency-(local-[1-3]|ordinary-[1-2])", rung):
        emergency = need(env, "EMERGENCY")
        module = emergency / EMERGENCY_MODULE
        if rung.startswith("emergency-local-"):
            module = emergency_edit(emergency, output, "LOCAL_EMERGENCY_NUMBER_CANDIDATES_SET", "120", "local", int(rung[-1]))
        elif rung.startswith("emergency-ordinary-"):
            module = emergency_edit(emergency, output, "NON_EMERGENCY_NUMBER_CANDIDATES_SET", "224", "ordinary", int(rung[-1]))
        (output / "full.cfg").write_text(FULL_CFG, encoding="utf-8")
        return module, output / "full.cfg", [], None
    if re.fullmatch(r"ewd998-[2-5]", rung):
        return need(env, "EXAMPLES") / "ewd998", need(env, "MODULES"), [], int(rung[-1])
    raise Usage(f"unknown rung {rung}")


RUNGS = (
    (re.compile(r"kvs-(small|medium|large)|kvs-[23]tx-[1-9][0-9]*|tcommit-[1-9][0-9]*"), ("EXAMPLES",)),
    (re.compile(r"emergency-(f[1-4]|full|local-[1-3]|ordinary-[1-2])"), ("EMERGENCY",)),
    (re.compile(r"ewd998-[2-5]"), ("EXAMPLES", "MODULES")),
)


def check_rung(rung: str, env: Mapping[str, str]) -> None:
    """Reject an unknown rung or a missing variable before the result directory is made."""
    for pattern, names in RUNGS:
        if pattern.fullmatch(rung):
            for name in names:
                need(env, name)
            return
    raise Usage(f"unknown rung {rung}")


def summary(rung: str, output: Path) -> dict:
    export = json.loads((output / "export.json").read_text(encoding="utf-8"))
    replay = json.loads((output / "replay.json").read_text(encoding="utf-8"))
    wall, rss = (output / "replay-time-and-rss").read_text(encoding="utf-8").split()[-2:]
    engine = export["engine"]
    return dict(
        rung=rung, encoding=export["encoding"], variables=export["variables"], actions=export["actions"],
        partitions=export["partitions"], fixture_bytes=export["bytes"], fixture_nodes=export["nodes"],
        verdict=export["verdict"], distinct=export.get("distinct"), generated=export.get("generated"),
        depth=export["depth"], reachable_bdd_nodes=export.get("reachable_bdd_nodes"),
        engine_bind_seconds=engine["bind_seconds"], engine_check_seconds=engine.get("check_seconds"),
        engine_peak_rss_kib=engine.get("peak_rss_kib"),
        replay_matches=replay["matches_expected"], replay_load_seconds=replay["load_seconds"],
        replay_fixpoint_seconds=replay["fixpoint_seconds"], replay_count_seconds=replay["count_seconds"],
        replay_process_seconds=float(wall), replay_peak_rss_kib=int(rss),
    )


def timed(times: str, argv: Sequence[str], stdout: Path, cwd: Path, run: Callable) -> None:
    with open(stdout, "wb") as out:
        code = run(["/usr/bin/time", "-f", "%e %M", "-o", times, *argv], cwd=cwd, stdout=out,
                   env={**os.environ, "LC_ALL": "C"}).returncode
    if code != 0:
        raise Failed(f"{Path(argv[0]).name} exited {code}; see {cwd}")


def binary(env: Mapping[str, str], name: str, default: str) -> Path:
    return Path(env.get(name) or ROOT / default).resolve(strict=True)


def run_rung(rung: str, output: Path, env: Mapping[str, str], run: Callable = subprocess.run) -> dict:
    check_rung(rung, env)
    replay = binary(env, "REPLAY", "target/release/examples/replay")
    output.mkdir()
    module, config, options, ring_nodes = inputs(rung, output, env)
    if env.get("SKIP_ENGINE_CHECK") == "1":
        options = [*options, "--skip-engine-check"]
    module, config = module.resolve(strict=True), config.resolve(strict=True)
    if ring_nodes is not None:
        ring = binary(env, "RING", "target/release/examples/ewd998_ring")
        capture = [str(ring), str(module), "--modules", str(config), "--nodes", str(ring_nodes), "--replay-fixture", *options]
    else:
        exporter = binary(env, "REPLAY_EXPORTER", "target/release/examples/export_replay")
        capture = [str(exporter), str(module), str(config), *options]
    replay_command = [str(replay), "fixture.json", "--follow"]
    if env.get("PY"):
        found = shutil.which(env["PY"])
        if not found:
            raise Usage(f"PY={env['PY']} is not a command")
        replay_command = [os.path.abspath(found), str(ROOT / "scripts/perf/scale/replay_reference.py"), "fixture.json", "--follow"]
    timed("capture-time-and-rss", capture, output / "capture.json", output, run)
    timed("export-time-and-rss", [str(replay), "capture.json", "--record", "fixture.json"], output / "export.json", output, run)
    (output / "capture.json").unlink()
    timed("replay-time-and-rss", replay_command, output / "replay.json", output, run)
    return summary(rung, output)


def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args[:1] in (["-h"], ["--help"]):
        print(__doc__)
        return 0
    if len(args) != 2:
        print("usage: replay-fixtures.py RUNG NEW-RESULT-DIRECTORY", file=sys.stderr)
        return 2
    try:
        print(json.dumps(run_rung(args[0], Path(os.path.abspath(args[1])), os.environ)))
    except Usage as error:
        print(error, file=sys.stderr)
        return 2
    except (Failed, OSError, ValueError, KeyError) as error:
        print(f"replay-fixtures: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
