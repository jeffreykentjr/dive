#!/usr/bin/env python3
"""Operator helpers for a release performance campaign's bench nodes.

  vol NAME [--modify]   raise NAME's root volume to 16000 IOPS and 1000 MiB/s
                        (with --modify) and print the modification state,
                        target IOPS and throughput
  watch [--small NAME] [--shards NAME,...] [--mac NAME] [--interval S] [--once]
                        print each new progress line from every node, polling
                        every five minutes; the defaults are the 0.1.0 layout
                        (small, shard1..shard4, and mac once
                        scripts/perf/release/macready exists)

NAME is a node name from the `name=instance-id` lines of the file named by
DIVE_PERF_STATE (scripts/aws/remote-run.py reads the same file). Needs
AWS_PROFILE and the AWS CLI; AWS_REGION defaults to us-east-1. `watch` keeps
the lines it has printed in DIVE_PERF_STATE.watch and reaches each node with
`scripts/aws/remote-run.py NAME --raw`.

Exits 0, 1 when an AWS call fails, and 2 on a usage error.
"""

from __future__ import annotations

import argparse
import importlib.util
import os
import subprocess
import sys
import time
from collections.abc import Callable, Sequence
from pathlib import Path

HERE = Path(__file__).resolve().parent
REMOTE_RUN = HERE.parents[2] / "aws/remote-run.py"
MAC_READY = HERE.parent / "macready"

Run = Callable[[Sequence[str], dict], subprocess.CompletedProcess]


def load_remote_run():
    spec = importlib.util.spec_from_file_location("remote_run", REMOTE_RUN)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def environment() -> dict[str, str]:
    """The AWS environment, or SystemExit(2) naming what is missing."""
    for name in ("DIVE_PERF_STATE", "AWS_PROFILE"):
        if not os.environ.get(name):
            raise SystemExit(f"set {name}")
    env = dict(os.environ)
    env.setdefault("AWS_REGION", "us-east-1")
    env["AWS_PAGER"] = ""
    return env


def run_aws(argv: Sequence[str], env: dict) -> subprocess.CompletedProcess:
    return subprocess.run(["aws", *argv], env=env, capture_output=True, text=True)


def vol(name: str, modify: bool, *, resolve: Callable[[str], str], aws: Run = run_aws, env: dict | None = None) -> int:
    env = env if env is not None else environment()
    instance = resolve(name)
    found = aws(["ec2", "describe-instances", "--instance-ids", instance, "--query",
                 "Reservations[0].Instances[0].BlockDeviceMappings[0].Ebs.VolumeId", "--output", "text"], env)
    volume = found.stdout.strip()
    if found.returncode != 0 or not volume.startswith("vol-"):
        print(f"vol: no root volume found for {name} ({instance})", file=sys.stderr)
        return 1
    if modify:
        changed = aws(["ec2", "modify-volume", "--volume-id", volume, "--iops", "16000", "--throughput", "1000"], env)
        if changed.returncode != 0:
            print(f"vol: modify-volume failed for {volume}: {changed.stderr.strip()}", file=sys.stderr)
            return 1
    state = aws(["ec2", "describe-volumes-modifications", "--volume-ids", volume, "--query",
                 "VolumesModifications[0].[ModificationState,TargetIops,TargetThroughput]", "--output", "text"], env)
    if state.returncode != 0:
        print(f"vol: describe-volumes-modifications failed for {volume}: {state.stderr.strip()}", file=sys.stderr)
        return 1
    print(state.stdout.strip())
    return 0


def remote(name: str, command: str) -> str:
    """The stdout of `remote-run.py NAME --raw COMMAND` (its first line is the status)."""
    done = subprocess.run([sys.executable, str(REMOTE_RUN), name, "--raw", command], capture_output=True, text=True)
    return done.stdout


def stdout_lines(raw: str, count: int) -> list[str]:
    """The first `count` lines of the command's stdout: lines 2.. of --raw's output."""
    return raw.splitlines()[1 : 1 + count]


def snapshot(small: str, shards: Sequence[str], mac: str | None, *, fetch: Callable[[str, str], str] = remote) -> list[str]:
    """One progress line per node, as the shell watcher printed them."""
    lines = [f"{small} {' '.join(stdout_lines(fetch(small, 'tail -1 /home/bench/chain.log'), 1))}"]
    for shard in shards:
        got = stdout_lines(fetch(shard, "tail -1 /home/bench/r2/large/log.txt; tail -1 /home/bench/chain.log 2>/dev/null"), 2)
        lines.append(f"{shard} {''.join(line + ' ' for line in got)}")
    if mac:
        lines.append(f"{mac} {' '.join(stdout_lines(fetch(mac, 'tail -1 /Users/ec2-user/chain.log 2>/dev/null'), 1))}")
    return lines


def new_lines(previous: Sequence[str], current: Sequence[str]) -> list[str]:
    """Lines of `current` not in `previous`, sorted (`comm -13` of the sorted lists)."""
    seen = set(previous)
    return sorted(line for line in current if line not in seen)


def watch(state: Path, small: str, shards: Sequence[str], mac: str | None, interval: float, once: bool,
          *, fetch: Callable[[str, str], str] = remote, sleep: Callable[[float], None] = time.sleep) -> int:
    state.touch()
    while True:
        previous = state.read_text(encoding="utf-8").splitlines()
        current = snapshot(small, shards, mac if (mac and MAC_READY.exists()) else None, fetch=fetch)
        for line in new_lines(previous, current):
            print(line, flush=True)
        state.write_text("\n".join(current) + "\n", encoding="utf-8")
        if once:
            return 0
        sleep(interval)


def parse(argv: Sequence[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("vol", help="raise and show a node's root volume performance")
    p.add_argument("name")
    p.add_argument("--modify", action="store_true")
    p = sub.add_parser("watch", help="print new progress lines from every node")
    p.add_argument("--small", default="small")
    p.add_argument("--shards", default="shard1,shard2,shard3,shard4")
    p.add_argument("--mac", default="mac")
    p.add_argument("--interval", type=float, default=300)
    p.add_argument("--once", action="store_true")
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse(sys.argv[1:] if argv is None else argv)
    env = environment()
    if args.command == "vol":
        remote_run = load_remote_run()
        try:
            return vol(args.name, args.modify, resolve=remote_run.resolve, env=env)
        except remote_run.Fail as error:
            print(f"vol: {error}", file=sys.stderr)
            return 2
    shards = [s for s in args.shards.split(",") if s]
    state = Path(env["DIVE_PERF_STATE"] + ".watch")
    return watch(state, args.small, shards, args.mac or None, args.interval, args.once)


if __name__ == "__main__":
    sys.exit(main())
