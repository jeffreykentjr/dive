#!/usr/bin/env python3
"""Run a workspace gate on the Linux instance named by DIVE_GATE_NODE."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys
import time

REPOSITORY = "https://github.com/jeffreykentjr/dive.git"
COMMIT = re.compile(r"[0-9a-f]{40}")
CRATE = re.compile(r"[A-Za-z0-9_-]+")
SSM = runpy.run_path(str(Path(__file__).with_name("remote-run.py")))
Fail = SSM["Fail"]
Node = SSM["Node"]


def exact_revision(ref: str) -> str:
    if COMMIT.fullmatch(ref):
        return ref
    expected = f"refs/heads/{ref}"
    query = subprocess.run(
        ["git", "ls-remote", "--refs", REPOSITORY, expected],
        text=True, capture_output=True, check=False,
    )
    for line in query.stdout.splitlines():
        sha, separator, name = line.partition("\t")
        if separator and name == expected and COMMIT.fullmatch(sha):
            return sha
    raise Fail(f"branch {ref} not found on origin; push it first", 2)


def gate_key(mode: str, crates: list[str]) -> str:
    if mode == "focused":
        if not crates:
            raise Fail("focused needs at least one crate name", 2)
        for crate in crates:
            if not CRATE.fullmatch(crate):
                raise Fail(f"bad crate name: {crate}", 2)
        return "focused-" + ",".join(crates)
    if crates:
        raise Fail(f"{mode} takes no crate names", 2)
    return mode


def run_gate(node: Node, sha: str, mode: str, crates: list[str], key: str) -> int:
    while node.run("test -f /home/gate/SETUP_DONE && echo y")[1].strip() != "y":
        print("gate node still setting up", flush=True)
        time.sleep(120)
    if mode == "focused" and node.run("test -f /home/gate/slots.sh && echo y")[1].strip() != "y":
        raise Fail(f"node {node.instance} runs the single-lock gate script, which has no focused mode", 2)
    print(f"remote gate {key} for {sha} on {node.instance}", flush=True)
    report = f"/home/gate/reports/{sha}-{key}"
    unit = f"gate-{sha}-{key.replace(',', '_')}"
    gate = shlex.join(["/home/gate/gate.sh", sha, mode, *crates])
    queued, diagnostic = node.run(
        f"test -f {report}.rc || systemd-run --unit={unit} --uid=gate --setenv=HOME=/home/gate "
        f"--working-directory=/home/gate {gate} >/dev/null 2>&1; echo queued",
    )
    if not queued or diagnostic.strip() != "queued":
        raise Fail(f"could not queue gate {key} on {node.instance}", 1)
    while True:
        ok, text = node.run(f"cat {report}.rc 2>/dev/null")
        if ok and (status := SSM["squeeze"](text)):
            break
        time.sleep(30 if mode == "focused" else 120)
    node.show(f"head -c 20000 {report}.md 2>/dev/null")
    if status != "0":
        print("--- log tail", flush=True)
        node.show(f"grep -vE '^\\s+PASS ' {report}.log | tail -c 12000")
    print(f"remote gate rc={status}", flush=True)
    return SSM["shell_exit"](status)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", help="a pushed branch or full commit SHA")
    parser.add_argument("mode", choices=("fast", "full", "focused"))
    parser.add_argument("crates", nargs="*", help="crate names for focused mode")
    args = parser.parse_args(argv)
    try:
        if not os.environ.get("AWS_PROFILE"):
            raise Fail("set AWS_PROFILE", 2)
        if not (instance := os.environ.get("DIVE_GATE_NODE")):
            raise Fail("set DIVE_GATE_NODE", 2)
        key = gate_key(args.mode, args.crates)
        return run_gate(Node(SSM["resolve"](instance)), exact_revision(args.revision), args.mode, args.crates, key)
    except Fail as error:
        print(error, file=sys.stderr)
        return error.code


if __name__ == "__main__":
    raise SystemExit(main())
