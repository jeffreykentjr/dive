#!/usr/bin/env python3
"""Run a command on a dive review node through AWS SSM.

Usage:
  scripts/aws/remote-run.py <instance> <ref> <name> [--timeout S] [--mem M] [--detach] -- <command...>
  scripts/aws/remote-run.py <instance> --wait <name>-<n>
  scripts/aws/remote-run.py <instance> --fetch <remote-path> [<local-path>]
  scripts/aws/remote-run.py <instance> --clean <name>

Runs a command on a review node (scripts/aws/review-node.sh) as user `gate`, in
the worktree ~/wt/<name> checked out at <ref>: a branch pushed to origin, a sha,
origin/<branch> or pr/<number>. CARGO_TARGET_DIR is ~/targets/<name>, kept
between calls with the same name, so a rerun rebuilds only what changed. Calls
with one name take turns; different names run at once. The command is shell
text, as with scripts/aws/ssm.sh, and runs under `timeout` (default 10800 s) in
its own systemd unit capped at --mem (default 64G, no swap) with core dumps off.
Its environment has PATH starting with ~/symbolic-python/bin (Python 3.11),
GH_TOKEN, and the cache ~/.cache/dive holding the oracle, the Examples corpus
and the Recomp-Verify inputs.

Full output goes to ~/logs/<name>-<n>.log. The script waits, then prints the
exit code and the last 150 lines, and exits with the command's status: 124 is a
timeout, 137 a kill (often --mem), 99 a failed checkout and 98 a run that ended
without an exit code. --detach prints the run id and returns; --wait <id>
resumes waiting. Interrupting the script leaves the run going. --fetch copies a
file (a path relative to /home/gate, or absolute) back as gzip+base64 chunks
under SSM's 24 KB output limit, to <local-path> (default: its base name).
--clean removes the name's worktree and target.

Needs AWS_PROFILE (an SSO profile for the dive account); AWS_REGION defaults to
us-east-1. Each SSM command is polled with one `aws ssm list-command-invocations
--details` call per interval, backing off from 2 s to 15 s while its status is
unchanged, for at most 600 s in all. Short output without stderr comes from that
poll; other output takes one `get-command-invocation`. Tests:
scripts/aws/test-remote-run.py.
"""

from __future__ import annotations

import argparse
import base64
import binascii
import gzip
import json
import os
import random
import re
import shlex
import subprocess
import sys
import time
import zlib

SELF = "scripts/aws/remote-run.py"
H = "/home/gate"
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")
RUN_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*-[0-9]+")
REF = re.compile(r"[A-Za-z0-9][A-Za-z0-9_./-]*")
TERMINAL = frozenset({"Success", "Failed", "Cancelled", "TimedOut"})
POLL_FIRST, POLL_MAX, POLL_BUDGET = 2.0, 15.0, 600.0
# list-command-invocations cuts plugin output at 2500 characters and appends
# stderr after this marker; such output is read again in full.
PLUGIN_LIMIT = 2400
STDERR_MARK = "----------ERROR-------"
CHUNK = 20000

# Runs as `gate` in the run's unit: job <ref> <name> <n> <timeout>.
JOB = r'''set -u
ulimit -c 0
source ~/.cargo/env
REF=$1 NAME=$2 N=$3 TO=$4
L=~/logs/$NAME-$N W=~/wt/$NAME
g() { flock ~/git.lock git "$@"; }
exec 8>~/locks/"$NAME".lock
echo "### $NAME-$N waiting for earlier runs of $NAME" > "$L.log"
flock 8
{
  g -C ~/dive fetch -q origin '+refs/heads/*:refs/remotes/origin/*' '+refs/pull/*/head:refs/remotes/pr/*'
  SHA=$(g -C ~/dive rev-parse -q --verify "origin/$REF^{commit}" || g -C ~/dive rev-parse -q --verify "$REF^{commit}")
  if [ -z "$SHA" ]; then false
  elif [ -d "$W" ]; then g -C "$W" checkout -q --force --detach "$SHA" && g -C "$W" clean -fdq
  else g -C ~/dive worktree prune && g -C ~/dive worktree add -q --detach "$W" "$SHA"
  fi
} >> "$L.log" 2>&1 || { echo "### checkout of $REF failed" >> "$L.log"; echo 99 > "$L.rc"; exit 0; }
cd "$W" || { echo 99 > "$L.rc"; exit 0; }
export CARGO_TARGET_DIR=~/targets/$NAME CARGO_INCREMENTAL=0 GH_TOKEN
GH_TOKEN=$(cat ~/.gh-token); PATH=~/symbolic-python/bin:$PATH
echo "### $NAME-$N: $REF = $SHA, started $(date -u +%FT%TZ), timeout ${TO}s" >> "$L.log"
start=$(date +%s)
timeout --kill-after=60 "$TO" bash "$L.cmd" >> "$L.log" 2>&1 < /dev/null; rc=$?
echo "### $NAME-$N: exit $rc after $(( $(date +%s) - start ))s" >> "$L.log"
echo "$rc" > "$L.rc"'''

# Runs as root through SSM: start <ref> <name> <timeout> <mem> <command-b64> <job-b64>.
START = r'''set -eu
REF=$1 NAME=$2 TO=$3 MEM=$4 H=/home/gate
test -f $H/SETUP_DONE || { echo not-ready; exit 0; }
as() { runuser -u gate -- env HOME=$H "$@"; }
as mkdir -p $H/logs $H/locks
N=$(as flock $H/locks/"$NAME".count.lock sh -c 'n=$(( $(cat "$1" 2>/dev/null || echo 0) + 1 )); echo $n > "$1"; echo $n' _ $H/locks/"$NAME".count)
echo "$5" | base64 -d | as tee $H/logs/"$NAME-$N".cmd > /dev/null
echo "$6" | base64 -d | as tee $H/logs/"$NAME-$N".job > /dev/null
systemd-run -q --unit=review-"$NAME-$N" --uid=gate --setenv=HOME=$H --working-directory=$H \
  -p LimitCORE=0 -p MemoryMax="$MEM" -p MemorySwapMax=0 bash $H/logs/"$NAME-$N".job "$REF" "$NAME" "$N" "$TO"
echo "started $NAME-$N"'''


class Fail(Exception):
    """Stop with ``message`` on stderr and exit status ``code``."""

    def __init__(self, message: str, code: int) -> None:
        super().__init__(message)
        self.code = code


def say(line: str = "") -> None:
    """Print a line to stdout at once, as the shell script did."""
    print(line, flush=True)


def squeeze(text: str) -> str:
    """``text`` with all whitespace removed (the script's ``tr -d '[:space:]'``)."""
    return "".join(text.split())


def b64(text: str) -> str:
    """Base64 of ``text`` plus a newline (the script's ``B``)."""
    return base64.b64encode((text + "\n").encode()).decode()


class Node:
    """SSM access to one instance."""

    def __init__(self, instance: str) -> None:
        self.instance = instance
        self.env = dict(os.environ, AWS_PAGER="")
        self.env["AWS_REGION"] = os.environ.get("AWS_REGION") or "us-east-1"

    def aws(self, *args: str) -> str | None:
        """Run ``aws ssm ARGS``; its stdout, or None when it fails."""
        proc = subprocess.run(["aws", "ssm", *args], env=self.env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, check=False)
        return proc.stdout if proc.returncode == 0 else None

    def poll(self, command_id: str) -> tuple[str | None, str | None]:
        """One poll: this instance's status and plugin output, or Nones."""
        raw = self.aws("list-command-invocations", "--command-id", command_id, "--details", "--output", "json")
        try:
            invocations = json.loads(raw)["CommandInvocations"] if raw else []
        except (ValueError, KeyError, TypeError):
            return None, None
        for inv in invocations:
            if inv.get("InstanceId") == self.instance:
                plugins = inv.get("CommandPlugins") or [{}]
                return inv.get("Status"), plugins[0].get("Output")
        return None, None

    def run(self, command: str) -> tuple[bool, str]:
        """Run a short shell command as root; whether its stdout was read, and the stdout.

        The command is polled until it finishes or 600 s of polling pass, then
        its stdout (so far) is read, as the shell script's ``run`` did.
        """
        params = json.dumps({"commands": [command], "executionTimeout": ["600"]}, separators=(",", ":"))
        sent = self.aws("send-command", "--instance-ids", self.instance, "--document-name", "AWS-RunShellScript",
                        "--parameters", params, "--query", "Command.CommandId", "--output", "text")
        if sent is None:
            return False, ""
        command_id = sent.strip()
        waited, interval, last = 0.0, POLL_FIRST, None
        status, output = None, None
        while waited < POLL_BUDGET:
            step = min(interval, POLL_BUDGET - waited)
            time.sleep(step)
            waited += step
            status, output = self.poll(command_id)
            if status in TERMINAL:
                break
            interval = POLL_FIRST if status != last else min(interval * 2, POLL_MAX)
            last = status
        if (status in TERMINAL and output is not None and STDERR_MARK not in output
                and len(output.encode()) < PLUGIN_LIMIT):
            return True, output
        raw = self.aws("get-command-invocation", "--command-id", command_id, "--instance-id", self.instance,
                       "--query", "StandardOutputContent", "--output", "json")
        try:
            text = json.loads(raw) if raw is not None else None
        except ValueError:
            text = None
        if not isinstance(text, str):
            return False, ""
        return True, text

    def show(self, command: str) -> None:
        """Run ``command`` and print its stdout as the aws CLI's text output would."""
        ok, out = self.run(command)
        if ok:
            sys.stdout.write(out + "\n")
            sys.stdout.flush()


def shell_exit(rc: str) -> int:
    """The status bash's ``exit "$rc"`` gives."""
    try:
        return int(rc, 10) & 0xFF
    except ValueError:
        print(f"{SELF}: exit: {rc}: numeric argument required", file=sys.stderr)
        return 2


def valid_name(name: str) -> None:
    """Reject a name that cannot be a worktree or unit name."""
    if not NAME.fullmatch(name):
        raise Fail(f"bad name: {name}", 2)


def need(args: list[str], index: int, what: str) -> str:
    """``args[index]`` (1-based, as the shell's positional parameters), or fail like ``${n:?what}``."""
    if len(args) < index or not args[index - 1]:
        raise Fail(f"{SELF}: {index}: {what}", 1)
    return args[index - 1]


def wait_run(node: Node, run_id: str) -> int:
    """Wait for run ``run_id`` (<name>-<n>), print its tail and return its status."""
    if not RUN_ID.fullmatch(run_id):
        raise Fail(f"bad run id: {run_id}", 2)
    log = f"{H}/logs/{run_id}.log"
    while True:
        _, out = node.run(f"cat {H}/logs/{run_id}.rc 2>/dev/null || systemctl is-active review-{run_id}.service")
        state = squeeze(out)
        if state in ("", "active", "activating"):
            time.sleep(20)
            continue
        if state in ("inactive", "failed", "unknown"):
            say(f"run {run_id} ended without an exit code; see {log}")
            rc = "98"
        else:
            rc = state
        break
    say(f"--- last 150 lines of {log}")
    node.show(f"tail -n 150 {log} | tail -c 22000")
    say(f"--- {run_id} exit {rc}")
    return shell_exit(rc)


def clean(node: Node, name: str) -> int:
    """Remove a name's worktree and target on the node."""
    valid_name(name)
    lock, git = f"{H}/locks/{name}.lock", f"{H}/git.lock"
    node.show(f"runuser -u gate -- env HOME={H} flock -w 10 {lock} sh -c 'flock {git} git -C {H}/dive worktree "
              f"remove --force {H}/wt/{name} 2>/dev/null; rm -rf {H}/wt/{name} {H}/targets/{name}; flock {git} "
              f"git -C {H}/dive worktree prune' && echo cleaned {name} || echo '{name} is busy or missing'")
    return 0


def basename(path: str) -> str:
    """The coreutils ``basename`` of ``path``."""
    stripped = path.rstrip("/")
    return stripped.rsplit("/", 1)[-1] if stripped else "/"


def fetch(node: Node, src: str, dest: str) -> int:
    """Copy a node file back in gzip+base64 chunks."""
    if not src.startswith("/"):
        src = f"{H}/{src}"
    quoted = shlex.quote(src)
    tmp = f"/tmp/fetch-{random.randrange(32768)}{random.randrange(32768)}.b64"
    _, out = node.run(f"gzip -c {quoted} 2>/dev/null | base64 -w0 > {tmp} && test -s {tmp} && stat -c %s {tmp}")
    size = squeeze(out)
    if not re.fullmatch(r"[0-9]+", size):
        print(f"cannot read {src} on {node.instance}", file=sys.stderr)
        node.run(f"rm -f {tmp}")
        return 1
    parts = []
    for off in range(1, int(size) + 1, CHUNK):
        parts.append(squeeze(node.run(f"tail -c +{off} {tmp} | head -c {CHUNK}")[1]))
    node.run(f"rm -f {tmp}")
    encoded = "".join(parts)
    if str(len(encoded)) == size:
        try:
            data = gzip.decompress(base64.b64decode(encoded, validate=True))
        except (binascii.Error, OSError, EOFError, zlib.error):
            pass
        else:
            with open(dest, "wb") as handle:
                handle.write(data)
            say(f"fetched {src} to {dest}")
            return 0
    print(f"fetch of {src} was incomplete", file=sys.stderr)
    return 1


def start(node: Node, args: list[str]) -> int:
    """Start a run from ``<ref> <name> [options] -- <command...>`` and wait for it unless detached."""
    ref = need(args, 1, "ref")
    name = need(args, 2, "name")
    valid_name(name)
    if not REF.fullmatch(ref):
        raise Fail(f"bad ref: {ref}", 2)
    timeout, mem, detach = "10800", "64G", False
    rest = args[2:]
    while rest:
        opt = rest[0]
        if opt in ("--timeout", "--mem"):
            if len(rest) < 2:
                raise Fail(f"{SELF}: {opt} needs a value", 1)
            if opt == "--timeout":
                timeout = rest[1]
            else:
                mem = rest[1]
            rest = rest[2:]
        elif opt == "--detach":
            detach, rest = True, rest[1:]
        elif opt == "--":
            rest = rest[1:]
            break
        else:
            raise Fail(f"unknown option: {opt} (put the command after --)", 2)
    if not rest:
        raise Fail("no command given after --", 2)
    if not re.fullmatch(r"[1-9][0-9]*", timeout):
        raise Fail("--timeout takes seconds", 2)
    if not re.fullmatch(r"[1-9][0-9]*[KMGT]?", mem):
        raise Fail("--mem takes a size such as 32G", 2)
    script = f"echo {b64(START)} | base64 -d | bash -s -- {ref} {name} {timeout} {mem} {b64(' '.join(rest))} {b64(JOB)}"
    while True:
        ok, out = node.run(script)
        out = out.rstrip("\n")
        if ok and out != "not-ready":
            break
        if out != "not-ready":
            raise Fail(f"could not reach {node.instance} over SSM", 1)
        say("review node still setting up")
        time.sleep(60)
    if not out.startswith("started "):
        raise Fail(f"start failed on {node.instance}: {out}", 1)
    run_id = out[len("started "):]
    say(f"run {run_id} on {node.instance}: {ref} in ~/wt/{name}; log {H}/logs/{run_id}.log")
    if detach:
        say(f"resume with: {SELF} {node.instance} --wait {run_id}")
        return 0
    say(f"waiting; if interrupted, resume with: {SELF} {node.instance} --wait {run_id}")
    return wait_run(node, run_id)


def parser() -> argparse.ArgumentParser:
    """The parser behind ``--help``; the arguments themselves are read as the shell script read them."""
    doc = __doc__ or ""
    return argparse.ArgumentParser(prog=SELF, usage="\n" + doc.split("\n\n", 2)[1].removeprefix("Usage:\n"),
                                   description=doc.split("\n\n", 2)[2],
                                   formatter_class=argparse.RawDescriptionHelpFormatter)


def main(argv: list[str]) -> int:
    """Dispatch on the arguments after the program name."""
    if argv[:1] in (["-h"], ["--help"]):
        parser().parse_args(["--help"])
    if not os.environ.get("AWS_PROFILE"):
        raise Fail(f"{SELF}: AWS_PROFILE: set AWS_PROFILE", 1)
    instance = need(argv, 1, "instance id")
    node = Node(instance)
    args = argv[1:]
    mode = args[0] if args else ""
    if mode == "--wait":
        return wait_run(node, need(args, 2, "run id"))
    if mode == "--clean":
        return clean(node, need(args, 2, "name"))
    if mode == "--fetch":
        src = need(args, 2, "remote path")
        dest = args[2] if len(args) > 2 and args[2] else basename(src)
        return fetch(node, src, dest)
    return start(node, args)


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Fail as fail:
        print(fail, file=sys.stderr)
        sys.exit(fail.code)
    except KeyboardInterrupt:
        sys.exit(130)
