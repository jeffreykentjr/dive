#!/usr/bin/env python3
"""Offline tests for scripts/aws/remote-run.py.

A fake ``aws`` on PATH records each call and replays canned SSM responses, and
a fake clock replaces real sleeps, so nothing reaches AWS and a five-minute
wait takes milliseconds. The tests pin what callers see: stdout, stderr, exit
codes and the shell text sent to the node.

They run against the Python port by default. Set ``REMOTE_RUN_SH`` to the old
shell script (``git show <rev>:scripts/aws/remote-run.sh > /tmp/remote-run.sh``)
to run the shared behaviour against it; tests of new behaviour skip there.
The shell target also needs bash, jq, base64 and gzip.
"""

from __future__ import annotations

import base64
import gzip
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest

HERE = Path(__file__).resolve().parent
PORT = HERE / "remote-run.py"
SHELL = str(Path(os.environ["REMOTE_RUN_SH"]).resolve()) if os.environ.get("REMOTE_RUN_SH") else ""
I = "i-0123456789abcdef0"
H = "/home/gate"

# The fake aws CLI. Scenario keys (all optional):
#   send_fail     send-command exits 255 with nothing on stdout
#   statuses      status sequence per command, consumed one per poll (the last
#                 repeats); default ["Success"]
#   start         outputs of successive start commands
#   rc_after      fake time (s) from which the run's .rc file exists
#   rc            contents of the .rc file once it exists (None: no .rc file)
#   unit          systemctl state while there is no .rc file (default active)
#   unit_after    systemctl state from rc_after on, when rc is None
#   tail          output of the log tail
#   clean         output of the clean command
#   file_b64      base64 that the fetch command leaves in its temporary file
#   short_chunks  chunk reads return 10 characters too few
#   raw_out       stdout of any other command (default empty)
#   raw_err       its stderr; raw_code its ResponseCode (default 0)
#   push_bad      a pushed file's checksum comes back wrong
FAKE_AWS = r'''
import base64, gzip, hashlib, json, os, re, resource, sys
from pathlib import Path

state = Path(os.environ["FAKE_AWS_STATE"])
scenario = json.loads((state / "scenario.json").read_text())
argv = sys.argv[1:]

def flag(name):
    return argv[argv.index(name) + 1] if name in argv else None

def clock():
    p = state / "clock"
    return float(p.read_text()) if p.exists() else 0.0

def load(name, default):
    p = state / name
    return json.loads(p.read_text()) if p.exists() else default

def save(name, value):
    (state / name).write_text(json.dumps(value))

def respond(cmd):
    t = clock()
    m = re.search(r"logs/(\S+)\.rc 2>/dev/null \|\| systemctl is-active", cmd)
    if m:
        after = scenario.get("rc_after", 0)
        if t >= after and scenario.get("rc") is not None:
            return scenario["rc"] + "\n"
        if t >= after and "unit_after" in scenario:
            return scenario["unit_after"] + "\n"
        return scenario.get("unit", "active") + "\n"
    if "| base64 -d | bash -s --" in cmd:
        n = load("starts", 0)
        save("starts", n + 1)
        outs = scenario.get("start", ["started job-1"])
        return outs[min(n, len(outs) - 1)] + "\n"
    if cmd.startswith("tail -n 150 "):
        return scenario.get("tail", "")
    if "worktree remove" in cmd:
        return scenario.get("clean", "") + "\n"
    if "| base64 -w0 >" in cmd:
        data = scenario.get("file_b64")
        return "" if data is None else f"{len(data)}\n"
    m = re.match(r"tail -c \+(\d+) (\S+) \| head -c (\d+)$", cmd)
    if m:
        off, n = int(m.group(1)), int(m.group(3))
        if scenario.get("short_chunks"):
            n -= 10
        return scenario["file_b64"][off - 1:off - 1 + n]
    m = re.search(r"echo (\S+) \| base64 -d \| gunzip > ", cmd)
    if m:
        digest = hashlib.sha256(gzip.decompress(base64.b64decode(m.group(1)))).hexdigest()
        return ("0" * 64 if scenario.get("push_bad") else digest) + "\n"
    return scenario.get("raw_out", "")

def status(cid):
    polls = load("polls", {})
    k = polls.get(cid, 0)
    polls[cid] = k + 1
    save("polls", polls)
    seq = scenario.get("statuses", ["Success"])
    return seq[min(k, len(seq) - 1)]

def emit(value, output):
    if output == "json":
        print(json.dumps(value))
    else:
        print(value)

def main():
    cmds = load("commands", {})
    sub = argv[1] if len(argv) > 1 else ""
    if sub == "send-command":
        if scenario.get("send_fail"):
            print("An error occurred (fake)", file=sys.stderr)
            return 255
        cid = f"cmd-{len(cmds) + 1}"
        text = json.loads(flag("--parameters"))["commands"][0]
        cmds[cid] = {"text": text, "out": respond(text), "instance": flag("--instance-ids")}
        save("commands", cmds)
        print(cid)
        return 0
    cid = flag("--command-id")
    if cid not in cmds:
        print("An error occurred (InvocationDoesNotExist)", file=sys.stderr)
        return 254
    c = cmds[cid]
    if sub == "get-command-invocation":
        q = flag("--query")
        if q == "Status":
            emit(status(cid), flag("--output"))
        elif q == "StandardOutputContent":
            emit(c["out"], flag("--output"))
        elif q is None:
            seq = scenario.get("statuses", ["Success"])
            emit({"Status": seq[-1], "StandardOutputContent": c["out"],
                  "StandardErrorContent": scenario.get("raw_err", ""),
                  "ResponseCode": scenario.get("raw_code", 0)}, flag("--output"))
        else:
            return 252
        return 0
    if sub == "list-command-invocations" and "--details" in argv:
        st = status(cid)
        done = st in ("Success", "Failed", "Cancelled", "TimedOut")
        out = c["out"][:2500] if done else ""
        inv = {"CommandId": cid, "InstanceId": c["instance"], "Status": st,
               "CommandPlugins": [{"Name": "aws:runShellScript", "Status": st, "Output": out}]}
        print(json.dumps({"CommandInvocations": [inv]}))
        return 0
    return 252

rc = main()
ru = resource.getrusage(resource.RUSAGE_SELF)
with open(state / "calls.jsonl", "a") as log:
    log.write(json.dumps({"argv": argv, "clock": clock(), "cpu": ru.ru_utime + ru.ru_stime}) + "\n")
sys.exit(rc)
'''

# The shell script sleeps through `sleep`; the port through time.sleep, which
# BOOT replaces. Both advance one fake clock and log each sleep.
FAKE_SLEEP = r'''
import json, os, sys
from pathlib import Path
state = Path(os.environ["FAKE_AWS_STATE"])
p = state / "clock"
s = float(sys.argv[1])
p.write_text(str((float(p.read_text()) if p.exists() else 0.0) + s))
with open(state / "sleeps.jsonl", "a") as log:
    log.write(json.dumps(s) + "\n")
'''

BOOT = r'''
import json, os, runpy, sys, time
from pathlib import Path
state = Path(os.environ["FAKE_AWS_STATE"])
def fake_sleep(s):
    p = state / "clock"
    p.write_text(str((float(p.read_text()) if p.exists() else 0.0) + s))
    with open(state / "sleeps.jsonl", "a") as log:
        log.write(json.dumps(s) + "\n")
time.sleep = fake_sleep
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name="__main__")
'''

# The job and start scripts exactly as the shell script sends them.
OLD_JOB = r'''set -u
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
export CARGO_TARGET_DIR=~/targets/$NAME CARGO_INCREMENTAL=0 GH_TOKEN DIVE_SYMBOLIC_PYTHON=~/symbolic-python/bin/python
GH_TOKEN=$(cat ~/.gh-token); PATH=~/symbolic-python/bin:$PATH
echo "### $NAME-$N: $REF = $SHA, started $(date -u +%FT%TZ), timeout ${TO}s" >> "$L.log"
start=$(date +%s)
timeout --kill-after=60 "$TO" bash "$L.cmd" >> "$L.log" 2>&1 < /dev/null; rc=$?
echo "### $NAME-$N: exit $rc after $(( $(date +%s) - start ))s" >> "$L.log"
echo "$rc" > "$L.rc"'''
OLD_START = r'''set -eu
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
PASSTHROUGH = " DIVE_SYMBOLIC_PYTHON=~/symbolic-python/bin/python"
# The Python port keeps core dumps (#1858): it routes them to systemd-coredump
# with size caps and lifts the unit's and the job's core limits.
CORES = r"""cores() {
  test -x /usr/lib/systemd/systemd-coredump ||
    DEBIAN_FRONTEND=noninteractive apt-get -o DPkg::Lock::Timeout=300 install -yq systemd-coredump
  mkdir -p /etc/systemd/coredump.conf.d
  printf '[Coredump]\nStorage=external\nCompress=yes\nProcessSizeMax=16G\nExternalSizeMax=16G\nMaxUse=32G\nKeepFree=64G\n' \
    > /etc/systemd/coredump.conf.d/dive.conf
  sysctl -q -p /usr/lib/sysctl.d/50-coredump.conf
}
cores > /dev/null 2>&1 || true
"""
READY = "test -f $H/SETUP_DONE || { echo not-ready; exit 0; }\n"
START = OLD_START.replace(READY, READY + CORES).replace("-p LimitCORE=0 ", "-p LimitCORE=infinity ")
JOB = OLD_JOB.replace(PASSTHROUGH, "").replace("ulimit -c 0\n", "ulimit -c unlimited\n")


def b64(text: str) -> str:
    """What the script's B() sends for ``text``."""
    return base64.b64encode((text + "\n").encode()).decode()


class Result:
    """One script run: exit code, output, and what the fakes recorded."""

    def __init__(self, proc: subprocess.CompletedProcess, state: Path) -> None:
        self.code = proc.returncode
        self.out = proc.stdout
        self.err = proc.stderr
        calls = state / "calls.jsonl"
        self.calls = [json.loads(x) for x in calls.read_text().splitlines()] if calls.exists() else []
        sleeps = state / "sleeps.jsonl"
        self.sleeps = [json.loads(x) for x in sleeps.read_text().splitlines()] if sleeps.exists() else []
        cmds = state / "commands"
        self.commands = [c["text"] for c in json.loads(cmds.read_text()).values()] if cmds.exists() else []


class Harness:
    """A temporary state directory with the fakes on PATH."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.state = root / "state"
        self.state.mkdir()
        self.bin = root / "bin"
        self.bin.mkdir()
        self.boot = root / "boot.py"
        self.boot.write_text(BOOT)
        for name, body in (("aws", FAKE_AWS), ("sleep", FAKE_SLEEP)):
            p = self.bin / name
            p.write_text(f"#!{sys.executable}\n{body}")
            p.chmod(0o755)

    def run(self, *args: str, scenario: dict | None = None, env: dict | None = None, cwd: Path | None = None) -> Result:
        for stale in self.state.iterdir():
            stale.unlink()
        (self.state / "scenario.json").write_text(json.dumps(scenario or {}))
        e = {"PATH": f"{self.bin}{os.pathsep}/usr/bin:/bin", "HOME": str(self.root),
             "FAKE_AWS_STATE": str(self.state), "AWS_PROFILE": "test", "LC_ALL": "C"}
        if env is not None:
            e.update(env)
            e = {k: v for k, v in e.items() if v is not None}
        if SHELL:
            argv = ["bash", SHELL, *args]
        else:
            argv = [sys.executable, "-I", str(self.boot), str(PORT), *args]
        proc = subprocess.run(argv, env=e, cwd=cwd or self.root, capture_output=True, text=True, timeout=120)
        return Result(proc, self.state)


class RemoteRunCase(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.h = Harness(Path(self._tmp.name))

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def run_script(self, *args: str, **kw) -> Result:
        return self.h.run(*args, **kw)

    @property
    def self_name(self) -> str:
        return "scripts/aws/remote-run.sh" if SHELL else "scripts/aws/remote-run.py"


class Usage(RemoteRunCase):
    """Argument errors exit before any aws call."""

    def check(self, args: tuple[str, ...], code: int, message: str, **kw) -> None:
        r = self.run_script(*args, **kw)
        self.assertEqual(r.code, code, r.err)
        self.assertIn(message, r.err)
        self.assertEqual(r.out, "")
        self.assertEqual(r.calls, [])

    def test_needs_aws_profile(self) -> None:
        self.check((I, "main", "job", "--", "true"), 1, "AWS_PROFILE: set AWS_PROFILE", env={"AWS_PROFILE": None})
        self.check((I, "main", "job", "--", "true"), 1, "AWS_PROFILE: set AWS_PROFILE", env={"AWS_PROFILE": ""})

    def test_missing_positionals(self) -> None:
        self.check((), 1, "1: instance id")
        self.check((I,), 1, "1: ref")
        self.check((I, "main"), 1, "2: name")
        self.check((I, "--wait"), 1, "2: run id")
        self.check((I, "--clean"), 1, "2: name")
        self.check((I, "--fetch"), 1, "2: remote path")

    def test_bad_values(self) -> None:
        self.check((I, "main", "-job", "--", "true"), 2, "bad name: -job")
        self.check((I, "main", "a b", "--", "true"), 2, "bad name: a b")
        self.check((I, "ma;in", "job", "--", "true"), 2, "bad ref: ma;in")
        self.check((I, "--wait", "job"), 2, "bad run id: job")
        self.check((I, "--clean", "a/b"), 2, "bad name: a/b")
        self.check((I, "main", "job", "--timeout", "0", "--", "true"), 2, "--timeout takes seconds")
        self.check((I, "main", "job", "--timeout", "1h", "--", "true"), 2, "--timeout takes seconds")
        self.check((I, "main", "job", "--mem", "lots", "--", "true"), 2, "--mem takes a size such as 32G")

    def test_options(self) -> None:
        self.check((I, "main", "job", "--bogus", "--", "true"), 2, "unknown option: --bogus (put the command after --)")
        self.check((I, "main", "job", "true"), 2, "unknown option: true (put the command after --)")
        self.check((I, "main", "job"), 2, "no command given after --")
        self.check((I, "main", "job", "--detach"), 2, "no command given after --")
        self.check((I, "main", "job", "--"), 2, "no command given after --")
        r = self.run_script(I, "main", "job", "--timeout")
        self.assertEqual(r.code, 1)
        self.assertEqual(r.calls, [])

    @unittest.skipIf(SHELL, "the shell script has no --help")
    def test_help(self) -> None:
        r = self.run_script("--help", env={"AWS_PROFILE": None})
        self.assertEqual(r.code, 0, r.err)
        self.assertIn("usage:", r.out)
        self.assertIn("--wait", r.out)
        self.assertEqual(r.calls, [])


class Start(RemoteRunCase):
    def start_payload(self, r: Result) -> list[str]:
        starts = [c for c in r.commands if "| base64 -d | bash -s --" in c]
        self.assertTrue(starts)
        m = re.fullmatch(r"echo (\S+) \| base64 -d \| bash -s -- (.*)", starts[0])
        self.assertIsNotNone(m, starts[0])
        return [base64.b64decode(m.group(1)).decode(), *m.group(2).split(" ")]

    def test_detach(self) -> None:
        r = self.run_script(I, "main", "job", "--detach", "--", "cargo", "test", "-p", "x y",
                            scenario={"start": ["started job-3"]})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(r.out, f"run job-3 on {I}: main in ~/wt/job; log {H}/logs/job-3.log\n"
                                f"resume with: {self.self_name} {I} --wait job-3\n")
        self.assertEqual(r.err, "")
        start, ref, name, to, mem, cmd, job = self.start_payload(r)
        self.assertEqual(start, (OLD_START if SHELL else START) + "\n")
        self.assertEqual((ref, name, to, mem), ("main", "job", "10800", "64G"))
        self.assertEqual(base64.b64decode(cmd).decode(), "cargo test -p x y\n")
        expected = OLD_JOB if SHELL else JOB
        self.assertEqual(base64.b64decode(job).decode(), expected + "\n")
        self.assertEqual(cmd, b64("cargo test -p x y"))
        sent = [c for c in r.calls if c["argv"][:2] == ["ssm", "send-command"]]
        self.assertEqual(len(sent), 1)
        argv = sent[0]["argv"]
        self.assertEqual(argv[argv.index("--instance-ids") + 1], I)
        self.assertEqual(argv[argv.index("--document-name") + 1], "AWS-RunShellScript")
        params = json.loads(argv[argv.index("--parameters") + 1])
        self.assertEqual(params["executionTimeout"], ["600"])

    @unittest.skipIf(SHELL, "the shell script turns core dumps off")
    def test_core_dumps_go_to_systemd_coredump(self) -> None:
        r = self.run_script(I, "main", "job", "--detach", "--", "true", scenario={"start": ["started job-1"]})
        start, *_, job = self.start_payload(r)
        job = base64.b64decode(job).decode()
        self.assertIn("-p LimitCORE=infinity ", start)
        self.assertNotIn("LimitCORE=0", start)
        self.assertIn("ulimit -c unlimited\n", job)
        self.assertNotIn("ulimit -c 0", job)
        # Dumps leave the unit through the coredump helper, with per-dump and total caps.
        self.assertIn("sysctl -q -p /usr/lib/sysctl.d/50-coredump.conf", start)
        for cap in ("Storage=external", "Compress=yes", "ProcessSizeMax=16G", "MaxUse=32G", "KeepFree=64G"):
            self.assertIn(cap, start)
        # A node that cannot set this up still starts the run.
        self.assertIn("cores > /dev/null 2>&1 || true\n", start)
        self.assertLess(start.index("cores > /dev/null"), start.index("systemd-run"))

    @unittest.skipIf(SHELL, "the shell script passes DIVE_SYMBOLIC_PYTHON")
    def test_no_symbolic_python_passthrough(self) -> None:
        r = self.run_script(I, "main", "job", "--detach", "--", "true", scenario={"start": ["started job-1"]})
        job = base64.b64decode(self.start_payload(r)[6]).decode()
        self.assertNotIn("DIVE_SYMBOLIC_PYTHON", job)
        self.assertIn("PATH=~/symbolic-python/bin:$PATH", job)

    def test_timeout_and_mem(self) -> None:
        r = self.run_script(I, "pr/12", "job.x_1", "--timeout", "60", "--mem", "8G", "--detach", "--", "true",
                            scenario={"start": ["started job.x_1-2"]})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(self.start_payload(r)[1:5], ["pr/12", "job.x_1", "60", "8G"])

    def test_waits_for_setup(self) -> None:
        r = self.run_script(I, "main", "job", "--detach", "--", "true",
                            scenario={"start": ["not-ready", "not-ready", "started job-1"]})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(r.out.splitlines()[:2], ["review node still setting up"] * 2)
        self.assertEqual(r.sleeps.count(60), 2)

    def test_unreachable(self) -> None:
        r = self.run_script(I, "main", "job", "--", "true", scenario={"send_fail": True})
        self.assertEqual(r.code, 1)
        self.assertEqual(r.err, f"could not reach {I} over SSM\n")
        self.assertEqual(r.out, "")

    def test_start_failed(self) -> None:
        r = self.run_script(I, "main", "job", "--", "true", scenario={"start": ["oops"]})
        self.assertEqual(r.code, 1)
        self.assertEqual(r.err, f"start failed on {I}: oops\n")

    def test_start_then_wait(self) -> None:
        r = self.run_script(I, "main", "job", "--", "true",
                            scenario={"start": ["started job-4"], "rc": "0", "tail": "built\nok\n"})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(r.out, f"run job-4 on {I}: main in ~/wt/job; log {H}/logs/job-4.log\n"
                                f"waiting; if interrupted, resume with: {self.self_name} {I} --wait job-4\n"
                                f"--- last 150 lines of {H}/logs/job-4.log\nbuilt\nok\n\n--- job-4 exit 0\n")


class Wait(RemoteRunCase):
    def test_exit_codes(self) -> None:
        for rc, code in (("0", 0), ("3", 3), ("124", 124), ("137", 137), ("99", 99), ("300", 44)):
            with self.subTest(rc=rc):
                r = self.run_script(I, "--wait", "job-3", scenario={"rc": rc, "tail": "last\n"})
                self.assertEqual(r.code, code, r.err)
                self.assertEqual(r.out, f"--- last 150 lines of {H}/logs/job-3.log\nlast\n\n--- job-3 exit {rc}\n")
                self.h = Harness(Path(tempfile.mkdtemp(dir=self._tmp.name)))

    def test_status_commands(self) -> None:
        r = self.run_script(I, "--wait", "job-3", scenario={"rc": "0"})
        self.assertEqual(r.commands, [f"cat {H}/logs/job-3.rc 2>/dev/null || systemctl is-active review-job-3.service",
                                      f"tail -n 150 {H}/logs/job-3.log | tail -c 22000"])

    def test_ended_without_exit_code(self) -> None:
        for state in ("inactive", "failed", "unknown"):
            with self.subTest(state=state):
                r = self.run_script(I, "--wait", "job-3", scenario={"rc": None, "unit": state, "tail": "x\n"})
                self.assertEqual(r.code, 98, r.err)
                self.assertEqual(r.out, f"run job-3 ended without an exit code; see {H}/logs/job-3.log\n"
                                        f"--- last 150 lines of {H}/logs/job-3.log\nx\n\n--- job-3 exit 98\n")
                self.h = Harness(Path(tempfile.mkdtemp(dir=self._tmp.name)))

    def test_five_minute_wait(self) -> None:
        r = self.run_script(I, "--wait", "job-3", scenario={"rc_after": 300, "rc": "0", "unit": "active"})
        self.assertEqual(r.code, 0, r.err)
        self.assertGreaterEqual(sum(r.sleeps), 300)
        self.assertLess(sum(r.sleeps), 330)
        checks = [c for c in r.commands if ".rc 2>/dev/null" in c]
        self.assertGreaterEqual(len(checks), 14)
        self.assertEqual(r.out, f"--- last 150 lines of {H}/logs/job-3.log\n\n--- job-3 exit 0\n")

    def test_activating_and_unreachable_keep_waiting(self) -> None:
        r = self.run_script(I, "--wait", "job-3",
                            scenario={"rc_after": 50, "rc": "5", "unit": "activating"})
        self.assertEqual(r.code, 5)
        self.assertIn(20, r.sleeps)

    @unittest.skipIf(SHELL, "the shell script polls each instance every 2 s")
    def test_five_minute_wait_call_budget(self) -> None:
        r = self.run_script(I, "--wait", "job-3", scenario={"rc_after": 300, "rc": "0", "unit": "active"})
        self.assertEqual(r.code, 0, r.err)
        subs = [c["argv"][1] for c in r.calls]
        self.assertNotIn("get-command-invocation", subs)
        self.assertLessEqual(len(r.calls), 2 * 16)
        for c in r.calls:
            if c["argv"][1] == "list-command-invocations":
                self.assertIn("--details", c["argv"])


class Poll(RemoteRunCase):
    """How one SSM command is waited for."""

    def test_overall_poll_timeout(self) -> None:
        # A command that never finishes is waited for 600 s in all, then its
        # output so far is printed.
        r = self.run_script(I, "--clean", "job", scenario={"statuses": ["InProgress"], "clean": "cleaned job"})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(sum(r.sleeps), 600)
        self.assertEqual(r.out, "cleaned job\n\n")

    @unittest.skipIf(SHELL, "the shell script polls at a fixed 2 s")
    def test_backoff_resets_on_change(self) -> None:
        seq = ["Pending", "Pending", "InProgress", "InProgress", "InProgress", "InProgress", "InProgress", "Success"]
        r = self.run_script(I, "--clean", "job", scenario={"statuses": seq, "clean": "cleaned job"})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(r.sleeps, [2, 2, 4, 2, 4, 8, 15, 15])
        self.assertEqual(r.out, "cleaned job\n\n")
        polls = [c for c in r.calls if c["argv"][1] == "list-command-invocations"]
        self.assertEqual(len(polls), len(seq))

    @unittest.skipIf(SHELL, "the shell script always reads output with get-command-invocation")
    def test_long_output_is_read_in_full(self) -> None:
        tail = "".join(f"line {n:04d} " + "x" * 60 + "\n" for n in range(150))
        r = self.run_script(I, "--wait", "job-3", scenario={"rc": "0", "tail": tail})
        self.assertEqual(r.code, 0, r.err)
        self.assertIn(tail + "\n--- job-3 exit 0\n", r.out)
        self.assertEqual([c["argv"][1] for c in r.calls].count("get-command-invocation"), 1)

    def test_long_output(self) -> None:
        tail = "".join(f"line {n:04d} " + "x" * 60 + "\n" for n in range(150))
        r = self.run_script(I, "--wait", "job-3", scenario={"rc": "0", "tail": tail})
        self.assertEqual(r.out, f"--- last 150 lines of {H}/logs/job-3.log\n{tail}\n--- job-3 exit 0\n")


class Clean(RemoteRunCase):
    def test_clean(self) -> None:
        r = self.run_script(I, "--clean", "job", scenario={"clean": "cleaned job"})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(r.out, "cleaned job\n\n")
        self.assertEqual(r.commands, [
            f"runuser -u gate -- env HOME={H} flock -w 10 {H}/locks/job.lock sh -c 'flock {H}/git.lock git -C "
            f"{H}/dive worktree remove --force {H}/wt/job 2>/dev/null; rm -rf {H}/wt/job {H}/targets/job; flock "
            f"{H}/git.lock git -C {H}/dive worktree prune' && echo cleaned job || echo 'job is busy or missing'"])

    def test_clean_unreachable_still_exits_0(self) -> None:
        r = self.run_script(I, "--clean", "job", scenario={"send_fail": True})
        self.assertEqual((r.code, r.out), (0, ""))


class Fetch(RemoteRunCase):
    def payload(self, size: int) -> tuple[bytes, str]:
        data = random.Random(size).randbytes(size)
        return data, base64.b64encode(gzip.compress(data)).decode()

    def test_fetch_in_chunks(self) -> None:
        data, enc = self.payload(40000)
        self.assertGreater(len(enc), 40000)
        r = self.run_script(I, "--fetch", "out/report.bin", scenario={"file_b64": enc})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(r.out, f"fetched {H}/out/report.bin to report.bin\n")
        self.assertEqual((self.h.root / "report.bin").read_bytes(), data)
        tmp = re.search(r"> (/tmp/fetch-[0-9]+\.b64) &&", r.commands[0]).group(1)
        self.assertEqual(r.commands[0], f"gzip -c {H}/out/report.bin 2>/dev/null | base64 -w0 > {tmp} && "
                                        f"test -s {tmp} && stat -c %s {tmp}")
        chunks = [f"tail -c +{off} {tmp} | head -c 20000" for off in range(1, len(enc) + 1, 20000)]
        self.assertEqual(r.commands[1:], [*chunks, f"rm -f {tmp}"])

    def test_fetch_to_path(self) -> None:
        data, enc = self.payload(100)
        r = self.run_script(I, "--fetch", "/var/log/x.log", "got.log", scenario={"file_b64": enc})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(r.out, "fetched /var/log/x.log to got.log\n")
        self.assertEqual((self.h.root / "got.log").read_bytes(), data)

    def test_cannot_read(self) -> None:
        r = self.run_script(I, "--fetch", "nope", scenario={})
        self.assertEqual(r.code, 1)
        self.assertEqual(r.err, f"cannot read {H}/nope on {I}\n")
        self.assertEqual(r.out, "")
        self.assertTrue(r.commands[-1].startswith("rm -f /tmp/fetch-"))

    def test_incomplete(self) -> None:
        _, enc = self.payload(30000)
        r = self.run_script(I, "--fetch", "big", scenario={"file_b64": enc, "short_chunks": True})
        self.assertEqual(r.code, 1)
        self.assertEqual(r.err, f"fetch of {H}/big was incomplete\n")
        self.assertFalse((self.h.root / "big").exists() and (self.h.root / "big").stat().st_size)



@unittest.skipIf(SHELL, "raw mode is new in the port")
class Raw(RemoteRunCase):
    """--raw: status, stdout, stderr and an exit status that reflects the command."""

    def test_success(self) -> None:
        r = self.run_script(I, "--raw", "uptime", "-p", scenario={"raw_out": "up 3 hours"})
        self.assertEqual(r.code, 0, r.err)
        self.assertEqual(r.out, "[Success]\nup 3 hours\n")
        self.assertEqual(r.commands, ["uptime -p"])
        send = next(c["argv"] for c in r.calls if c["argv"][1] == "send-command")
        params = json.loads(send[send.index("--parameters") + 1])
        self.assertEqual(params["executionTimeout"], ["3600"])

    def test_stderr_and_failed_status(self) -> None:
        r = self.run_script(I, "--raw", "--", "false", scenario={
            "statuses": ["InProgress", "Failed"], "raw_out": "partial\n", "raw_err": "boom", "raw_code": 3})
        self.assertEqual(r.code, 3)
        self.assertEqual(r.out, "[Failed]\npartial\n--- stderr\nboom\n")

    def test_failed_without_a_code_and_timed_out(self) -> None:
        r = self.run_script(I, "--raw", "x", scenario={"statuses": ["Failed"], "raw_code": -1})
        self.assertEqual(r.code, 1)
        r = self.run_script(I, "--raw", "x", scenario={"statuses": ["TimedOut"]})
        self.assertEqual((r.code, r.out), (124, "[TimedOut]\n"))
        r = self.run_script(I, "--raw", "x", scenario={"statuses": ["Cancelled"]})
        self.assertEqual(r.code, 1)

    def test_timeout_bounds_the_wait(self) -> None:
        r = self.run_script(I, "--raw", "--timeout", "7200", "--", "sleep", "9999",
                            scenario={"statuses": ["InProgress"]})
        self.assertEqual(r.code, 1)
        self.assertIn("is still InProgress; it was not waited for", r.err)
        self.assertEqual(sum(r.sleeps), 7320)
        send = next(c["argv"] for c in r.calls if c["argv"][1] == "send-command")
        self.assertEqual(json.loads(send[send.index("--parameters") + 1])["executionTimeout"], ["7200"])

    def test_send_failure_and_usage(self) -> None:
        r = self.run_script(I, "--raw", "true", scenario={"send_fail": True})
        self.assertEqual(r.code, 1)
        self.assertIn("could not send", r.err)
        for args, message in (((I, "--raw"), "no command given"), ((I, "--raw", "--"), "no command given"),
                              ((I, "--raw", "--timeout", "0", "x"), "--timeout takes seconds")):
            r = self.run_script(*args)
            self.assertEqual(r.code, 2, args)
            self.assertIn(message, r.err)
            self.assertEqual(r.calls, [])


@unittest.skipIf(SHELL, "node names are new in the port")
class NodeName(RemoteRunCase):
    def test_name_from_state_file(self) -> None:
        state = self.h.root / "nodes"
        state.write_text(f"# campaign\nsmall={I}\nshard1='i-00000000000000001'\n")
        r = self.run_script("small", "--raw", "true", env={"DIVE_PERF_STATE": str(state)})
        self.assertEqual(r.code, 0, r.err)
        send = next(c["argv"] for c in r.calls if c["argv"][1] == "send-command")
        self.assertEqual(send[send.index("--instance-ids") + 1], I)
        r = self.run_script("shard1", "--raw", "true", env={"DIVE_PERF_STATE": str(state)})
        send = next(c["argv"] for c in r.calls if c["argv"][1] == "send-command")
        self.assertEqual(send[send.index("--instance-ids") + 1], "i-00000000000000001")

    def test_unknown_name(self) -> None:
        state = self.h.root / "nodes"
        state.write_text(f"small={I}\n")
        r = self.run_script("mac", "--raw", "true", env={"DIVE_PERF_STATE": str(state)})
        self.assertEqual(r.code, 2)
        self.assertIn("no node mac in", r.err)
        r = self.run_script("small", "--raw", "true")
        self.assertEqual(r.code, 2)
        self.assertIn("set DIVE_PERF_STATE", r.err)
        self.assertEqual(r.calls, [])


@unittest.skipIf(SHELL, "push is new in the port")
class Push(RemoteRunCase):
    def test_push_checks_the_remote_sha(self) -> None:
        tool = self.h.root / "node-prep.sh"
        tool.write_bytes(b"echo hi\n")
        r = self.run_script(I, "--push", str(tool), "/home/bench/tools/node-prep.sh")
        self.assertEqual(r.code, 0, r.err)
        self.assertRegex(r.out, r"^pushed .*node-prep.sh to /home/bench/tools/node-prep.sh \([0-9a-f]{16}\)\n$")
        self.assertIn("chown bench: /home/bench/tools/node-prep.sh", r.commands[0])
        r = self.run_script(I, "--push", str(tool), "/tmp/x", "--owner", "gate", scenario={"push_bad": True})
        self.assertEqual(r.code, 1)
        self.assertIn("remote SHA-256 " + "0" * 64, r.err)
        self.assertIn("chown gate: /tmp/x", r.commands[0])

    def test_push_refusals(self) -> None:
        big = self.h.root / "big"
        big.write_bytes(random.Random(1).randbytes(60000))
        for args, code, message in (((I, "--push", str(big), "/tmp/big"), 1, "too big for one SSM command"),
                                    ((I, "--push", str(big), "tmp/big"), 2, "absolute remote path"),
                                    ((I, "--push", "/nonexistent/x", "/tmp/x"), 1, "cannot read"),
                                    ((I, "--push", str(big)), 1, "2: remote path")):
            r = self.run_script(*args)
            self.assertEqual(r.code, code, args)
            self.assertIn(message, r.err)
            self.assertEqual(r.calls, [])


if __name__ == "__main__":
    unittest.main()
