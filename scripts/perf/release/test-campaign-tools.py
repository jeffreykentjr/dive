#!/usr/bin/env python3
"""Offline tests for the campaign drivers: node/chains.py, ops/nodes.py and sail/s7build.py.

They pin what the shell drivers they replace did: the commands and their
order, the waits, the log lines, the dive-bench set files, the host facts,
the D2 temporal filter, the D4 trim and chunk handling, the watcher's
new-line output and the S7 build layout. A fake host records commands and
answers them, so no node, AWS account or toolchain is needed.
Run: python3 -I scripts/perf/release/test-campaign-tools.py
"""

from __future__ import annotations

import hashlib
import importlib.util
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


chains = load("chains", HERE / "node/chains.py")
nodes = load("nodes", HERE / "ops/nodes.py")
s7build = load("s7build", HERE / "sail/s7build.py")

NUMA = ["numactl", "--cpunodebind=0", "--membind=0"]


class FakeHost(chains.Host):
    """Records commands; `active` answers from a queue; time is a counter."""

    def __init__(self, home: Path, *, active=(), rc: dict[str, int] | None = None, outputs: dict[str, str] | None = None):
        super().__init__(home)
        self.commands: list[tuple[list[str], Path | None]] = []
        self.envs: list[dict | None] = []
        self.sleeps: list[float] = []
        self.active_answers = list(active)
        self.rc = rc or {}
        self.outputs = outputs or {}
        self.on_run = None
        self.clock = 0

    def run(self, argv, *, cwd=None, env=None, stdout=None, stderr=None):
        argv = list(argv)
        self.commands.append((argv, cwd))
        self.envs.append(env)
        if self.on_run:
            self.on_run(argv, cwd, stdout)
        if stdout is not None and hasattr(stdout, "write"):
            stdout.write(f"output of {Path(argv[0]).name}\n")
        for key, code in self.rc.items():
            if key in " ".join(argv):
                return code
        return 0

    def output(self, argv, *, cwd=None):
        joined = " ".join(argv)
        for key, text in self.outputs.items():
            if key in joined:
                return text
        return ""

    def active(self, unit):
        self.commands.append((["systemctl", "is-active", unit], None))
        return self.active_answers.pop(0) if self.active_answers else False

    def sleep(self, seconds):
        self.sleeps.append(seconds)

    def now(self):
        self.clock += 1
        return f"T{self.clock}"

    def read(self, path):
        return self.outputs.get(path, "")

    def download(self, url, target):
        target.write_bytes(f"from {url}".encode())

    def stream(self, argv, *, cwd, copy):
        self.commands.append((list(argv), cwd))
        with open(copy, "a") as file:
            file.write("streamed\n")
        return self.rc.get("y2run", 0)


class Case(unittest.TestCase):
    def setUp(self) -> None:
        self.home = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.home)
        for directory in ("tools", "bins", "dive", "m"):
            (self.home / directory).mkdir()
        for binary in ("dive", "dive-bench", "dive-conformance"):
            (self.home / "bins" / binary).write_bytes(binary.encode())
            (self.home / "bins" / binary).chmod(0o755)
        patcher = unittest.mock.patch.dict(os.environ, {"DIVE_REV": "abc123"})
        patcher.start()
        self.addCleanup(patcher.stop)

    def log(self, name: str = "chain.log") -> list[str]:
        return [line for line in (self.home / name).read_text().splitlines() if not line.startswith("output of")]

    def bench_calls(self, host):
        return [argv for argv, _ in host.commands if any(a.endswith("bins/dive-bench") for a in argv)]


class Sets(unittest.TestCase):
    def test_bench_names(self):
        self.assertEqual(chains.bench_name("specifications/Paxos/MCPaxos.cfg"), "Paxos_MCPaxos")
        self.assertEqual(chains.bench_name("specifications/a/b/C.cfg"), "a_b_C")
        self.assertEqual(chains.bench_name("x/specifications/C.cfg.cfg"), "x_C.cfg")

    def test_set_file_and_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "d4"
            chains.write_set(out, ["specifications/Paxos/MCPaxos.cfg"])
            text = (out / "set.toml").read_text()
            self.assertEqual(text, '[[bench]]\nname = "Paxos_MCPaxos"\nmodel = "specifications/Paxos/MCPaxos.cfg"\nwhy = "D1 large class"\n\n')
            digest = hashlib.sha256(text.encode()).hexdigest()
            self.assertEqual((out / "set.sha256").read_text(), f"{digest}  {out / 'set.toml'}\n")


class Small(Case):
    def test_waits_then_runs_d5_d3_d6_and_the_d2_set(self):
        host = FakeHost(self.home, active=[True, True, False])
        self.assertEqual(chains.small(host), 0)
        self.assertEqual(host.sleeps, [30, 30])
        steps = [argv for argv, _ in host.commands if "dmeasure.py" in " ".join(argv)]
        self.assertEqual([argv[len(NUMA) + 2] for argv in steps], ["d5", "d3", "d6"])
        self.assertEqual(steps[0][:len(NUMA)], NUMA)
        self.assertEqual(steps[0][-1], str(self.home / "m/d5"))
        (bench,) = self.bench_calls(host)
        self.assertEqual(bench[:len(NUMA) + 2], [*NUMA, "env", "-i"])
        self.assertIn("PATH=/usr/local/bin:/usr/bin:/bin", bench)
        self.assertIn(f"DIVE_CACHE_DIR={self.home}/.cache/dive", bench)
        tail = bench[bench.index(str(self.home / "bins/dive-bench")) + 1:]
        self.assertEqual(tail[:16], ["--dive-bin", str(self.home / "bins/dive"), "--dive-revision", "abc123", "--profile", "both",
                                     "--workers", "1,8", "--reps", "5", "--tlc", "--timeout", "900", "--xmx", "3g", "--runs"])
        self.assertEqual(self.log(), ["start d5 T1", "end d5 rc=0 T2", "start d3 T3", "end d3 rc=0 T4", "start d6 T5",
                                      "end d6 rc=0 T6", "start d2bench T7", "end d2bench rc=0 T8"])
        self.assertTrue((self.home / "m/CHAIN_DONE").exists())
        self.assertTrue((self.home / "m/d2bench/console.txt").exists())

    def test_a_failed_step_is_logged_and_the_chain_goes_on(self):
        host = FakeHost(self.home, rc={"dmeasure.py d3": 3})
        chains.small(host)
        self.assertIn("end d3 rc=3 T4", self.log())
        self.assertTrue((self.home / "m/CHAIN_DONE").exists())


class Shard(Case):
    def test_d4_on_the_shard_models(self):
        (self.home / "tools/shard.txt").write_text(
            "specifications/Paxos/MCPaxos.cfg\n" + chains.SHARD_EXCLUDED + "\nspecifications/Raft/MCRaft.cfg\n")
        (self.home / "m/d4").mkdir()
        (self.home / "m/d4/runs.jsonl").write_text("stale\n")
        host = FakeHost(self.home, active=[True, False])
        chains.shard(host)
        self.assertEqual(host.sleeps, [60])
        self.assertFalse((self.home / "m/d4/runs.jsonl").exists())
        text = (self.home / "m/d4/set.toml").read_text()
        self.assertIn('name = "Paxos_MCPaxos"', text)
        self.assertIn('name = "Raft_MCRaft"', text)
        self.assertNotIn("Failure", text)
        (bench,) = self.bench_calls(host)
        self.assertIn("--set", bench)
        self.assertEqual(bench[bench.index("--workers") + 1], "1,4,8")
        self.assertEqual(bench[bench.index("--reps") + 1], "3")
        self.assertEqual(bench[bench.index("--timeout") + 1], "3600")
        self.assertEqual(bench[bench.index("--xmx") + 1], "24g")
        self.assertEqual(self.log(), ["start d4 T1", "end d4 rc=0 T2"])
        self.assertTrue((self.home / "m/CHAIN_DONE").exists())


class D2(Case):
    def test_keeps_only_temporal_models(self):
        models = self.home / "models.json"
        models.write_text(json.dumps([{"model": "A.cfg", "budget": 60}, {"model": "B.cfg", "budget": 90}]))
        out = self.home / "m/d2live"
        wait = self.home / "ready"
        host = FakeHost(self.home)
        sleeps = []

        def sleep(seconds):
            sleeps.append(seconds)
            wait.touch()
        host.sleep = sleep

        def on_run(argv, cwd, stdout):
            if "probe" in argv:
                (out / "probe").mkdir(parents=True)
                (out / "probe/rows.jsonl").write_text(
                    json.dumps({"id": "A.cfg", "check_kind": "safety"}) + "\n" + json.dumps({"id": "B.cfg", "check_kind": "temporal"}) + "\n")
        host.on_run = on_run
        with unittest.mock.patch("sys.stdout", io.StringIO()) as stdout:
            chains.d2(host, models, out, wait)
        self.assertEqual(sleeps, [60])
        self.assertEqual(stdout.getvalue(), "1 temporal\n")
        self.assertEqual(json.loads((out / "live.json").read_text()), [{"model": "B.cfg", "budget": 90}])
        live = host.commands[-1][0]
        self.assertEqual(live[len(NUMA):], ["python3", str(self.home / "tools/dmeasure.py"), "d2live", str(out / "live"), str(out / "live.json")])
        self.assertEqual(self.log(), ["start d2probe T1", "start d2live T2 1 models", "end d2live rc=0 T3"])
        self.assertTrue((out / "DONE").exists())


class Trim(Case):
    def test_stops_dive_bench_at_the_row_count(self):
        runs = self.home / "m/d4/runs.jsonl"
        runs.parent.mkdir()
        host = FakeHost(self.home)
        counts = iter([None, "a\n", "a\nb\n", "a\nb\nc\n"])

        def sleep(seconds):
            host.sleeps.append(seconds)
            text = next(counts) if seconds == 15 else None
            if text is not None:
                runs.write_text(text)
        host.sleep = sleep
        chains.d4_trim(host, 3)
        self.assertEqual(host.sleeps, [15, 15, 15, 15, 1])
        self.assertEqual([argv for argv, _ in host.commands], [["pkill", "-f", "bins/dive-bench"], ["pkill", "-f", "bins/dive check"]])
        self.assertEqual(self.log(), ["d4 trimmed at 3 rows T1"])
        self.assertTrue((self.home / "m/d4/TRIMMED").exists())


class D4x(Case):
    def test_one_bench_call_per_chunk(self):
        chunk_file = self.home / "chunks.txt"
        chunk_file.write_text("s2r3-nano 1,4,8 specifications/NanoBlockchain/MCNanoLarge.cfg\n\n"
                              "s1r2-two 1 specifications/A/X.cfg specifications/B/Y.cfg\n")
        host = FakeHost(self.home)
        chains.d4x(host, chunk_file)
        calls = self.bench_calls(host)
        self.assertEqual([c[c.index("--workers") + 1] for c in calls], ["1,4,8", "1"])
        self.assertEqual([c[c.index("--reps") + 1] for c in calls], ["1", "1"])
        self.assertIn('name = "B_Y"', (self.home / "m/d4x/s1r2-two/set.toml").read_text())
        self.assertEqual(self.log("d4x.log"), ["start s2r3-nano w1,4,8 T1", "end s2r3-nano rc=0 T2", "start s1r2-two w1 T3", "end s1r2-two rc=0 T4"])
        self.assertTrue((self.home / "d4x.DONE").exists())

    def test_a_line_without_workers_is_a_usage_error(self):
        chunk_file = self.home / "chunks.txt"
        chunk_file.write_text("lonely\n")
        host = FakeHost(self.home)
        with unittest.mock.patch("sys.stderr", io.StringIO()):
            self.assertEqual(chains.main(["d4x", str(chunk_file)], host), 2)
        self.assertEqual(self.bench_calls(host), [])


class Prep(Case):
    def facts(self):
        return {
            "rev-parse HEAD": "abc123\n",
            "--version": "dive 0.3.0\n",
            "lscpu": "Architecture: x86_64\nCPU(s): 48\nModel name: Xeon\nThread(s) per core: 1\nNUMA node(s): 1\nFlags: x\n",
            "numactl --hardware": "available: 1 nodes\nnode 0 cpus: 0-47\nnode 0 size: 1\nnode 0 free: 1\n",
            "uname -r": "7.0.0\n",
            "/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor": "performance",
            "/sys/devices/system/cpu/cpu0/cpufreq/scaling_min_freq": "2400000",
            "/sys/devices/system/cpu/cpu0/cpufreq/scaling_max_freq": "2400000",
            "/sys/devices/system/cpu/smt/control": "off",
            "/sys/devices/system/cpu/intel_pstate/no_turbo": "1",
            "/sys/kernel/mm/transparent_hugepage/enabled": "always [madvise] never",
            "/etc/os-release": 'NAME="Ubuntu"\nPRETTY_NAME="Ubuntu 24.04.5 LTS"\n',
        }

    def test_prep_builds_copies_and_records(self):
        host = FakeHost(self.home, outputs=self.facts())

        def on_run(argv, cwd, stdout):
            if argv[:2] == ["cargo", "build"]:
                release = self.home / "dive/target/release"
                release.mkdir(parents=True, exist_ok=True)
                for binary in ("dive", "dive-bench", "dive-conformance"):
                    (release / binary).write_bytes(b"built " + binary.encode())
        host.on_run = on_run
        with unittest.mock.patch.dict(os.environ, {"RUSTFLAGS": "-Ctarget-cpu=native"}):
            self.assertEqual(chains.prep(host, "abc123"), 0)
        commands = [argv for argv, _ in host.commands]
        self.assertEqual(commands[:2], [["git", "fetch", "-q", "origin"], ["git", "checkout", "-q", "abc123"]])
        self.assertEqual([c[6] for c in commands[2:5]], ["dive-cli", "dive-conformance", "dive-bench"])
        self.assertEqual(commands[5], [str(self.home / "bins/dive"), "--version"])
        self.assertEqual(commands[2][-1], "--bins")
        self.assertNotIn("RUSTFLAGS", host.envs[2])
        self.assertTrue(host.envs[2]["PATH"].startswith(f"{self.home}/.cargo/bin:"))
        self.assertEqual((self.home / "bins/dive").read_bytes(), b"built dive")
        info = (self.home / "hostinfo.txt").read_text().splitlines()
        self.assertEqual(info[:2], ["source abc123", "dive 0.3.0"])
        self.assertEqual(info[2], f"{hashlib.sha256(b'built dive').hexdigest()}  {self.home}/bins/dive")
        self.assertEqual(info[5:9], ["CPU(s): 48", "Model name: Xeon", "Thread(s) per core: 1", "NUMA node(s): 1"])
        self.assertEqual(info[9:12], ["available: 1 nodes", "node 0 cpus: 0-47", "node 0 size: 1"])
        self.assertEqual(info[12:], ["governor performance", "freq 2400000 2400000", "smt off no_turbo 1",
                                     "thp always [madvise] never", "kernel 7.0.0", 'PRETTY_NAME="Ubuntu 24.04.5 LTS"'])
        self.assertTrue((self.home / "PREP_DONE").exists())

    def test_prep_stops_at_a_failed_build_or_wrong_head(self):
        host = FakeHost(self.home, rc={"dive-conformance": 101}, outputs=self.facts())
        (self.home / "PREP_DONE").touch()
        host.on_run = lambda argv, cwd, stdout: (self.home / "dive/target/release").mkdir(parents=True, exist_ok=True) or (
            self.home / "dive/target/release/dive").write_bytes(b"x")
        self.assertEqual(chains.prep(host, "abc123"), 1)
        self.assertFalse((self.home / "PREP_DONE").exists())
        host = FakeHost(self.home, outputs={"rev-parse HEAD": "other\n"})
        with unittest.mock.patch("sys.stderr", io.StringIO()):
            self.assertEqual(chains.prep(host, "abc123"), 1)

    def test_spot_prep_installs_and_checks_the_revision(self):
        host = FakeHost(self.home, outputs=self.facts())
        self.assertEqual(chains.spot_prep(host, "https://u/dive", "https://u/bench", "abc123"), 0)
        self.assertEqual((self.home / "bins/dive").read_bytes(), b"from https://u/dive")
        self.assertEqual((self.home / "bins/dive").stat().st_mode & 0o777, 0o755)
        info = (self.home / "hostinfo.txt").read_text().splitlines()
        self.assertEqual(info[0], "source abc123")
        self.assertEqual(len([line for line in info if "  " in line and "/bins/" in line]), 2)
        self.assertTrue((self.home / "PREP_DONE").exists())
        with unittest.mock.patch("sys.stderr", io.StringIO()):
            self.assertEqual(chains.spot_prep(host, "https://u/dive", "https://u/bench", "def456"), 1)


class Sim(Case):
    def test_simbench_command(self):
        cache = self.home / ".cache/dive"
        java = cache / "jre/abc/jdk/bin/java"
        java.parent.mkdir(parents=True)
        java.write_text("")
        (cache / "git/examples/6a7b").mkdir(parents=True)
        tlaps = cache / "git/tlapm-library-x/lib/TLAPS.tla"
        tlaps.parent.mkdir(parents=True)
        tlaps.write_text("")
        host = FakeHost(self.home, outputs={"-version": 'openjdk version "17.0.20.1"\nmore\n', "uname -sr": "Linux 7.0\n"})
        self.assertEqual(chains.main(["sim", "--reps", "3"], host), 0)
        (argv, _), = [c for c in host.commands if "simbench.py" in " ".join(c[0])]
        self.assertEqual(argv[argv.index("--java") + 1], str(java))
        self.assertEqual(argv[argv.index("--examples") + 1], str(cache / "git/examples/6a7b") + "/")
        self.assertEqual(argv[argv.index("--library") + 1], str(tlaps.parent))
        self.assertEqual(argv[argv.index("--cp") + 1].split(":")[0], str(cache / chains.TLA2TOOLS))
        self.assertEqual(argv[-2:], ["--reps", "3"])
        facts = (self.home / "sim/hostinfo.txt").read_text().splitlines()
        self.assertEqual(facts[0], "Linux 7.0")
        self.assertEqual(facts[-1], 'openjdk version "17.0.20.1"')
        self.assertTrue((self.home / "sim/DONE").exists())

    def test_a_dive_that_does_not_start_stops_prep(self):
        host = FakeHost(self.home, rc={"--version": 126}, outputs={"rev-parse HEAD": "abc123\n"})
        with unittest.mock.patch("sys.stderr", io.StringIO()):
            self.assertEqual(chains.spot_prep(host, "https://u/dive", "https://u/bench", "abc123"), 1)
        self.assertFalse((self.home / "PREP_DONE").exists())

    def test_missing_cache_is_an_error(self):
        host = FakeHost(self.home)
        with unittest.mock.patch("sys.stderr", io.StringIO()):
            self.assertEqual(chains.sim(host, []), 1)


class D7(Case):
    def test_bench_and_startup(self):
        repo = self.home / "repo"
        (repo / "target/release").mkdir(parents=True)
        for binary in ("dive", "dive-bench"):
            (repo / "target/release" / binary).write_bytes(binary.encode())
        host = FakeHost(self.home, outputs={"vm.loadavg": "{ 1.0 2.0 3.0 }\n"})
        cwd = os.getcwd()
        os.chdir(repo)
        self.addCleanup(os.chdir, cwd)
        chains.d7_mac(host, Path("out"))
        bench, startup = [argv for argv, _ in host.commands]
        self.assertEqual(bench[0], "target/release/dive-bench")
        self.assertEqual([bench[i + 1] for i, a in enumerate(bench) if a == "--filter"], list(chains.D7_MODELS))
        self.assertEqual(host.envs[0]["PATH"], "/usr/bin:/bin:/usr/sbin:/sbin")
        self.assertTrue(startup[2].endswith("d7-startup.py"))
        log = (repo / "out/log.txt").read_text().splitlines()
        self.assertEqual(log[0], "start T1 load { 1.0 2.0 3.0 }")
        self.assertEqual(log[-1], "end T3 load { 1.0 2.0 3.0 }")
        self.assertIn("bench rc=0 T2 load { 1.0 2.0 3.0 }", log)
        self.assertEqual((repo / "out/sha.txt").read_text().splitlines()[0], f"{hashlib.sha256(b'dive').hexdigest()}  target/release/dive")


class Y2(Case):
    def test_passes_options_and_returns_the_runner_status(self):
        host = FakeHost(self.home, rc={"y2run": 1})
        out = self.home / "y2"
        with unittest.mock.patch.dict(os.environ, {"Y2_CHAIN_LOG": str(self.home / "y2.log")}):
            code = chains.main(["y2", "--engine", "rust", "--tier", "all", "--threads", "1,4", str(out)], host)
        self.assertEqual(code, 1)
        (argv, cwd), = host.commands
        self.assertEqual(argv[1:], [str(chains.HERE / "y2run.py"), "--engine", "rust", "--tier", "all", "--threads", "1,4",
                                    "--dive", str(self.home / "bins/dive"), "--out", str(out.resolve())])
        self.assertEqual(cwd, chains.HERE.parents[3])
        self.assertEqual(self.log("y2.log"), ["start y2 --engine rust --tier all --threads 1,4 T1", "end y2 rc=1 T2"])
        self.assertEqual((out / "console.txt").read_text(), "streamed\n")

    def test_default_dive_falls_back_to_the_checkout(self):
        (self.home / "bins/dive").chmod(0o644)
        host = FakeHost(self.home)
        chains.main(["y2", "--engine", "python", str(self.home / "y2")], host)
        self.assertIn(str(chains.HERE.parents[3] / "target/release/dive"), host.commands[0][0])

    def test_usage(self):
        for argv in (["y2"], ["y2", "--bogus", "x", "out"], ["y2", "a", "b"]):
            with self.subTest(argv=argv), unittest.mock.patch("sys.stderr", io.StringIO()), self.assertRaises(SystemExit) as raised:
                chains.main(argv, FakeHost(self.home))
            self.assertEqual(raised.exception.code, 2)


class Volumes(unittest.TestCase):
    def aws(self, answers):
        calls = []

        def run(argv, env):
            calls.append(argv)
            return subprocess.CompletedProcess(argv, answers.get(argv[1], (0, ""))[0], answers.get(argv[1], (0, ""))[1], "boom")
        return run, calls

    def test_modify_then_show(self):
        run, calls = self.aws({"describe-instances": (0, "vol-1\n"), "describe-volumes-modifications": (0, "optimizing\t16000\t1000\n")})
        with unittest.mock.patch("sys.stdout", io.StringIO()) as out:
            self.assertEqual(nodes.vol("small", True, resolve=lambda n: "i-0123456789abcdef0", aws=run, env={}), 0)
        self.assertEqual([c[1] for c in calls], ["describe-instances", "modify-volume", "describe-volumes-modifications"])
        self.assertEqual(calls[1][2:], ["--volume-id", "vol-1", "--iops", "16000", "--throughput", "1000"])
        self.assertEqual(out.getvalue(), "optimizing\t16000\t1000\n")

    def test_show_only_and_failures(self):
        run, calls = self.aws({"describe-instances": (0, "vol-1\n")})
        with unittest.mock.patch("sys.stdout", io.StringIO()):
            nodes.vol("small", False, resolve=lambda n: "i-1", aws=run, env={})
        self.assertNotIn("modify-volume", [c[1] for c in calls])
        run, _ = self.aws({"describe-instances": (0, "None\n")})
        with unittest.mock.patch("sys.stderr", io.StringIO()):
            self.assertEqual(nodes.vol("small", True, resolve=lambda n: "i-1", aws=run, env={}), 1)
        run, _ = self.aws({"describe-instances": (0, "vol-1\n"), "modify-volume": (254, "")})
        with unittest.mock.patch("sys.stderr", io.StringIO()):
            self.assertEqual(nodes.vol("small", True, resolve=lambda n: "i-1", aws=run, env={}), 1)

    def test_environment_is_required(self):
        with unittest.mock.patch.dict(os.environ, {"DIVE_PERF_STATE": "", "AWS_PROFILE": "p"}), self.assertRaises(SystemExit):
            nodes.environment()
        with unittest.mock.patch.dict(os.environ, {"DIVE_PERF_STATE": "/s", "AWS_PROFILE": "p"}, clear=True):
            env = nodes.environment()
        self.assertEqual((env["AWS_REGION"], env["AWS_PAGER"]), ("us-east-1", ""))


class Watch(unittest.TestCase):
    def test_snapshot_lines(self):
        replies = {
            "small": "[Success]\nend d5 rc=0 T\n",
            "shard1": "[Success]\nlarge 3/10\nstart d4 T\n",
            "shard2": "[Failed]\n",
            "mac": "[Success]\nbench rc=0\n",
        }
        lines = nodes.snapshot("small", ["shard1", "shard2"], "mac", fetch=lambda name, command: replies[name])
        self.assertEqual(lines, ["small end d5 rc=0 T", "shard1 large 3/10 start d4 T ", "shard2 ", "mac bench rc=0"])

    def test_prints_only_new_lines(self):
        with tempfile.TemporaryDirectory() as tmp:
            state = Path(tmp) / "state.watch"
            replies = iter(["[Success]\na\n", "[Success]\na\n", "[Success]\nb\n"])
            with unittest.mock.patch("sys.stdout", io.StringIO()) as out:
                for _ in range(3):
                    nodes.watch(state, "small", [], None, 0, True, fetch=lambda name, command: next(replies))
            self.assertEqual(out.getvalue(), "small a\nsmall b\n")
            self.assertEqual(state.read_text(), "small b\n")

    def test_new_lines_is_comm(self):
        self.assertEqual(nodes.new_lines(["b", "a"], ["c", "a", "b0"]), ["b0", "c"])


class S7Build(unittest.TestCase):
    def test_layout(self):
        home = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, home)
        (home / "tools").mkdir()
        (home / "tools/temporal_bench.rs").write_text("fn main() {}")
        (home / "sail").mkdir()
        calls = []

        def run(command, *, cwd, env):
            calls.append((list(command), cwd))
            if command[:2] == ("git", "clone"):
                (home / "src-rc").mkdir()
            if command[:2] == ("cargo", "build"):
                release = home / "src-rc/target/release"
                (release / "examples").mkdir(parents=True, exist_ok=True)
                for binary in ("sail", "sail-runtime-worker", "examples/temporal_bench"):
                    (release / binary).write_bytes(binary.encode())
            if "stage-temporal-worker.py" in command[1]:
                (home / "inst-rc/bin/sail-temporal-worker").write_bytes(b"staged")
                self.assertTrue((home / "src-rc/crates/sail-dive/examples/temporal_bench.rs").exists())
            self.assertEqual(env["CARGO_NET_GIT_FETCH_WITH_CLI"], "true")
            return 0

        s7build.build("rc", "origin/main", home=home, run=run, output=lambda source: "f" * 40)
        self.assertEqual([c[0][:3] for c in calls[:4]], [["git", "clone", "-q"], ["git", "-C", str(home / "sail")],
                                                         ["git", "fetch", "-q"], ["git", "checkout", "-q"]])
        self.assertEqual(calls[3][0][3], "origin/main")
        self.assertEqual((home / "inst-rc.rev").read_text(), "f" * 40 + "\n")
        self.assertEqual(sorted(p.name for p in (home / "inst-rc/bin").iterdir()), ["sail", "sail-runtime-worker", "sail-temporal-worker"])
        self.assertTrue((home / "inst-rc/temporal_bench").is_file())
        self.assertFalse((home / "src-rc/crates/sail-dive/examples/temporal_bench.rs").exists())
        sha = (home / "inst-rc.sha").read_text().splitlines()
        self.assertEqual([Path(line.split("  ")[1]).name for line in sha], ["sail", "sail-runtime-worker", "sail-temporal-worker", "temporal_bench"])
        self.assertTrue((home / "BUILD_rc").exists())

    def test_stops_at_a_failed_step(self):
        home = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, home)
        (home / "src-rc").mkdir()
        with self.assertRaises(s7build.Failed) as raised:
            s7build.build("rc", "x", home=home, run=lambda command, cwd, env: 128 if command[1] == "-C" else 0)
        self.assertEqual(raised.exception.code, 128)
        self.assertFalse((home / "BUILD_rc").exists())

    def test_bad_label(self):
        with unittest.mock.patch("sys.stderr", io.StringIO()), self.assertRaises(SystemExit) as raised:
            s7build.main(["../x", "ref"])
        self.assertEqual(raised.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
