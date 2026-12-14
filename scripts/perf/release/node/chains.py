#!/usr/bin/env python3
"""Bench-node drivers for a release performance campaign.

Copied to `~/tools/` on each bench node and run there as user `bench`
(scripts/perf/release/README.md describes the campaign). Each subcommand
waits for what it follows, runs its measurements one process at a time and
appends `start ...` and `end ... rc=N ...` lines to a log, so a watcher can
follow progress:

  prep SHA            build dive, dive-bench and dive-conformance at SHA into
                      ~/bins, write ~/hostinfo.txt, warm the page cache, touch
                      ~/PREP_DONE
  spot-prep DIVE_URL BENCH_URL REV
                      install the binaries built on the first node (presigned
                      GET URLs), check ~/dive is at REV, write ~/hostinfo.txt,
                      warm the cache, touch ~/PREP_DONE
  small               after the r2-small unit: D5, D3 and D6 through
                      dmeasure.py, then the D2 benchmark set; touch
                      ~/m/CHAIN_DONE
  shard               after the r2-large unit: D4 worker scaling on the models
                      of ~/tools/shard.txt; touch ~/m/CHAIN_DONE
  d2 MODELS OUT [WAIT]
                      after WAIT (default ~/m/CHAIN_DONE): probe each model,
                      keep those whose report says check_kind temporal, run the
                      three D2 liveness repetitions; touch OUT/DONE
  d4-trim ROWS        stop this shard's D4 once ~/m/d4/runs.jsonl has ROWS
                      rows; touch ~/m/d4/TRIMMED
  d4x CHUNKS          run D4 chunks, one `dive-bench --reps 1` per line of
                      `TAG WORKERS MODEL...`, into ~/m/d4x/TAG; log to
                      ~/d4x.log; touch ~/d4x.DONE
  sim [SIMBENCH ARGS] S4 simulation throughput through simbench.py into
                      ~/sim; touch ~/sim/DONE
  d7-mac OUT          D7 macOS spot check from the root of a dive checkout
                      with target/release/{dive,dive-bench} built
  y2 [--engine E] [--tier T] [--only IDS] [--threads N,...] [--dive BIN]
     [--wait FILE] OUT
                      Gate Y2: run y2run.py from the repository holding this
                      file and exit with its status (1: some run was not ok)

DIVE_REV names the revision passed to `dive-bench --dive-revision`; it
defaults to the checkout's HEAD. Y2_CHAIN_LOG overrides `y2`'s log
(default ~/chain.log).

Exits with the measured command's status where the shell drivers did
(`prep`, `spot-prep`, `y2`), 2 on a usage error, and 0 otherwise once the
chain has run: a failed measurement is recorded as `rc=N` in the log.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.request
from collections.abc import Callable, Sequence
from pathlib import Path

HERE = Path(__file__).resolve().parent
NUMA = ["numactl", "--cpunodebind=0", "--membind=0"]
# dive-bench needs a success golden; this large-class model's golden is a violation.
SHARD_EXCLUDED = "specifications/CheckpointCoordination/MCCheckpointCoordinationFailure.cfg"
TLA2TOOLS = "sha256/7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d/tla2tools.jar"
COMMUNITY = (
    "sha256/b7fcd727fc5135a628e56d5015651c74ba70681bbaf88df1cd59e9afa64215ad/CommunityModules-202610040242.jar",
    "sha256/dddb19c3d7596913d92c43073b60d1408ac8f6d86716af4d19dd6861a95bfb7d/CommunityModules-deps-202610040242.jar",
)
D7_MODELS = ("MCDisruptor_MPMC", "SimpleRegular", "MCbtree", "MCBakery", "MCLamportMutex", "CoffeeCan1000BeansSafety")
LSCPU = re.compile(r"Model name|^CPU\(s\)|Thread|NUMA node")
LSCPU_SIM = re.compile(r"Model name|^CPU\(s\)|NUMA node\(s\)")


class Usage(Exception):
    """A usage error: exit 2."""


class Host:
    """The node: its home directory, processes, clock and downloads. Tests replace it."""

    def __init__(self, home: Path | None = None) -> None:
        self.home = home or Path.home()

    def run(self, argv: Sequence[str], *, cwd: Path | None = None, env: dict[str, str] | None = None,
            stdout=None, stderr=None) -> int:
        try:
            return subprocess.run(list(argv), cwd=cwd, env=env, stdout=stdout, stderr=stderr).returncode
        except OSError as error:
            if stderr is not None and stderr is not subprocess.STDOUT:
                print(f"{argv[0]}: {error}", file=stderr)
            elif stdout is not None:
                print(f"{argv[0]}: {error}", file=stdout)
            return 127

    def output(self, argv: Sequence[str], *, cwd: Path | None = None) -> str:
        """Stdout and stderr of a command; the error text when it cannot start."""
        try:
            done = subprocess.run(list(argv), cwd=cwd, capture_output=True, text=True)
        except OSError as error:
            return f"{argv[0]}: {error}\n"
        return done.stdout + done.stderr

    def stream(self, argv: Sequence[str], *, cwd: Path, copy: Path) -> int:
        """Run a command, echoing its combined output to stdout and appending it to `copy`."""
        with open(copy, "a", encoding="utf-8") as console:
            process = subprocess.Popen(list(argv), cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            assert process.stdout is not None
            for line in process.stdout:
                sys.stdout.write(line)
                console.write(line)
            return process.wait()

    def active(self, unit: str) -> bool:
        return self.run(["systemctl", "is-active", "--quiet", unit]) == 0

    def sleep(self, seconds: float) -> None:
        time.sleep(seconds)

    def now(self) -> str:
        return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    def read(self, path: str) -> str:
        try:
            return Path(path).read_text(encoding="utf-8").strip()
        except OSError:
            return ""

    def download(self, url: str, target: Path) -> None:
        partial = target.with_name(target.name + ".part")
        with urllib.request.urlopen(url) as response, open(partial, "wb") as file:
            shutil.copyfileobj(response, file)
        partial.replace(target)


def log(path: Path, line: str) -> None:
    with open(path, "a", encoding="utf-8") as file:
        file.write(line + "\n")


def sha256_line(path: Path) -> str:
    """One line in the `sha256sum` format."""
    return f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path}"


def revision(host: Host) -> str:
    rev = os.environ.get("DIVE_REV")
    if rev:
        return rev
    return host.output(["git", "-C", str(host.home / "dive"), "rev-parse", "HEAD"]).strip()


def bench_env(host: Host) -> dict[str, str]:
    return {"PATH": "/usr/local/bin:/usr/bin:/bin", "HOME": str(host.home), "DIVE_CACHE_DIR": str(host.home / ".cache/dive")}


def bench_name(model: str) -> str:
    """`specifications/A/B.cfg` -> `A_B`, as the shell drivers' sed did."""
    name = model.replace("specifications/", "", 1).replace("/", "_")
    return name[: -len(".cfg")] if name.endswith(".cfg") else name


def write_set(directory: Path, models: Sequence[str]) -> None:
    """Write a dive-bench set file and its `sha256sum` line."""
    directory.mkdir(parents=True, exist_ok=True)
    text = "".join(f'[[bench]]\nname = "{bench_name(m)}"\nmodel = "{m}"\nwhy = "D1 large class"\n\n' for m in models)
    (directory / "set.toml").write_text(text, encoding="utf-8")
    (directory / "set.sha256").write_text(sha256_line(directory / "set.toml") + "\n", encoding="utf-8")


def dive_bench(host: Host, *args: str, console: Path) -> int:
    bins = host.home / "bins"
    argv = [*NUMA, "env", "-i", *(f"{k}={v}" for k, v in bench_env(host).items()), str(bins / "dive-bench"), *args]
    with open(console, "w", encoding="utf-8") as out:
        return host.run(argv, cwd=host.home / "dive", stdout=out, stderr=subprocess.STDOUT)


def runs(host: Host, dive: Path) -> bool:
    """Whether the installed dive starts; the shell drivers stopped when it did not."""
    if host.run([str(dive), "--version"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) == 0:
        return True
    print(f"{dive} --version failed", file=sys.stderr)
    return False


def host_facts(host: Host, source: str, binaries: Sequence[Path]) -> str:
    """The ~/hostinfo.txt lines node-prep.sh and spot-prep.sh wrote."""
    cpu = "/sys/devices/system/cpu"
    lines = [f"source {source}", host.output([str(host.home / "bins/dive"), "--version"]).rstrip("\n")]
    for binary in binaries:
        lines.append(sha256_line(binary) if binary.is_file() else f"sha256sum: {binary}: No such file or directory")
    lines += [line for line in host.output(["lscpu"]).splitlines() if LSCPU.search(line)]
    lines += host.output(["numactl", "--hardware"]).splitlines()[:3]
    lines.append(f"governor {host.read(cpu + '/cpu0/cpufreq/scaling_governor')}")
    lines.append(f"freq {host.read(cpu + '/cpu0/cpufreq/scaling_min_freq')} {host.read(cpu + '/cpu0/cpufreq/scaling_max_freq')}")
    lines.append(f"smt {host.read(cpu + '/smt/control')} no_turbo {host.read(cpu + '/intel_pstate/no_turbo')}")
    lines.append(f"thp {host.read('/sys/kernel/mm/transparent_hugepage/enabled')}")
    lines.append(f"kernel {host.output(['uname', '-r']).strip()}")
    lines += [line for line in host.read("/etc/os-release").splitlines() if "PRETTY" in line]
    return "\n".join(lines) + "\n"


def warm(paths: Sequence[Path]) -> None:
    """Read every file once so the page cache holds it."""
    for root in paths:
        for directory, _, files in os.walk(root):
            for name in files:
                try:
                    with open(os.path.join(directory, name), "rb") as file:
                        while file.read(1 << 20):
                            pass
                except OSError:
                    pass


def prep(host: Host, sha: str) -> int:
    home, dive = host.home, host.home / "dive"
    (home / "PREP_DONE").unlink(missing_ok=True)
    env = dict(os.environ)
    env["PATH"] = f"{home / '.cargo/bin'}:{env.get('PATH', '')}"
    env.pop("RUSTFLAGS", None)
    steps = [["git", "fetch", "-q", "origin"], ["git", "checkout", "-q", sha]]
    for step in steps:
        if host.run(step, cwd=dive, env=env) != 0:
            return 1
    if host.output(["git", "rev-parse", "HEAD"], cwd=dive).strip() != sha:
        print(f"prep: {dive} is not at {sha}", file=sys.stderr)
        return 1
    (home / "bins").mkdir(exist_ok=True)
    for package, binary in (("dive-cli", "dive"), ("dive-conformance", "dive-conformance"), ("dive-bench", "dive-bench")):
        flags = ["--bins"] if package == "dive-cli" else []
        if host.run(["cargo", "build", "-q", "--release", "--locked", "-p", package, *flags], cwd=dive, env=env) != 0:
            return 1
        shutil.copy2(dive / "target/release" / binary, home / "bins" / binary)
    bins = [home / "bins" / b for b in ("dive", "dive-bench", "dive-conformance")]
    if not runs(host, bins[0]):
        return 1
    (home / "hostinfo.txt").write_text(host_facts(host, sha, bins), encoding="utf-8")
    warm([home / ".cache/dive", home / "bins"])
    (home / "PREP_DONE").touch()
    return 0


def spot_prep(host: Host, dive_url: str, bench_url: str, rev: str) -> int:
    home = host.home
    bins = home / "bins"
    bins.mkdir(exist_ok=True)
    for url, name in ((dive_url, "dive"), (bench_url, "dive-bench")):
        try:
            host.download(url, bins / name)
        except OSError as error:
            print(f"spot-prep: cannot download {name}: {error}", file=sys.stderr)
            return 1
        (bins / name).chmod(0o755)
    head = host.output(["git", "rev-parse", "HEAD"], cwd=home / "dive").strip()
    if head != rev:
        print(f"spot-prep: {home / 'dive'} is at {head}, not {rev}", file=sys.stderr)
        return 1
    if not runs(host, bins / "dive"):
        return 1
    (home / "hostinfo.txt").write_text(host_facts(host, head, [bins / "dive", bins / "dive-bench"]), encoding="utf-8")
    warm([home / ".cache/dive", bins, home / "dive/conformance/golden"])
    (home / "PREP_DONE").touch()
    return 0


def wait_unit(host: Host, unit: str, poll: float) -> None:
    while host.active(unit):
        host.sleep(poll)


def wait_file(host: Host, path: Path, poll: float) -> None:
    while not path.exists():
        host.sleep(poll)


def logged(host: Host, chain: Path, step: str, argv: Sequence[str], *, cwd: Path | None = None) -> int:
    """Run one step with its output appended to the chain log, between start and end lines."""
    log(chain, f"start {step} {host.now()}")
    with open(chain, "a", encoding="utf-8") as out:
        rc = host.run(argv, cwd=cwd, stdout=out, stderr=subprocess.STDOUT)
    log(chain, f"end {step} rc={rc} {host.now()}")
    return rc


def small(host: Host) -> int:
    home, chain, rev = host.home, host.home / "chain.log", revision(host)
    wait_unit(host, "r2-small", 30)
    for step in ("d5", "d3", "d6"):
        logged(host, chain, step, [*NUMA, "python3", str(home / "tools/dmeasure.py"), step, str(home / "m" / step)])
    log(chain, f"start d2bench {host.now()}")
    out = home / "m/d2bench"
    out.mkdir(parents=True, exist_ok=True)
    rc = dive_bench(host, "--dive-bin", str(home / "bins/dive"), "--dive-revision", rev,
                    "--profile", "both", "--workers", "1,8", "--reps", "5", "--tlc", "--timeout", "900", "--xmx", "3g",
                    "--runs", str(out / "runs.jsonl"), "--summary", str(out / "summary.json"), console=out / "console.txt")
    log(chain, f"end d2bench rc={rc} {host.now()}")
    (home / "m/CHAIN_DONE").touch()
    return 0


def shard(host: Host) -> int:
    home, chain, rev = host.home, host.home / "chain.log", revision(host)
    wait_unit(host, "r2-large", 60)
    out = home / "m/d4"
    for stale in ("runs.jsonl", "summary.json"):
        (out / stale).unlink(missing_ok=True)
    models = [m for m in (home / "tools/shard.txt").read_text(encoding="utf-8").split() if m != SHARD_EXCLUDED]
    write_set(out, models)
    log(chain, f"start d4 {host.now()}")
    rc = dive_bench(host, "--set", str(out / "set.toml"), "--dive-bin", str(home / "bins/dive"), "--dive-revision", rev,
                    "--profile", "default", "--workers", "1,4,8", "--reps", "3", "--timeout", "3600", "--xmx", "24g",
                    "--runs", str(out / "runs.jsonl"), "--summary", str(out / "summary.json"), console=out / "console.txt")
    log(chain, f"end d4 rc={rc} {host.now()}")
    (home / "m/CHAIN_DONE").touch()
    return 0


def temporal_models(models: Path, rows: Path) -> list[dict]:
    """The models whose probe row says check_kind temporal, in probe order."""
    by_model = {m["model"]: m for m in json.loads(models.read_text(encoding="utf-8"))}
    keep = []
    for line in rows.read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            if row.get("check_kind") == "temporal":
                keep.append(by_model[row["id"]])
    return keep


def d2(host: Host, models: Path, out: Path, wait: Path | None) -> int:
    home, chain = host.home, host.home / "chain.log"
    wait_file(host, wait or home / "m/CHAIN_DONE", 60)
    out.mkdir(parents=True, exist_ok=True)
    tools = home / "tools/dmeasure.py"
    log(chain, f"start d2probe {host.now()}")
    with open(chain, "a", encoding="utf-8") as stream:
        host.run([*NUMA, "python3", str(tools), "probe", str(out / "probe"), str(models)], stdout=stream, stderr=subprocess.STDOUT)
    keep = temporal_models(models, out / "probe/rows.jsonl")
    (out / "live.json").write_text(json.dumps(keep), encoding="utf-8")
    print(len(keep), "temporal")
    log(chain, f"start d2live {host.now()} {len(keep)} models")
    with open(chain, "a", encoding="utf-8") as stream:
        rc = host.run([*NUMA, "python3", str(tools), "d2live", str(out / "live"), str(out / "live.json")],
                      stdout=stream, stderr=subprocess.STDOUT)
    log(chain, f"end d2live rc={rc} {host.now()}")
    (out / "DONE").touch()
    return 0


def rows(path: Path) -> int:
    try:
        return path.read_bytes().count(b"\n")
    except OSError:
        return 0


def d4_trim(host: Host, limit: int) -> int:
    runs = host.home / "m/d4/runs.jsonl"
    while rows(runs) < limit:
        host.sleep(15)
    host.run(["pkill", "-f", "bins/dive-bench"])
    host.sleep(1)
    host.run(["pkill", "-f", "bins/dive check"])
    log(host.home / "chain.log", f"d4 trimmed at {limit} rows {host.now()}")
    (host.home / "m/d4/TRIMMED").touch()
    return 0


def chunks(path: Path) -> list[tuple[str, str, list[str]]]:
    """`TAG WORKERS MODEL...` lines; blank lines are skipped."""
    parsed = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        fields = line.split()
        if not fields:
            continue
        if len(fields) < 2:
            raise Usage(f"{path}:{number}: expected TAG WORKERS MODEL...")
        parsed.append((fields[0], fields[1], fields[2:]))
    return parsed


def d4x(host: Host, chunk_file: Path) -> int:
    home, rev = host.home, revision(host)
    work = chunks(chunk_file)
    for tag, workers, models in work:
        out = home / "m/d4x" / tag
        write_set(out, models)
        log(home / "d4x.log", f"start {tag} w{workers} {host.now()}")
        rc = dive_bench(host, "--set", str(out / "set.toml"), "--dive-bin", str(home / "bins/dive"), "--dive-revision", rev,
                        "--profile", "default", "--workers", workers, "--reps", "1", "--timeout", "3600", "--xmx", "24g",
                        "--runs", str(out / "runs.jsonl"), "--summary", str(out / "summary.json"), console=out / "console.txt")
        log(home / "d4x.log", f"end {tag} rc={rc} {host.now()}")
    (home / "d4x.DONE").touch()
    return 0


def first(paths) -> Path | None:
    found = sorted(paths)
    return found[0] if found else None


def sim(host: Host, extra: Sequence[str]) -> int:
    home = host.home
    cache = home / ".cache/dive"
    java = first(p for p in (cache / "jre").rglob("java") if p.is_file())
    examples = first(p for p in (cache / "git/examples").glob("*") if p.is_dir())
    tlaps = first(p for p in (cache / "git").rglob("TLAPS.tla") if "tlapm-library" in str(p))
    if not (java and examples and tlaps):
        print("sim: the pinned JRE, Examples checkout or tlapm library is missing from ~/.cache/dive", file=sys.stderr)
        return 1
    classpath = ":".join(str(cache / jar) for jar in (TLA2TOOLS, *COMMUNITY))
    out = home / "sim"
    (out / "tmp").mkdir(parents=True, exist_ok=True)
    (out / "DONE").unlink(missing_ok=True)
    cpu = "/sys/devices/system/cpu"
    facts = [host.output(["uname", "-sr"]).rstrip("\n")]
    facts += [line for line in host.output(["lscpu"]).splitlines() if LSCPU_SIM.search(line)]
    # A missing sysfs file printed nothing to hostinfo.txt in the shell driver.
    facts += [value for value in (host.read(cpu + "/smt/control"), host.read(cpu + "/intel_pstate/no_turbo"),
                                  host.read(cpu + "/cpu0/cpufreq/scaling_max_freq")) if value]
    facts += [sha256_line(home / "bins/dive"),
              host.output(["git", "rev-parse", "HEAD"], cwd=home / "dive").strip(),
              (host.output([str(java), "-version"]).splitlines() or [""])[0]]
    (out / "hostinfo.txt").write_text("\n".join(facts) + "\n", encoding="utf-8")
    argv = ["python3", str(home / "tools/simbench.py"), "--dive", str(home / "bins/dive"), "--java", str(java),
            "--cp", classpath, "--examples", str(examples) + "/", "--library", str(tlaps.parent),
            "--runs", str(out / "runs.jsonl"), "--tmp", str(out / "tmp"), *extra]
    with open(out / "console.txt", "w", encoding="utf-8") as console:
        rc = host.run(argv, stdout=console, stderr=subprocess.STDOUT)
    (out / "DONE").touch()
    return rc


def d7_mac(host: Host, out: Path) -> int:
    repo = Path.cwd()
    rev = os.environ.get("DIVE_REV") or host.output(["git", "rev-parse", "HEAD"], cwd=repo).strip()
    out.mkdir(parents=True, exist_ok=True)
    load = lambda: host.output(["sysctl", "-n", "vm.loadavg"]).strip()  # noqa: E731
    logfile = out / "log.txt"
    logfile.write_text(f"start {host.now()} load {load()}\n", encoding="utf-8")
    dive, bench = Path("target/release/dive"), Path("target/release/dive-bench")
    (out / "sha.txt").write_text(f"{sha256_line(dive)}\n{sha256_line(bench)}\n", encoding="utf-8")
    env = {"PATH": "/usr/bin:/bin:/usr/sbin:/sbin", "HOME": str(host.home), "DIVE_CACHE_DIR": str(host.home / ".cache/dive")}
    filters = [arg for model in D7_MODELS for arg in ("--filter", model)]
    argv = [str(bench), "--dive-bin", str(dive), "--dive-revision", rev, "--profile", "default", "--workers", "1,4",
            "--reps", "3", "--tlc", "--xmx", "3g", "--timeout", "300", *filters,
            "--runs", str(out / "runs.jsonl"), "--summary", str(out / "summary.json")]
    with open(out / "console.txt", "w", encoding="utf-8") as console:
        rc = host.run(argv, cwd=repo, env=env, stdout=console, stderr=subprocess.STDOUT)
    log(logfile, f"bench rc={rc} {host.now()} load {load()}")
    with open(logfile, "a", encoding="utf-8") as stream:
        host.run([sys.executable, "-I", str(HERE / "d7-startup.py"), str(dive), str(out / "startup.json")],
                 cwd=repo, stdout=stream, stderr=subprocess.STDOUT)
    log(logfile, f"end {host.now()} load {load()}")
    return 0


def y2(host: Host, args: argparse.Namespace) -> int:
    chain = Path(os.environ.get("Y2_CHAIN_LOG") or host.home / "chain.log")
    repo = HERE.parents[3]
    passed = []
    for flag in ("engine", "tier", "only", "threads"):
        value = getattr(args, flag)
        if value is not None:
            passed += [f"--{flag}", value]
    dive = args.dive or (str(host.home / "bins/dive") if os.access(host.home / "bins/dive", os.X_OK) else str(repo / "target/release/dive"))
    if args.wait:
        wait_file(host, Path(args.wait), 60)
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    out = out.resolve()
    log(chain, f"start y2 {' '.join(passed)} {host.now()}")
    argv = ["python3", str(HERE / "y2run.py"), *passed, "--dive", dive, "--out", str(out)]
    rc = host.stream(argv, cwd=repo, copy=out / "console.txt")
    log(chain, f"end y2 rc={rc} {host.now()}")
    return rc


def parse(argv: Sequence[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], epilog="See the module docstring for each subcommand.")
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("prep", help="build the binaries at SHA")
    p.add_argument("sha")
    p = sub.add_parser("spot-prep", help="install the first node's binaries")
    p.add_argument("dive_url")
    p.add_argument("bench_url")
    p.add_argument("rev")
    sub.add_parser("small", help="D5, D3, D6 and the D2 benchmark set")
    sub.add_parser("shard", help="D4 on this shard's models")
    p = sub.add_parser("d2", help="D2 liveness")
    p.add_argument("models", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("wait", type=Path, nargs="?")
    p = sub.add_parser("d4-trim", help="stop D4 at ROWS rows")
    p.add_argument("rows", type=int)
    p = sub.add_parser("d4x", help="run D4 chunks")
    p.add_argument("chunks", type=Path)
    sub.add_parser("sim", help="S4 simulation throughput; the remaining arguments go to simbench.py")
    p = sub.add_parser("d7-mac", help="D7 macOS spot check")
    p.add_argument("out", type=Path)
    p = sub.add_parser("y2", help="Gate Y2 scale ladder")
    for flag in ("--engine", "--tier", "--only", "--threads", "--dive", "--wait"):
        p.add_argument(flag)
    p.add_argument("out")
    return parser.parse_args(argv)


COMMANDS: dict[str, Callable[[Host, argparse.Namespace], int]] = {
    "prep": lambda host, a: prep(host, a.sha),
    "spot-prep": lambda host, a: spot_prep(host, a.dive_url, a.bench_url, a.rev),
    "small": lambda host, a: small(host),
    "shard": lambda host, a: shard(host),
    "d2": lambda host, a: d2(host, a.models, a.out, a.wait),
    "d4-trim": lambda host, a: d4_trim(host, a.rows),
    "d4x": lambda host, a: d4x(host, a.chunks),
    "d7-mac": lambda host, a: d7_mac(host, a.out),
    "y2": y2,
}


def main(argv: Sequence[str] | None = None, host: Host | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv[:1] == ["sim"]:
        # simbench.py's own options pass through untouched, leading dashes included.
        return sim(host or Host(), argv[1:])
    args = parse(argv)
    try:
        return COMMANDS[args.command](host or Host(), args)
    except Usage as error:
        print(f"chains: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
