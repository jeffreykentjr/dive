#!/usr/bin/env python3
"""Spike S5 (throwaway): bounded path obligations solved through Sail.

For each model, `dive check --strategy symbolic-path` writes its query as
SMT-LIB (``DIVE_SPIKE_SMT``), ``sail runtime execute`` solves it with Sail's
pinned Z3, and pinned Apalache answers the same question. Models are the 46
length-five Examples requests and the bounded Apalache probes. Records
answers and, for a quiet host, wall times.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MANYAN = "a39816a873a2c2aabc00dbcef50908e996f3d44b"
EXAMPLES = "ca168055339d5cbcee95b7eefcb97c1ee59f9914"
TLAPM = "c8ddc44a80b621989f96a9ee2c371301c52b109f"
COMMUNITY = "202611060952"
COMMUNITY_SHA = "a3b27c40f1fb5085f30c6ead37e918457f8cfc62c1e50a1dc668ef592ad2b5fb"
SAIL = "0.4.2"


def git_at(directory, repo, revision):
    """Fetch one commit of `repo` into `directory`."""
    if (directory / ".git").is_dir():
        return directory
    run = lambda *a: subprocess.run(["git", "-C", directory, *a], check=True, capture_output=True)
    directory.mkdir(parents=True)
    run("init", "-q")
    run("fetch", "-q", "--depth", "1", repo, revision)
    run("checkout", "-q", "FETCH_HEAD")
    return directory


def download(url, path, sha=None):
    """Download `url` to `path` and check its digest."""
    if not path.exists():
        urllib.request.urlretrieve(url, path)
    if sha and hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise SystemExit(f"digest of {url} differs")
    return path


def setup(work):
    """Fetch the pinned inputs and Sail."""
    obj = work / "obj"
    obj.mkdir(parents=True, exist_ok=True)
    manyan = git_at(obj / "manyan", "https://github.com/soasme/manyan", MANYAN)
    examples = git_at(obj / "examples", "https://github.com/tlaplus/Examples", EXAMPLES)
    tlapm = git_at(obj / "tlapm", "https://github.com/tlaplus/tlapm", TLAPM)
    community = obj / "community"
    if not community.exists():
        community.mkdir()
        jar = download(
            f"https://github.com/tlaplus/CommunityModules/releases/download/{COMMUNITY}/CommunityModules-deps.jar",
            obj / "modules.jar", COMMUNITY_SHA)
        subprocess.run(["unzip", "-q", "-o", jar, "*.tla", "-d", community], check=True)
    apalache_module = obj / "apalache-module"
    apalache_module.mkdir(exist_ok=True)
    download("https://raw.githubusercontent.com/apalache-mc/apalache/v0.63.0/src/tla/Apalache.tla",
             apalache_module / "Apalache.tla")
    name = f"sail-{SAIL}-x86_64-unknown-linux-gnu.tar.gz"
    base = f"https://github.com/jeffreykentjr/sail/releases/download/v{SAIL}/{name}"
    digest = download(base + ".sha256", obj / (name + ".sha256")).read_text().split()[0]
    archive = download(base, obj / name, digest)
    with tarfile.open(archive) as tar:
        tar.extractall(obj / "sail", filter="data")
    sail = next(p for p in (obj / "sail").rglob("sail") if p.is_file())
    return manyan, examples, [community, tlapm / "library", apalache_module], sail


def apalache_command():
    """The pinned Apalache the conformance harness fetched."""
    pin = tomllib.loads((ROOT / "conformance/oracles.toml").read_text())["apalache"][0]
    cache = Path(os.environ.get("DIVE_CACHE_DIR", Path.home() / ".cache/dive"))
    jar = cache / "apalache" / pin["jar_sha256"] / "apalache.jar"
    version = pin["jre"]["version"].split("+")[0]
    java = next(p for p in cache.rglob("bin/java") if version in str(p.parent.parent.joinpath("release").read_text()))
    return [str(java), "-Xmx4g", "-XX:+UseG1GC", "--sun-misc-unsafe-memory-access=allow",
            "--enable-native-access=ALL-UNNAMED", "-jar", str(jar)]


def timed(command, cwd, seconds, env=None):
    """Run a command; return its code, output and wall time."""
    start = time.monotonic()
    try:
        done = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True,
                              errors="replace", timeout=seconds, check=False)
        code, out = done.returncode, done.stdout + done.stderr
    except subprocess.TimeoutExpired:
        code, out = 124, "timeout"
    return code, out, round(time.monotonic() - start, 4)


def solve(sail, script, work, resource_limit, seconds=300):
    """Solve one transcript through Sail; return answers, outcome and wall time."""
    request = work / "request.json"
    request.write_text(json.dumps({"version": 1, "input": {"kind": "smt", "queries": [{
        "obligation_id": "bounded/path", "requirement_ids": ["safety"], "backend": "z3",
        "script": script,
        "limits": {"resource_limit": resource_limit, "wall_time_ms": seconds * 1000,
                   "input_bytes": 16 * 1024 * 1024, "output_bytes": 16 * 1024 * 1024}}]}}))
    start = time.monotonic()
    done = subprocess.run([sail, "runtime", "execute", "--file", request, "--cache", work / "cache"],
                          capture_output=True, text=True, errors="replace", timeout=seconds + 60, check=False)
    wall = round(time.monotonic() - start, 4)
    try:
        result = json.loads(done.stdout)["output"]["results"][0]
    except (ValueError, KeyError, IndexError):
        return None, (done.stdout + done.stderr)[-600:], wall, None
    answers = [check["answer"] for check in result.get("checks", [])]
    return answers, result.get("outcome"), wall, result.get("solver")


def verdict(checks, answers):
    """Compose one outcome from the manifest and the answers."""
    if answers is None or len(answers) != len(checks):
        return "no-answer"
    if "unknown" in answers:
        return "unknown"
    for (depth, name), answer in zip(checks[:-1], answers[:-1]):
        if answer == "sat":
            kind, _, label = name.partition(" ")
            if kind == "invariant":
                return f"Error {label} {int(depth) + 1}"
            if kind == "deadlock":
                return f"Deadlock {int(depth) + 1}"
            return f"{name} {int(depth) + 1}"
    return "NoError" if answers[-1] == "sat" else "ExecutionsTooShort"


def agrees(ours, theirs):
    """Whether two outcomes name the same result (invariant names may differ
    when several fail at one depth)."""
    return ours == theirs


def run_model(label, directory, module, cfg, args, apalache_outcome, extra=()):
    """One model through dive, Sail and Apalache."""
    row = {"model": label}
    out = args.work / "rows" / re.sub(r"\W", "_", label)
    out.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "DIVE_SPIKE_SMT": str(out), "LC_ALL": "C"}
    for stale in ("query.smt2", "checks.tsv"):
        (out / stale).unlink(missing_ok=True)
    code, text, row["dive_s"] = timed(
        [str(args.dive), "check", module, "--config", cfg, "--strategy", "symbolic-path",
         "--path-bound", str(extra[0] if extra else 5), "--output", "json", "--exit-codes", "tlc",
         "--time-limit", "300s", "--max-memory", "8g"], directory, 320, env)
    try:
        report = json.loads(text[text.index("{"):])
    except ValueError:
        report = {}
    row["dive"] = {"exit": code, "verdict": report.get("verdict"), "reason": str(report.get("reason"))[:200]}
    if (out / "query.smt2").exists():
        script = (out / "query.smt2").read_text()
        checks = [line.split("\t", 1) for line in (out / "checks.tsv").read_text().splitlines()]
        row["script_bytes"] = len(script)
        row["checks"] = len(checks)
        answers, outcome, row["sail_s"], solver = solve(args.sail, script, out, args.resource_limit)
        row["smt"] = verdict(checks, answers)
        row["sail_outcome"] = outcome if answers is not None else str(outcome)
        if solver:
            row["solver"] = solver.get("version")
    else:
        row["smt"] = "not-exported"
    if args.apalache:
        command = [*args.apalache, f"--out-dir={out}/apalache", "check", f"--length={extra[0] if extra else 5}",
                   f"--config={cfg}", *extra[1:], module]
        code, text, row["apalache_s"] = timed(command, directory, 900)
        if code == 124:
            row["apalache"] = "timeout"
        else:
            row["apalache"] = apalache_outcome(text, code, out / "apalache",
                                               (directory / cfg).read_text()).strip().splitlines()[0]
        row["agree"] = agrees(row["smt"], row["apalache"])
    print(label, row["dive"]["verdict"], row.get("smt"), row.get("apalache"), row.get("sail_outcome"),
          row.get("script_bytes"), flush=True)
    return row


def probes(args, apalache_outcome):
    """The bounded Apalache probes, which include violations."""
    queries = tomllib.loads((ROOT / "conformance/apalache/queries.toml").read_text())["query"]
    base = ROOT / "conformance/apalache"
    for query in queries:
        if query["corpus"] != "apalache-probes" or query["kind"] != "bounded" or "cinit" in query:
            continue
        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            module = base / "probes" / query["module"]
            for source in module.parent.glob("*.tla"):
                (directory / source.name).write_text(source.read_text())
            cfg = query.get("local_config")
            text = (base / cfg).read_text() if cfg else module.with_suffix(".cfg").read_text()
            # Apalache is asked with --no-deadlock, so dive is too.
            if "CHECK_DEADLOCK" not in text:
                text += "\nCHECK_DEADLOCK FALSE\n"
            name = module.stem + ".cfg"
            (directory / name).write_text(text)
            yield run_model(f"probe {module.stem} {query['name']}", directory, module.name, name, args,
                            apalache_outcome, (query["length"], "--no-deadlock"))


def main():
    """Run the panel and the probes."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--dive", type=Path, required=True)
    parser.add_argument("--only", default="")
    parser.add_argument("--resource-limit", type=int, default=4_000_000_000)
    parser.add_argument("--no-apalache", action="store_true")
    args = parser.parse_args()
    args.work = args.work.resolve()
    args.dive = args.dive.resolve()
    manyan, examples, libraries, args.sail = setup(args.work)
    args.apalache = None if args.no_apalache else apalache_command()
    sys.path[:0] = [str(manyan / "bench"), str(manyan / "tests")]
    from symbolic import models, stage
    from symbolic_runner import apalache_outcome

    rows = [] if args.only else list(probes(args, apalache_outcome))
    for module, model in models(examples, args.only):
        path = Path(model["path"])
        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw).resolve() / "spec"
            stage(examples / path.parent, libraries, directory)
            rows.append(run_model(str(path), directory, Path(module["path"]).name, path.name, args,
                                  apalache_outcome))
    args.output.write_text(json.dumps({"schema": "spike-smt-sail-v1", "resource_limit": args.resource_limit,
                                       "rows": rows}, indent=1) + "\n")


if __name__ == "__main__":
    main()
