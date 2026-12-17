#!/usr/bin/env python3
"""Qualify one exact Sail and dive pair on the isolated S7 measurement host."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import tomllib
from urllib.request import ProxyHandler, Request, build_opener

TOOLS = Path(__file__).resolve().parent
REVISION = re.compile(r"[0-9a-f]{40}")
DIGEST = re.compile(r"[0-9a-f]{64}")
LABEL = "s7v03"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def output(command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def linked_revision(metadata, revision):
    crates = [package for package in metadata["packages"] if package["name"].startswith("dive-")]
    require(any(package["name"] == "dive-api" for package in crates),
            "the Sail dependency graph has no Dive API")
    for package in crates:
        origin = package["source"] or ""
        url, _, locked = origin.partition("#")
        repository = url.partition("?")[0].removesuffix(".git")
        require(repository == "git+https://github.com/jeffreykentjr/dive" and locked == revision,
                f"{package['name']} does not link the requested Dive revision")


def timing_instance():
    base = "http://169.254.169.254/latest"
    opener = build_opener(ProxyHandler({}))
    request = Request(f"{base}/api/token", method="PUT",
                      headers={"X-aws-ec2-metadata-token-ttl-seconds": "60"})
    with opener.open(request, timeout=5) as response:
        token = response.read().decode()
    request = Request(f"{base}/dynamic/instance-identity/document",
                      headers={"X-aws-ec2-metadata-token": token})
    with opener.open(request, timeout=5) as response:
        return json.load(response)


def pinned_inputs(root, home, env):
    pins = tomllib.loads((root / "conformance/oracles.toml").read_text())
    tlc = next(oracle for oracle in pins["tlc"] if oracle.get("default"))
    jre = pins["jre"]["platforms"]["linux-x86_64"]["sha256"]
    cache = Path(env.get("DIVE_CACHE_DIR", home / ".cache/dive"))
    if env.get("JAVA"):
        java = Path(env["JAVA"])
    else:
        candidates = sorted((cache / "jre" / jre).glob("jdk*/bin/java"))
        require(len(candidates) == 1, "expected one executable in the pinned JRE cache")
        java = candidates[0]
    jar = Path(env.get("TLA2TOOLS") or cache / "sha256" / tlc["sha256"] / "tla2tools.jar")
    require(os.access(java, os.X_OK) and jre in java.resolve().parts, "Java is outside the pinned JRE cache")
    require(sha256(jar) == tlc["sha256"], "TLC jar does not match its pin")
    examples = home / "examples"
    corpora = tomllib.loads((root / "conformance/corpora.toml").read_text())
    examples_pin = next(corpus["commit"] for corpus in corpora["corpus"] if corpus["id"] == "examples")
    require(output(["git", "rev-parse", "HEAD"], examples) == examples_pin, "Examples does not match its pin")
    require(not output(["git", "status", "--porcelain"], examples), "Examples checkout has unpinned edits")
    return java, jar, examples, root / "conformance/golden" / tlc["id"] / "examples"


def proof_rows(cold, warm, *, format_name, verdict_key, verdict, reused_key):
    require(all(row.get("format") == format_name and row.get(verdict_key) == verdict for row in (cold, warm)),
            f"{format_name} did not prove the requested claim")
    require(type(cold.get(reused_key)) is int and cold[reused_key] == 0
            and type(warm.get(reused_key)) is int and warm[reused_key] > 0,
            f"{format_name} did not prove cold and warm receipt reuse")


def matching_receipts(cold, warm, golden):
    require(cold["outcome"] == warm["outcome"] == "completed", "temporal replay did not complete")
    require(cold["cache_hit"] is False and warm["cache_hit"] is True, "temporal replay did not prove receipt reuse")
    for field in ("cache_key", "worker_sha256", "request_sha256"):
        require(DIGEST.fullmatch(warm[field]), f"temporal replay has no {field}")
        if field != "cache_key":
            require(cold[field] == warm[field], f"temporal replay changed its {field}")
    response = cold["response"]
    require(response == warm["response"] and response["outcome"] == "refuted",
            "the native response changed or did not refute the property")
    report = response["native_report"]
    require(report["property"] == golden["violated_property"] and report["statistics"]["distinct"] == golden["distinct"],
            "the native report disagrees with the golden")
    validations = response["validations"]
    require(validations and all(check["result"] == "valid" for check in validations),
            "the native counterexample did not validate")


def smoke(run, out, data, root, sail):
    proof = out / "proofs"
    proof.mkdir(mode=0o700)
    key = proof / "key"
    models = root / "crates/dive-api/tests/fixtures/symbolic-formats/python-preview/models"
    try:
        with os.fdopen(os.open(key, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as secret:
            secret.write(secrets.token_bytes(32))
        checks = (
            ("property", "Families", ["--property-proof", "Diagonal", "--type-invariant", "TypeOK"],
             "dive-property-proof-v1", "proof", "inductive-safety", "reused_obligations"),
            ("source", "Bounds", ["--strategy", "source-obligations", "--layout", "Layout",
                                  "--candidate", "All", "--property", "Safety"],
             "dive-source-obligations-v1", "result", "proved", "retained"),
        )
        for name, module, args, format_name, verdict_key, verdict, reused_key in checks:
            rows = []
            for phase in ("cold", "warm"):
                report = proof / f"{name}-{phase}.json"
                run([sail, "runtime", "symbolic-check", "--time-limit", "60", "--session", proof / name,
                     "--module", models / f"{module}.tla", "--config", models / f"{module}.cfg", *args],
                    env={"PATH": "", "HOME": str(proof), "DIVE_SYMBOLIC_PROOF_KEY": str(key)}, artifact=report)
                rows.append(json.loads(report.read_text()))
            proof_rows(*rows, format_name=format_name, verdict_key=verdict_key, verdict=verdict,
                       reused_key=reused_key)
    finally:
        key.unlink(missing_ok=True)

    run([sys.executable, "-I", TOOLS / "s7.py", "fixtures", LABEL])
    receipt = out / "temporal-receipt"
    receipt.mkdir(mode=0o700)
    fixture = data / "fixtures/DieHard"
    rows = []
    for phase in ("cold", "warm"):
        report = receipt / f"{phase}.json"
        run([sail, "runtime", "execute", "--cache", receipt / "cache", "--file", fixture / "envelope.json"],
            env={"PATH": "", "SAIL_CACHE_DIR": str(receipt / "runtime-cache")}, artifact=report)
        rows.append(json.loads(report.read_text())["output"]["result"])
    matching_receipts(*rows, json.loads((fixture / "fixture.json").read_text())["golden"])


def qualify(args, home, out, run, environment):
    root = home / "dive"
    env = dict(environment)
    for key in ("JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS", "CLASSPATH",
                "S7_N", "DIVE_COMPAT", "DIVE_CORE_OPT", "DIVE_CHAOS"):
        env.pop(key, None)
    env.update(PATH=f"{home / '.cargo/bin'}:{env.get('PATH', '')}", CARGO_NET_GIT_FETCH_WITH_CLI="true")
    env.setdefault("CARGO_BUILD_JOBS", "4")
    env.pop("CARGO_TARGET_DIR", None)  # s7build.py installs from its source's target/.
    if not args.smoke_only:
        instance = timing_instance()
        (out / "instance.json").write_text(json.dumps(instance, indent=2) + "\n")
        require(instance["instanceType"] == "c7i.8xlarge", "S7 timings require a dedicated c7i.8xlarge")

    data = out / "data"
    data.mkdir()
    source, install = home / f"src-{LABEL}", home / f"inst-{LABEL}"
    run([sys.executable, "-I", TOOLS / "s7build.py", LABEL, args.sail_rev], env=env)
    require((home / f"inst-{LABEL}.rev").read_text().strip() == args.sail_rev, "Sail source revision differs")
    metadata = out / "metadata.json"
    run(["cargo", "metadata", "--format-version", "1", "--locked"], cwd=source, env=env, artifact=metadata)
    linked_revision(json.loads(metadata.read_text()), args.dive_rev)
    require(not output(["git", "status", "--porcelain", "--untracked-files=no"], root), "dive checkout is dirty")
    run(["git", "fetch", "-q", "origin"], cwd=root, env=env)
    run(["git", "checkout", "-q", "--detach", args.dive_rev], cwd=root, env=env)
    require(output(["git", "rev-parse", "HEAD"], root) == args.dive_rev, "dive source revision differs")
    target = out / "dive-target"
    run(["cargo", "build", "-q", "--release", "--locked", "-p", "dive-cli", "--bin", "dive"],
        cwd=root, env={**env, "CARGO_TARGET_DIR": str(target)})

    java, jar, examples, golden = pinned_inputs(root, home, env)
    dive = target / "release/dive"
    sail, worker, bench = install / "bin/sail", install / "bin/sail-runtime-worker", install / "temporal_bench"
    env.update(JAVA=str(java), TLA2TOOLS=str(jar), EXAMPLES=str(examples), GOLDEN=str(golden),
               OUT=str(data), DIVE_BIN=str(dive), SAIL_BIN=str(sail), WORKER=str(worker), BENCH=str(bench))
    env.pop("PERF_MEM", None)
    identities = [java, jar, dive, sail, worker, bench, source / "Cargo.lock", root / "Cargo.lock",
                  *sorted(TOOLS.glob("s7*.py")), TOOLS / "sail_temporal.py", TOOLS / "temporal_bench.rs"]
    identity = out / "identity.txt"
    with identity.open("w") as log:
        print(f"Sail source {args.sail_rev}\nDive source {args.dive_rev}", file=log)
        for path in identities:
            print(f"{sha256(path)}  {path}", file=log)
    for command in ([dive, "--version"], [java, "-version"], ["lscpu"],
                    ["cat", "/sys/kernel/mm/transparent_hugepage/enabled"], ["uname", "-a"]):
        run(command, artifact=identity, append=True, merge_output=True)

    def run_sail(command, **kwargs):
        kwargs.setdefault("env", env)
        run(command, **kwargs)

    smoke(run_sail, out, data, root, sail)
    if args.smoke_only:
        (out / "SMOKE_DONE").touch()
        return

    timing = out / "timing-host.txt"
    for command in (["date", "-u", "+%FT%TZ"], ["numactl", "--hardware"], ["cat", "/proc/loadavg"]):
        run(command, artifact=timing, append=True)
    facts = ("cpufreq/scaling_governor", "cpufreq/scaling_min_freq", "cpufreq/scaling_max_freq",
             "smt/control", "intel_pstate/no_turbo")
    with timing.open("a") as log, open(os.devnull, "wb") as discard:
        for fact in facts:
            root_path = Path("/sys/devices/system/cpu")
            path = root_path / "cpu0" / fact if fact.startswith("cpufreq") else root_path / fact
            if path.is_file():
                print(f"{path} {path.read_text().strip()}", file=log)
        for path in (install, data / "fixtures", java.parent.parent, jar, dive):
            files = path.rglob("*") if path.is_dir() else [path]
            for file in files:
                if file.is_file() and not file.is_symlink():
                    with file.open("rb") as content:
                        shutil.copyfileobj(content, discard)

    for part in ("latency", "first", "loop", "through", "only", "ratio"):
        run([sys.executable, "-I", TOOLS / "s7.py", part, LABEL], env={**env, "S7_FRESH": "1"})
    replay = f"{LABEL}-replay"
    for alias, path in ((home / f"inst-{replay}", install), (home / f"src-{replay}", source)):
        if alias.is_symlink():
            alias.unlink()
        alias.symlink_to(path, target_is_directory=True)
    for part in ("latency", "loop", "through"):
        run([sys.executable, "-I", TOOLS / "s7.py", part, replay], env={**env, "S7_FRESH": "0"})
    run([sys.executable, "-I", TOOLS / "s7-qualify.py", data, LABEL, replay],
        artifact=out / "qualification.json")
    (out / "CHAIN_DONE").touch()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sail_rev")
    parser.add_argument("dive_rev")
    parser.add_argument("--smoke-only", action="store_true")
    args = parser.parse_args(argv)
    if not all(REVISION.fullmatch(rev) for rev in (args.sail_rev, args.dive_rev)):
        parser.error("both revisions must be full lowercase git SHAs")
    home = Path.home()
    out = Path(tempfile.mkdtemp(prefix="s7-0.3.", dir=os.environ.get("S7_RESULTS_ROOT", home))).resolve()
    print(f"S7 results {out}", flush=True)
    with (out / "chain.log").open("w") as log:
        def run(command, *, cwd=None, env=None, artifact=None, append=False, merge_output=False):
            print("+", " ".join(map(str, command)), file=log, flush=True)
            if artifact is None:
                subprocess.run(command, cwd=cwd, env=env, check=True, stdout=log, stderr=log)
            else:
                with artifact.open("a" if append else "w") as stream:
                    error_output = subprocess.STDOUT if merge_output else log
                    subprocess.run(command, cwd=cwd, env=env, check=True, stdout=stream, stderr=error_output)

        try:
            qualify(args, home, out, run, os.environ)
        except (KeyError, OSError, TypeError, ValueError, subprocess.CalledProcessError) as error:
            print(error, file=log)
            print(f"S7 failed: {error}. See {out / 'chain.log'}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
