#!/usr/bin/env python3
"""Measure the 46 original Examples length-five requests with fresh processes on Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import time

MANYAN = "a39816a873a2c2aabc00dbcef50908e996f3d44b"
EXAMPLES = "ca168055339d5cbcee95b7eefcb97c1ee59f9914"
TLAPM = "c8ddc44a80b621989f96a9ee2c371301c52b109f"
APALACHE = "0.63.0"
APALACHE_MODULE_SHA256 = "a9115b404e72c58fd085f81bc59cc918f8adac49feabfb57f8e285bc7ab5cfac"
COMMUNITY = "202611060952"
BOUND = 5
PEER_RECORD = Path(__file__).resolve().parents[3] / "conformance/reports/perf/2026-11-22-bounded-peers.json"
COMPARABLE_OUTCOME = re.compile(r"NoError|ExecutionsTooShort|Error \w+ [1-9][0-9]*")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def core_prefix(output):
    try:
        report = json.loads(output)
    except json.JSONDecodeError:
        return {"outcome": "unclassified"}
    reasons = [d["message"] for d in report.get("diagnostics", []) if d.get("severity") == "error"]
    return {"outcome": report["verdict"], "property": report.get("property"),
            "reason": (report.get("stopped") or {}).get("resource") or report.get("message") or "; ".join(reasons) or None,
            "distinct": (report.get("statistics") or {}).get("distinct"),
            "depth": (report.get("statistics") or {}).get("depth"),
            "workers_used": (report.get("options") or {}).get("workers", {}).get("used")}


def measure(command, directory, temp, seconds, environment, separate_stderr=False):
    out = temp / "log"
    err = temp / "stderr"
    rss = temp / "rss"
    start = time.monotonic()
    with out.open("wb") as stream, err.open("wb") as diagnostics:
        process = subprocess.run(
            ["/usr/bin/time", "-qf", "%M", "-o", rss, "timeout", "-k", "5s", f"{seconds}s", *command],
            cwd=directory, env=environment,
            stdout=stream, stderr=diagnostics if separate_stderr else subprocess.STDOUT, check=False)
    elapsed = time.monotonic() - start
    code = process.returncode
    output = out.read_text(errors="replace")
    timing = {"exit": code, "wall_s": round(elapsed, 5), "peak_rss_kib": int(rss.read_text().strip())}
    return output, err.read_text(errors="replace"), timing


def run_peer(tool, path, cfg, module, directory, temp, seconds):
    from symbolic_runner import apalache_outcome, manyan_outcome

    if tool == "manyan":
        command = [path, "-symbolic", "-length", str(BOUND), "-config", cfg, module.stem]
    elif tool == "core_prefix":
        command = [path, "check", module.name, "--config", cfg, "--workers", "1", "--seed", "0",
                   "--fp", "0", "--max-depth", "6", "--max-memory", "2g", "--output", "json",
                   "--time-limit", f"{seconds - 1}s"]
    else:
        command = [path, "check", f"--length={BOUND}", f"--config={cfg}",
                   f"--out-dir={temp}/out", module.name]
    output, _, timing = measure(command, directory, temp, seconds,
                                {**os.environ, "JVM_ARGS": "-Xmx2g", "LC_ALL": "C"})
    code = timing["exit"]
    if tool == "core_prefix":
        detail = {"outcome": "timeout" if code == 124 else "killed"} if code in (124, 137) else core_prefix(output)
        return {**detail, **timing}
    if code in (124, 137):
        outcome = "timeout" if code == 124 else "killed"
    elif tool == "manyan":
        outcome = manyan_outcome(output, code).strip()
    else:
        outcome = apalache_outcome(output, code, temp / "out", (directory / cfg).read_text()).strip()
    # The upstream normalizer maps equivalent tool-specific exits. Keep the raw
    # exit separately and never identify two refusals as semantic agreement.
    lines = outcome.splitlines()
    if lines[0] in ("NoError", "ExecutionsTooShort") and code != 0:
        outcome = "unclassified"
    elif lines[0].startswith(("Error ", "Deadlock ")) and code == 0:
        outcome = "unclassified"
    elif not re.fullmatch(r"NoError|ExecutionsTooShort|Error [\w]+(?: [1-9][0-9]*)?|Deadlock [1-9][0-9]*", lines[0]):
        outcome = lines[0] if lines[0] in {"timeout", "killed", "Refused"} else "unclassified"
    else:
        outcome = lines[0]
    error = re.search(r"^Error: (.*)$", output, re.M)
    detail = {"diagnostic": error[1]} if error and outcome == "Refused" else {}
    return {"outcome": outcome, **detail, **timing}


def json_report(output):
    try:
        report = json.loads(output)
    except json.JSONDecodeError:
        return {}
    return report if isinstance(report, dict) else {}


def replay_word(dive, module, cfg, directory, trace, seconds):
    command = [dive, "validate-trace", module, "--config", cfg, "--trace", trace,
               "--compat=tlc", "--seed", "0", "--fp", "0", "--output", "json"]
    checked = subprocess.run(["timeout", "-k", "5s", f"{seconds}s", *command], cwd=directory,
                             capture_output=True, text=True, errors="replace", check=False)
    report = json_report(checked.stdout)
    result = {"exit": checked.returncode, "result": report.get("result", "unclassified"),
              "sha256": digest(trace)}
    word = json_report(trace.read_text(errors="replace"))
    states = word.get("states")
    result["states"] = len(states) if isinstance(states, list) else None
    return result, word.get("ending")


def dive_outcome(report, code, row, replay, ending):
    verdict = report.get("verdict")
    if code in (124, 137) or (code == 5 and verdict == "stopped"):
        return "inconclusive", report.get("reason") or f"resource cutoff (exit {code})"
    if code == 3 and verdict == "unsupported":
        return "unsupported", report.get("reason")
    success = code == 0 and verdict in ("bounded-safe", "executions-too-short")
    violation = code == 12 and verdict == "invariant-violation"
    if not (success or violation):
        return "unclassified", report.get("reason") or f"unexpected verdict {verdict!r} (exit {code})"
    query = report.get("query") or {}
    expected_sources = [row["module_sha256"], row["cfg_sha256"]]
    if (report.get("strategy") != "symbolic-path" or query.get("bounds") != [BOUND]
            or query.get("k_induction") is not None
            or query.get("source_sha256") != expected_sources or report.get("model_proved") is not False
            or report.get("active_properties") != row["invariants"] or row["properties"]):
        return "wrong-question", "report does not bind the original length-five invariant question"
    if success:
        executions = "sat" if verdict == "bounded-safe" else "unsat"
        bounds = report.get("completed_bounds") or []
        if (replay is not None or len(bounds) != 1 or bounds[0].get("path_bound") != BOUND
                or bounds[0].get("bad_prefix") != "unsat" or bounds[0].get("executions") != executions):
            return "wrong-question", "report does not establish the requested final bound"
        return ("NoError" if executions == "sat" else "ExecutionsTooShort"), None
    depth = report.get("path_depth")
    finding = report.get("ending") or {}
    name = finding.get("name")
    if replay is not None and replay["exit"] in (124, 137):
        return "inconclusive", f"independent trace replay resource cutoff (exit {replay['exit']})"
    if (report.get("trace_validated") is not True or replay is None or replay["exit"] != 0
            or replay["result"] != "valid" or finding != ending):
        return "unclassified", "independent trace replay did not certify the reported ending"
    if (type(depth) is not int or not 0 <= depth <= BOUND or replay["states"] != depth + 1
            or finding.get("kind") != "invariant" or name not in row["invariants"]):
        return "wrong-question", "invariant or length in the replayed word does not match the question"
    return f"Error {name} {depth + 1}", None


def run_dive(dive, row, directory, temp, seconds, peers):
    cfg = Path(row["cfg"]).name
    module = Path(row["module"]).name
    if digest(directory / cfg) != row["cfg_sha256"] or digest(directory / module) != row["module_sha256"]:
        raise ValueError(f"staged source differs from the peer record: {row['cfg']}")
    trace = temp / "word.json"
    command = [dive, "check", module, "--config", cfg, "--strategy", "symbolic-path",
               "--path-bound", str(BOUND), "--trace", trace, "--output", "json", "--exit-codes", "tlc",
               "--time-limit", f"{seconds}s", "--max-memory", "8g"]
    environment = {**os.environ, "LC_ALL": "C"}
    output, diagnostics, timing = measure(command, directory, temp, seconds, environment, separate_stderr=True)
    report = json_report(output)
    if isinstance(report.get("trace"), dict) and not trace.exists():
        trace.write_text(json.dumps(report["trace"]))
    replay, ending = replay_word(dive, module, cfg, directory, trace, seconds) if trace.is_file() else (None, None)
    outcome, reason = dive_outcome(report, timing["exit"], row, replay, ending)
    if not report and outcome == "unclassified" and (diagnostics.strip() or output.strip()):
        reason = (diagnostics.strip() or output.strip()).splitlines()[0]
    comparable = COMPARABLE_OUTCOME.fullmatch(outcome)
    agreement = {tool: outcome == peer for tool, peer in peers.items()
                 if comparable and COMPARABLE_OUTCOME.fullmatch(peer)}
    result = {"outcome": outcome, **timing, "agreement": agreement}
    if reason:
        result["reason"] = reason.replace(str(temp), "<scratch>")[:700]
    if replay is not None:
        result["replay"] = replay
    return result


def pinned_peers():
    record = json.loads(PEER_RECORD.read_text())
    expected = {"examples": EXAMPLES, "manyan": MANYAN, "apalache": APALACHE,
                "tlapm_library": TLAPM, "community_modules": COMMUNITY, "transition_bound": BOUND}
    if any(record.get(key) != value for key, value in expected.items()):
        raise ValueError("peer record does not match the pinned question")
    rows = {row["cfg"]: row for row in record["rows"]}
    if len(record["rows"]) != 46 or len(rows) != 46:
        raise ValueError("peer record must contain 46 distinct configurations")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manyan_checkout", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--only", default="", help="substring of the configuration path")
    parser.add_argument("--seconds", type=int, default=90)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dive-prefix", type=Path,
                      help="instead run a separate explicit Core prefix diagnostic on the same input bytes")
    mode.add_argument("--dive", type=Path,
                      help="run only Dive symbolic-path and compare with the existing peer outcomes")
    args = parser.parse_args()
    root = args.manyan_checkout.resolve()
    if args.seconds < 2:
        parser.error("--seconds must be at least two")
    revision = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    if revision != MANYAN:
        parser.error(f"expected Manyan {MANYAN}")
    subprocess.run(["git", "-C", root, "diff", "--quiet", "HEAD", "--", "bench", "tests", "Makefile",
                    "manyan.c", "manyan.h", "manyan-std.c", "manyan-std.h"], check=True)
    sys.path[:0] = [str(root / "bench"), str(root / "tests")]
    from symbolic import models, stage
    from symbolic_runner import named

    obj = root / ".obj"
    examples = obj / f"Examples-{EXAMPLES}"
    apalache = obj / f"apalache-{APALACHE}"
    libraries = [obj / f"CommunityModules-{COMMUNITY}", obj / f"tlapm-{TLAPM}" / "library"]
    apalache_module = obj / f"Apalache-{APALACHE}" / "Apalache.tla"
    paths = {"manyan": root / "manyan", "apalache": apalache / "bin/apalache-mc"}
    if args.dive:
        paths = {"dive": args.dive.resolve()}
        if not apalache_module.is_file() or digest(apalache_module) != APALACHE_MODULE_SHA256:
            parser.error(f"missing or changed Einstein dependency: {apalache_module}")
        libraries.append(apalache_module.parent)
    elif args.dive_prefix:
        paths = {"core_prefix": args.dive_prefix.resolve()}
    selected = list(models(examples, args.only))
    if not selected or (not args.only and len(selected) != 46):
        parser.error("selection does not match the pinned Examples manifests")
    binaries = list(paths.values())
    if not (args.dive or args.dive_prefix):
        binaries.extend(sorted((apalache / "lib").glob("*.jar")))
    report = {
        "schema": "dive-bounded-peers-v1", "examples": EXAMPLES, "manyan": MANYAN, "apalache": APALACHE,
        "tlapm_library": TLAPM, "community_modules": COMMUNITY,
        "linux": platform.release(), "arch": platform.machine(),
        "cpu": next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                     if line.startswith("model name")), None),
        "binaries_sha256": {p.name: digest(p) for p in binaries},
        "question": "Core explicit search, stopping before admitting a new state deeper than level 6"
                    if args.dive_prefix else "bounded symbolic search up to five transitions",
        "transition_bound": None if args.dive_prefix else BOUND, "seconds_per_process": args.seconds, "processes_per_cell": 1,
        "checker_workers": "one requested" if args.dive_prefix else "both upstream defaults; bounded CLI has no worker flag",
        "measurement": "one fresh process per tool/config; monotonic wall seconds; GNU time maximum RSS, KiB",
        "rows": [],
    }
    if args.dive:
        recorded = pinned_peers()
        selected_paths = {model["path"] for _, model in selected}
        if len(selected_paths) != len(selected) or (not args.only and selected_paths != set(recorded)):
            parser.error("selected configurations differ from the peer record")
        if any(not path.is_dir() for path in libraries):
            parser.error("missing a pinned CommunityModules or TLAPS library directory")
        report.update(schema="dive-bounded-peer-column-v1",
                      peer_record=PEER_RECORD.name, peer_record_sha256=digest(PEER_RECORD),
                      apalache_module_sha256=APALACHE_MODULE_SHA256,
                      dive_version=subprocess.check_output([paths["dive"], "--version"], text=True).strip(),
                      dive_engine="in-process", checker_max_memory="8g",
                      address_space_limit_mib=None,
                      checker_workers="symbolic-path default (one worker)",
                      measurement=report["measurement"] + "; independent replay outside the measurement")
    else:
        report["java"] = subprocess.check_output(["java", "-version"], stderr=subprocess.STDOUT,
                                                 text=True).splitlines()[0]
    with args.output.open("x") as target:
        for i, (mod, model) in enumerate(selected):
            path = Path(model["path"])
            module = Path(mod["path"])
            cfg = (examples / path).read_text()
            declarations = re.sub(r"\\\*[^\n]*", "", cfg)
            row = {"cfg": path.as_posix(), "module": module.as_posix(),
                   "cfg_sha256": digest(examples / path), "module_sha256": digest(examples / module),
                   "invariants": named(declarations, "INVARIANT"), "properties": named(declarations, "PROPERT")}
            if args.dive:
                peer = recorded.get(row["cfg"])
                if peer is None or any(peer.get(key) != value for key, value in row.items()):
                    parser.error(f"input differs from the pinned peer record: {path}")
                row["peer_outcomes"] = {tool: peer[tool]["outcome"] for tool in ("manyan", "apalache")}
            for tool in (list(paths) if i % 2 == 0 else list(reversed(paths))):
                with tempfile.TemporaryDirectory() as raw:
                    temp = Path(raw)
                    directory = temp / "spec"
                    stage(examples / path.parent, libraries, directory)
                    if tool == "dive":
                        row[tool] = run_dive(paths[tool], row, directory, temp,
                                             args.seconds, row["peer_outcomes"])
                    else:
                        row[tool] = run_peer(tool, paths[tool], path.name, module, directory, temp, args.seconds)
            report["rows"].append(row)
            print(path, *(row[tool]["outcome"] for tool in paths), flush=True)
        json.dump(report, target, indent=2)
        target.write("\n")


if __name__ == "__main__":
    main()
