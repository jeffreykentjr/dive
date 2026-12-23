#!/usr/bin/env python3
"""Spike S5 on S1's scripts (throwaway): Sail against direct Z3 and TLC.

For each model of ``spike/models``, emit the bounded SMT-LIB script of the S1
lowering, solve it with the ``z3`` binary and through ``sail runtime execute``,
and compare both with each other and with TLC's verdict and depth.
"""

import json
import os
import pathlib
import re
import subprocess
import sys
import tarfile
import urllib.request
import hashlib

from run import BOUND, CACHE, OUT, ROOT, run, tlc

SAIL = "https://github.com/jeffreykentjr/sail/releases/download/v0.4.2/sail-0.4.2-x86_64-unknown-linux-gnu.tar.gz"


def fetch_sail(work: pathlib.Path) -> pathlib.Path:
    """Download the Sail release, check its digest and return the binary."""
    work.mkdir(parents=True, exist_ok=True)
    archive = work / "sail.tar.gz"
    urllib.request.urlretrieve(SAIL, archive)
    with urllib.request.urlopen(SAIL + ".sha256") as published:
        expected = published.read().split()[0].decode()
    if hashlib.sha256(archive.read_bytes()).hexdigest() != expected:
        raise SystemExit("the Sail archive's digest differs")
    with tarfile.open(archive) as tar:
        tar.extractall(work / "sail", filter="data")
    return next(p for p in (work / "sail").rglob("sail") if p.is_file())


def through_sail(sail: pathlib.Path, name: str, script: str, work: pathlib.Path, limit: int | None):
    """Solve one transcript; `limit` None keeps Sail's default limits."""
    query: dict = {"obligation_id": name, "requirement_ids": ["safety"], "backend": "z3", "script": script}
    if limit is not None:
        query["limits"] = {"resource_limit": limit, "wall_time_ms": 300_000,
                           "input_bytes": 16 * 1024 * 1024, "output_bytes": 1024 * 1024}
    request = work / "request.json"
    request.write_text(json.dumps({"version": 1, "input": {"kind": "smt", "queries": [query]}}))
    done = subprocess.run([sail, "runtime", "execute", "--file", request,
                           "--cache", work / f"cache-{'default' if limit is None else 'large'}"],
                          capture_output=True, text=True, errors="replace", timeout=600, check=False)
    try:
        result = json.loads(done.stdout)["output"]["results"][0]
    except (ValueError, KeyError, IndexError):
        return [], (done.stdout + done.stderr)[:600], None
    answers = [check["answer"] for check in result.get("checks", [])]
    failure = result.get("error")
    return answers, failure or result.get("outcome"), (result.get("solver") or {}).get("version")


def smt_verdict(labels: list[str], answers: list[str]) -> str:
    """The first check that is not unsat, as TLC words it."""
    if len(answers) != len(labels):
        return "no-answer"
    for label, answer in zip(labels, answers):
        if answer != "unsat":
            depth, kind = label.split(":")
            return f"{kind}@{depth}" if answer == "sat" else f"unknown@{depth}"
    return "ok"


def tlc_verdict(row: str) -> str:
    """TLC's summary reduced to the same words."""
    fields = dict(part.split("=") for part in row.split())
    # An evaluation error leaves TLC with exit status 255.
    verdict = "error" if fields["verdict"] == "exit255" else fields["verdict"]
    return "ok" if verdict == "ok" else f"{verdict}@{fields['depth']}"


def limit_probe(z3: str, script: str, labels: list[str]) -> dict:
    """Which checks Z3 leaves unknown under Sail's default `rlimit`, and
    whether each is still unknown when it is the only check of the script."""
    def answers(text: str, name: str) -> list[str]:
        path = OUT / name
        path.write_text(text)
        _, output = run([z3, "rlimit=2000000", "-smt2", str(path)])
        path.unlink()
        return [line for line in output.split() if line in ("sat", "unsat", "unknown")]

    pieces = re.split(r"(\(push 1\)\n.*?\(pop 1\)\n)", script, flags=re.S)
    blocks = pieces[1::2]
    whole = answers(script, "whole.smt2")
    unknown = [i for i, answer in enumerate(whole) if answer == "unknown"]
    alone = {}
    for i in unknown:
        kept = iter(range(len(blocks)))
        only = "".join(part if n % 2 == 0 or next(kept) == i else "" for n, part in enumerate(pieces))
        alone[labels[i]] = answers(only, "alone.smt2")
    return {"unknown_in_transcript": [labels[i] for i in unknown], "alone_same_limit": alone,
            "checks_answered_after_first_unknown":
                sum(a != "unknown" for a in whole[unknown[0]:]) if unknown else None}


def main() -> int:
    """Check every model and print one row each."""
    jars = sorted(str(p) for p in CACHE.glob("**/tla2tools*.jar"))
    java = sorted(str(p) for p in CACHE.glob("**/bin/java"))[-1]
    jar = [j for j in jars if "1.7.4" not in j][-1] if len(jars) > 1 else jars[-1]
    for build in (
        ["cargo", "build", "--release", "--locked", "-p", "dive-api", "--example", "symbolic_input"],
        ["cargo", "build", "--release", "--locked", "-p", "dive-symbolic", "--example", "spike_lowering"],
    ):
        code, text = run(build, limit=1800)
        if code:
            print(text[-12000:])
            return 1
    z3 = run(["which", "z3"])[1].strip()
    if not z3:
        venv = pathlib.Path("/tmp/spike-z3")
        run([sys.executable, "-m", "venv", str(venv)])
        print(run([str(venv / "bin/pip"), "install", "-q", "z3-solver"])[1])
        z3 = str(venv / "bin/z3")
    print("z3", run([z3, "--version"])[1].strip())
    work = pathlib.Path("/tmp/spike-sail")
    sail = fetch_sail(work)
    target = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")) / "release/examples"
    scripts = OUT / "scripts"
    scripts.mkdir(parents=True, exist_ok=True)
    rows = []
    for path in sorted((ROOT / "spike/models").glob("*.tla")):
        name = path.stem
        row: dict = {"model": name, "tlc": tlc_verdict(tlc(java, jar, name))}
        code, text = run([str(target / "symbolic_input"), str(path), str(path.with_suffix(".cfg"))])
        document = OUT / f"{name}.json"
        document.write_text(text)
        smt = scripts / f"{name}.smt2"
        _, emitted = run([str(target / "spike_lowering"), str(document), str(smt), str(BOUND)])
        document.unlink()
        if code or not smt.exists():
            row["failure"] = (text if code else emitted)[-600:]
        else:
            labels = pathlib.Path(f"{smt}.labels").read_text().split()
            status, output = run([z3, "-smt2", str(smt)])
            direct = [line for line in output.split() if line in ("sat", "unsat", "unknown")]
            if status or "(error" in output:
                row["direct_failure"] = output[:600]
            row.update(checks=len(labels), bytes=smt.stat().st_size, direct=smt_verdict(labels, direct))
            for mode, limit in (("sail", 4_000_000_000), ("sail_default_limits", None)):
                answers, outcome, version = through_sail(sail, name, smt.read_text(), work, limit)
                row[mode] = smt_verdict(labels, answers)
                row[f"{mode}_outcome"] = outcome
                row[f"{mode}_differences"] = (sum(a != b for a, b in zip(direct, answers))
                                              + abs(len(direct) - len(answers)))
                row[f"{mode}_unknown"] = answers.count("unknown")
                row["sail_z3"] = version or row.get("sail_z3")
            if row["sail_default_limits_unknown"]:
                row["limit_probe"] = limit_probe(z3, smt.read_text(), labels)
        print(json.dumps(row), flush=True)
        rows.append(row)
    (OUT / "lowering.json").write_text(json.dumps(rows, indent=1) + "\n")
    good = all(r.get("tlc") == r.get("direct") == r.get("sail")
               and not r.get("sail_differences") for r in rows)
    print(f"models={len(rows)} all_agree={good}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
