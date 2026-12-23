#!/usr/bin/env python3
"""Spike S1 driver: TLC against the BDD and SMT backends, one row per model."""

import glob
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = pathlib.Path(os.environ["FARM_OUT"])
CACHE = pathlib.Path.home() / ".cache/dive"
BOUND = 16


def run(cmd: list[str], cwd: pathlib.Path = ROOT, limit: int = 600) -> tuple[int, str]:
    """Run a command and return its status and combined output."""
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        return 124, "timeout"
    return p.returncode, p.stdout + p.stderr


def tlc(java: str, jar: str, name: str) -> str:
    """The TLC verdict, counts and depth at one worker."""
    code, text = run(
        [java, "-cp", jar, "tlc2.TLC", "-workers", "1", "-metadir", str(OUT / "tlc" / name),
         "-config", f"{name}.cfg", f"{name}.tla"],
        cwd=ROOT / "spike/models",
    )
    (OUT / f"{name}.tlc.log").write_text(text)
    verdict = {0: "ok", 12: "invariant", 11: "deadlock", 75: "error"}.get(code, f"exit{code}")
    counts = re.findall(r"(\d+) states generated, (\d+) distinct", text)
    gen, distinct = counts[-1] if counts else ("?", "?")
    depth = re.search(r"search is (\d+)", text)
    if verdict != "ok":
        trace = re.findall(r"^State (\d+):", text, re.M)
        depth_text = trace[-1] if trace else "?"
    else:
        depth_text = depth.group(1) if depth else "?"
    return f"verdict={verdict} distinct={distinct} generated={gen} depth={depth_text}"


def main() -> int:
    """Check every model and print the table."""
    jars = sorted(glob.glob(str(CACHE / "**/tla2tools*.jar"), recursive=True))
    javas = sorted(glob.glob(str(CACHE / "**/bin/java"), recursive=True))
    print("jars", jars, "java", javas)
    jar = [j for j in jars if "1.7.4" not in j][-1] if len(jars) > 1 else jars[-1]
    java = javas[-1]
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
    target = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")) / "release/examples"
    for path in sorted((ROOT / "spike/models").glob("*.tla")):
        name = path.stem
        print(f"== {name}")
        print("  TLC", tlc(java, jar, name))
        code, text = run([str(target / "symbolic_input"), str(path), str(path.with_suffix(".cfg"))])
        if code:
            print("  EXPORT-FAIL", text[-500:])
            continue
        document = OUT / f"{name}.json"
        document.write_text(text)
        smt = OUT / f"{name}.smt2"
        code, text = run([str(target / "spike_lowering"), str(document), str(smt), str(BOUND)])
        print("  " + text.strip().replace("\n", "\n  "), f"(exit {code})")
        document.unlink()
        if not smt.exists():
            continue
        code, answers = run([z3, "-smt2", str(smt)])
        labels = pathlib.Path(f"{smt}.labels").read_text().split()
        lines = [line for line in answers.split() if line in ("sat", "unsat", "unknown")]
        hit = next(((l, a) for l, a in zip(labels, lines) if a != "unsat"), None)
        if "(error" in answers or len(lines) != len(labels):
            print("  SMT-ERROR", answers[:600], len(lines), len(labels))
        elif hit:
            print(f"  SMT {hit[0]} {hit[1]} (bound {BOUND})")
        else:
            print(f"  SMT holds to bound {BOUND} ({len(lines)} checks)")
        print(f"  script_bytes={smt.stat().st_size}")
        smt.unlink()
        pathlib.Path(f"{smt}.labels").unlink()
    return 0


if __name__ == "__main__":
    sys.exit(main())
