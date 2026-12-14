#!/usr/bin/env python3
"""Record what the pinned TLC reads, for the acceptance fixtures of three crates.

    tlc-dump.py actions   JAR JAVAC JAVA LIBS < models.tsv  > out.jsonl
    tlc-dump.py var-order JAR JAVAC JAVA LIBS < modules.tsv > out.jsonl
    tlc-dump.py models    JAR JAVAC JAVA LIBS [dumptrace] [--timeout S] < models.tsv > out.jsonl
    tlc-dump.py cfg       JAR JAVAC JAVA EXAMPLES TLAPLUS

Each mode compiles one dumper class from the crate's `acceptance/` directory
with `JAVAC --release 17` against `JAR`, so the pinned JRE 17 (`JAVA`, which has
no compiler) can load it. JAVAC must be a JDK 17 or later compiler. Check the
jar's SHA-256 against `conformance/oracles.toml` first.

- `actions` (dive-ir, ActionDump.java): TLC's action split per model.
- `var-order` (dive-ir, VarOrderDump.java): TLC's state-variable order per
  module; a row without a cfg reads it from SANY.
- `models` (dive-model, ModelDump.java): how TLC binds each model, stopped after
  `--timeout` seconds (default `$DUMP_TIMEOUT`, else 120). With `dumptrace`, TLC
  is set up as `-dumpTrace json <file>` sets it up.
- `cfg` (dive-config, CfgDump.java): regenerates dive-config's four oracle
  `.jsonl` files from every `.cfg` under its fixtures and the two checkouts,
  which must be at the pins in `conformance/corpora.toml`.

The TSV modes read rows of `id TAB directory TAB Module.tla [TAB Model.cfg]`
(`crates/dive-ir/acceptance/models.py` writes them) and run one JVM per row, in
the row's directory, as the harness runs TLC. A JVM that fails or is stopped
still yields one line for its row, an `error` record, so the output keeps one
line per row. `LIBS` is the rest of the harness classpath after the jar,
colon-separated. Tests: scripts/test-tlc-dump.py.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import IO, Callable, Sequence

REPO = Path(__file__).resolve().parents[1]
LOCALE = ["-Duser.language=en", "-Duser.country=US", "-Dfile.encoding=UTF-8"]
BATCH = 200

# Per mode: the dumper source, the JVM options before -cp, and its failure record.
MODES = {
    "actions": (REPO / "crates/dive-ir/acceptance/ActionDump.java",
                ["-XX:+UseParallelGC", "-Xmx3g", "-Xss8m", *LOCALE], "the JVM failed"),
    "var-order": (REPO / "crates/dive-ir/acceptance/VarOrderDump.java",
                  ["--add-opens", "java.base/java.util=ALL-UNNAMED", "-Xss8m", *LOCALE], "the JVM failed"),
    "models": (REPO / "crates/dive-model/acceptance/ModelDump.java",
               ["-XX:+UseParallelGC", "-Xmx3g", "-Xss8m", *LOCALE],
               {"code": -1, "class": "jvm", "message": "the JVM failed"}),
}
CFG_SOURCE = REPO / "crates/dive-config/acceptance/CfgDump.java"
CFG_CRATE = REPO / "crates/dive-config"

# A JVM run: (argv, cwd, timeout or None) -> (exit status or None when stopped, stdout bytes).
Java = Callable[[list[str], Path, "float | None"], "tuple[int | None, bytes]"]


def run_java(argv: list[str], cwd: Path, timeout: float | None, quiet: bool = True) -> tuple[int | None, bytes]:
    """Run one JVM with stdin closed (stderr discarded when ``quiet``); None for a stopped run."""
    try:
        done = subprocess.run(argv, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL if quiet else None, timeout=timeout, check=False)
    except subprocess.TimeoutExpired as stopped:
        return None, stopped.stdout or b""
    except OSError:
        return 127, b""
    return done.returncode, done.stdout


def compile_dumper(javac: str, jar: str, source: Path, classes: Path) -> None:
    """Compile ``source`` for the pinned JRE 17 into ``classes``."""
    done = subprocess.run([javac, "--release", "17", "-nowarn", "-cp", jar, "-d", str(classes), str(source)],
                          check=False)
    if done.returncode != 0:
        raise SystemExit(f"tlc-dump: {javac} could not compile {source.name}")


def rows(lines: IO[str]) -> list[list[str]]:
    """TSV rows as bash's ``IFS=$'\\t' read -r id dir module cfg`` splits them (runs of tabs are one break)."""
    out = []
    for line in lines:
        fields = re.split(r"\t+", line.rstrip("\n").strip("\t"), maxsplit=3)
        if fields[0]:
            out.append(fields + [""] * (4 - len(fields)))
    return out


def dump_rows(mode: str, jar: str, java: str, libs: str, classes: Path, work: Path, table: list[list[str]],
              out: IO[bytes], extra: Sequence[str] = (), timeout: float | None = None,
              runner: Java = run_java) -> None:
    """One JVM per row; its stdout, then an error record if it failed or was stopped."""
    _, options, error = MODES[mode]
    main = Path(MODES[mode][0]).stem
    for ident, directory, module, cfg in table:
        argv = [java, *options, f"-Djava.io.tmpdir={work}", "-cp", f"{jar}:{libs}:{classes}", main, ident, module]
        if mode != "var-order" or cfg:
            argv.append(cfg)
        argv.extend(extra)
        status, stdout = runner(argv, Path(directory), timeout)
        out.write(stdout)
        if status != 0:
            out.write(json.dumps({"id": ident, "error": error}, separators=(",", ":")).encode() + b"\n")
        out.flush()


def cfg_files(root: Path) -> list[str]:
    """Every regular ``.cfg`` file under ``root`` (no symlinks), relative, in byte order."""
    found = []
    for directory, _, files in os.walk(root):
        for name in files:
            path = Path(directory) / name
            if name.endswith(".cfg") and path.is_file() and not path.is_symlink():
                found.append(path.relative_to(root).as_posix())
    return sorted(found, key=os.fsencode)


def loud_java(argv: list[str], cwd: Path, timeout: float | None) -> tuple[int | None, bytes]:
    """``run_java`` with the JVM's stderr shown, as for CfgDump."""
    return run_java(argv, cwd, timeout, quiet=False)


def dump_cfg(jar: str, java: str, classes: Path, root: Path, target: Path, runner: Java = loud_java) -> int:
    """Write CfgDump's line for every cfg under ``root`` to ``target``, in batches of 200 files per JVM."""
    files = cfg_files(root)
    with target.open("wb") as out:
        for start in range(0, len(files), BATCH):
            argv = [java, "-Dfile.encoding=UTF-8", "-Duser.language=en", "-Duser.country=US",
                    "-cp", f"{jar}:{classes}", "CfgDump", str(root), *files[start:start + BATCH]]
            status, stdout = runner(argv, root, None)
            out.write(stdout)
            if status != 0:
                raise SystemExit(f"tlc-dump: CfgDump failed with status {status} under {root}")
    count = target.read_bytes().count(b"\n")
    print(f"{target.name}: {count} cfg files", file=sys.stderr)
    return count


def parser() -> argparse.ArgumentParser:
    doc = __doc__ or ""
    top = argparse.ArgumentParser(description=doc, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = top.add_subparsers(dest="mode", required=True)
    for mode in ("actions", "var-order", "models", "cfg"):
        p = sub.add_parser(mode)
        for name in ("jar", "javac", "java"):
            p.add_argument(name)
        if mode == "cfg":
            p.add_argument("examples", type=Path, help="tlaplus/Examples checkout at its pin")
            p.add_argument("tlaplus", type=Path, help="tlaplus/tlaplus checkout at its pin")
        else:
            p.add_argument("libs", help="the rest of the harness classpath, colon-separated")
        if mode == "models":
            p.add_argument("dumptrace", nargs="?", choices=["dumptrace"], help="set TLC up as -dumpTrace json does")
            p.add_argument("--timeout", type=float, default=float(os.environ.get("DUMP_TIMEOUT") or 120),
                           help="seconds per model (default $DUMP_TIMEOUT, else 120)")
    return top


def main(argv: list[str] | None = None) -> int:
    args = parser().parse_args(argv)
    with tempfile.TemporaryDirectory(prefix="tlc-dump-") as tmp:
        work = Path(tmp)
        classes = work / "classes"
        if args.mode == "cfg":
            compile_dumper(args.javac, args.jar, CFG_SOURCE, classes)
            for root, target in ((CFG_CRATE / "tests/fixtures/specs", CFG_CRATE / "tests/fixtures/specs.jsonl"),
                                 (CFG_CRATE / "tests/fixtures/modelconfig",
                                  CFG_CRATE / "tests/fixtures/modelconfig.jsonl"),
                                 (args.examples.resolve(), CFG_CRATE / "tests/corpus/examples.jsonl"),
                                 (args.tlaplus.resolve(), CFG_CRATE / "tests/corpus/tlaplus.jsonl")):
                dump_cfg(args.jar, args.java, classes, root, target)
            return 0
        compile_dumper(args.javac, args.jar, MODES[args.mode][0], classes)
        extra = [args.dumptrace] if args.mode == "models" and args.dumptrace else []
        timeout = args.timeout if args.mode == "models" else None
        dump_rows(args.mode, args.jar, args.java, args.libs, classes, work, rows(sys.stdin), sys.stdout.buffer,
                  extra, timeout)
    return 0


if __name__ == "__main__":
    sys.exit(main())
