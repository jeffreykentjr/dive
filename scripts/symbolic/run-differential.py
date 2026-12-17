#!/usr/bin/env python3
"""Run the native symbolic regression drivers in an isolated Python 3.11 environment."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import tomllib
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


class Driver(NamedTuple):
    name: str
    tier: str
    entry: str
    args: tuple[str, ...]
    env: tuple[tuple[str, str], ...] = ()


DRIVERS = (
    Driver("check_source", "slow", "worker", (
        "{here}/check_source.py", "{examples}/KeyValueStore", "--dive", "{dive}", "--exporter",
        "{exporter}",
    )),
    Driver("check_occupancy", "fast", "worker", (
        "{here}/check_occupancy.py", "{examples}/transaction_commit", "--dive", "{dive}",
        "--exporter", "{exporter}",
    )),
    Driver("check_occupancy_installed", "fast", "cli", (
        "{here}/check_occupancy.py", "{examples}/transaction_commit", "--installed", "--dive",
        "{installed}",
    )),
    Driver("check_transaction_commit", "fast", "worker", (
        "{here}/check_transaction_commit.py", "{examples}/transaction_commit", "--dive", "{dive}",
        "--exporter", "{exporter}",
    )),
    Driver("check_property_proof", "fast", "worker", (
        "{here}/check_property_proof.py", "{recomp}/lockserv/20/lockserv.tla",
        "{recomp}/two_phase_counter/9/TwoPhaseCounter.tla", "--dive", "{dive}", "--exporter",
        "{exporter}",
    )),
    Driver("test_auto", "fast", "cli", (
        "{here}/test_auto.py", "{installed}",
    )),
    Driver("test_bounded_path", "fast", "worker", (
        "{here}/test_bounded_path.py", "--dive", "{dive}", "--exporter", "{exporter}",
    )),
    Driver("test_core_agreement", "fast", "worker", (
        "{here}/test_core_agreement.py", "--dive", "{dive}", "--exporter", "{exporter}",
    )),
    Driver("test_action_quantifiers", "fast", "worker", (
        "{here}/test_action_quantifiers.py", "--dive", "{dive}", "--exporter", "{exporter}",
    )),
    Driver("test_partial_operators", "fast", "worker", (
        "{here}/test_partial_operators.py", "--dive", "{dive}", "--exporter", "{exporter}",
    )),
    Driver("test_compiled", "fast", "cli", (
        "{here}/test_compiled.py", "{installed}", "--native",
    )),
    Driver("test_hash_order", "fast", "worker", (
        "{here}/test_hash_order.py", "--dive", "{dive}", "--exporter", "{exporter}",
    )),
    Driver("test_finite_certificate", "fast", "cli", (
        "{here}/test_finite_certificate.py", "{installed}",
    )),
    Driver("test_inferred_layout", "fast", "cli", (
        "{here}/test_inferred_layout.py", "{installed}", "--toy-mutex",
        "{recomp}/toy_mutex/2/ToyMutex.tla",
    )),
    Driver("test_learning_switch", "fast", "cli", (
        "{here}/test_learning_switch.py", "{installed}", "{recomp}/learning_switch_trans/3",
    )),
    Driver("test_learning_switch_i4", "slow", "cli", (
        "{here}/test_learning_switch.py", "{installed}", "{recomp}/learning_switch_i4/4-3", "--i4",
    )),
    Driver("test_named_induction", "fast", "worker", (
        "{here}/test_named_induction.py", "--exporter", "{exporter}", "--checker",
        "{named_induction}",
    )),
    Driver("test_property_relations", "fast", "cli", (
        "{here}/test_property_relations.py", "{installed}", "--client-server",
        "{recomp}/client_server_ae/2-4-2/client_server_ae.tla", "--lockserver",
        "{recomp}/lockserver/2-2/lockserver.tla",
    )),
    Driver("test_checked_orbit", "slow", "cli", (
        "{repo}/scripts/perf/scale/test_checked_orbit.py",
    ), (("DIVE_ORBIT_BIN", "{installed}"),)),
    Driver("test_certified_orbit", "slow", "cli", (
        "{repo}/scripts/perf/scale/test_certified_orbit.py",
    ), (
        ("DIVE_ORBIT_BIN", "{installed}"),
        ("DIVE_ORBIT_GRAPH", "{orbit_graph}"),
        ("DIVE_ORBIT_EXPORTER", "{exporter}"),
    )),
    Driver("test_whole_value_predicate", "fast", "cli", (
        "{here}/test_whole_value_predicate.py", "{installed}", "--native",
    )),
    Driver("test_installed", "fast", "cli", (
        "-I", "{here}/installed-smoke.py", "{installed}",
    )),
    Driver("check_source_large", "slow", "worker", (
        "{here}/check_source.py", "{examples}/KeyValueStore", "--large", "--growth", "--dive",
        "{dive}", "--exporter", "{exporter}",
    )),
)

# Measure each driver's children in a fresh process so the peak is per test.
MEASURE = """
import pathlib, resource, subprocess, sys, time
start = time.monotonic()
status = subprocess.run(sys.argv[2:], stdin=subprocess.DEVNULL).returncode
peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
pathlib.Path(sys.argv[1]).write_text(f'{time.monotonic() - start:.2f} {peak}\\n')
sys.exit(1 if status else 0)
"""
SUMMARY_FORMAT = "{:<28} {:<6} {:<8} {:>8} {:>9}"


def arguments() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tier", default="fast", metavar="{fast,slow,all}")
    parser.add_argument("--impl", default="native", help="compatibility option accepting native")
    parser.add_argument("--dive", type=Path, help="dive binary")
    parser.add_argument("--exporter", type=Path, help="symbolic_input example binary")
    parser.add_argument("--rust-checker", help="checker command and arguments for worker drivers")
    parser.add_argument("--install", type=Path, help="directory containing the installed dive")
    parser.add_argument("--python", type=Path, help="interpreter used to create the venv")
    parser.add_argument("--logs", type=Path, help="directory for per-driver logs")
    parser.add_argument("--list", action="store_true", help="print the selected tests and exit")
    parser.add_argument("names", nargs="*", metavar="TEST")
    return parser


def select_drivers(parser: argparse.ArgumentParser, args: argparse.Namespace) -> list[Driver]:
    if args.impl != "native":
        parser.error(f"unknown implementation: {args.impl} (only native remains)")
    if args.tier not in ("fast", "slow", "all"):
        parser.error(f"unknown tier: {args.tier}")
    names = {driver.name for driver in DRIVERS}
    for name in args.names:
        if name not in names:
            parser.error(f"no regression named {name}")
    if args.names:
        return [driver for driver in DRIVERS if driver.name in args.names]
    return [driver for driver in DRIVERS if args.tier in ("all", driver.tier)]


def require_binary(path: Path, build: str) -> None:
    if not path.is_file() or not os.access(path, os.X_OK):
        raise ValueError(f"missing {path} ({build})")


def run_drivers(
    drivers: list[Driver], args: argparse.Namespace, target: Path, temporary: Path,
) -> int:
    release = target / "release"
    dive = args.dive.resolve() if args.dive else release / "dive"
    exporter = args.exporter.resolve() if args.exporter else release / "examples/symbolic_input"
    names = {driver.name for driver in drivers}
    require_binary(dive, "cargo build --release --locked -p dive-cli --bin dive")
    require_binary(exporter, "cargo build --release --locked -p dive-api --example symbolic_input")
    named_induction = exporter.with_name("named_induction")
    if "test_named_induction" in names:
        require_binary(named_induction, "cargo build --release --locked -p dive-api --example named_induction")
    orbit_graph = exporter.with_name("orbit_graph")
    if "test_certified_orbit" in names:
        for binary in (orbit_graph, exporter.with_name("orbit_proof")):
            require_binary(binary, "cargo build --release --locked -p dive-api --example orbit_graph --example orbit_proof")

    env = os.environ.copy()
    for key in ("PYTHONPATH", "PYTHONHOME", "PYTHONUSERBASE", "PYTHONOPTIMIZE"):
        env.pop(key, None)
    env["PYTHONNOUSERSITE"] = "1"
    venv = temporary / "python"
    python = args.python.absolute() if args.python else "python3.11"
    subprocess.run([python, "-I", "-m", "venv", "--without-pip", venv], env=env, check=True)
    py = venv / "bin/python"
    checked = subprocess.run(
        [py, "-c", "import sys; sys.exit(sys.version_info[:2] != (3, 11))"], env=env, check=False,
    )
    if checked.returncode != 0:
        raise ValueError("the regression drivers require Python 3.11")

    pins = tomllib.loads((ROOT / "conformance/corpora.toml").read_text())["corpus"]
    pin = next(item["commit"] for item in pins if item["id"] == "examples")
    cache = Path(env.get("DIVE_CACHE_DIR") or Path.home() / ".cache/dive")
    examples = cache / "git/examples" / pin / "specifications"
    if not (examples / "KeyValueStore").is_dir():
        raise ValueError("missing the pinned Examples corpus (dive-conformance corpus fetch --corpus examples)")
    recomp = subprocess.check_output(["python3", "-I", HERE / "fetch-recomp-inputs.py"], env=env, text=True).strip()

    worker = release / "examples/symbolic_worker"
    if not args.rust_checker and any(driver.entry == "worker" for driver in drivers):
        require_binary(worker, "cargo build --release --locked -p dive-api --example symbolic_worker")
    env["DIVE_SYMBOLIC_CHECKER"] = args.rust_checker or shlex.quote(str(worker))
    installed = args.install.resolve() / "dive" if args.install else dive
    require_binary(installed, "use --install with a release installation")
    logs = args.logs.resolve() if args.logs else target / "symbolic-differential"
    logs.mkdir(parents=True, exist_ok=True)
    paths = {
        "here": HERE, "repo": ROOT, "dive": dive, "installed": installed,
        "exporter": exporter, "named_induction": named_induction, "orbit_graph": orbit_graph,
        "examples": examples, "recomp": recomp,
    }
    summary = [SUMMARY_FORMAT.format("TEST", "ENTRY", "RESULT", "SECONDS", "PEAK_MIB")]
    print(summary[0], flush=True)
    failed = False
    measurement = temporary / "time"
    for driver in drivers:
        log = logs / f"{driver.name}.log"
        command = [py, "-c", MEASURE, measurement, py, *(arg.format_map(paths) for arg in driver.args)]
        environment = {**env, **{key: value.format_map(paths) for key, value in driver.env}}
        measurement.unlink(missing_ok=True)
        with log.open("wb") as output:
            result = subprocess.run(
                command, cwd=ROOT, env=environment, stdout=output, stderr=subprocess.STDOUT, check=False,
            )
        status = "FAIL" if result.returncode else "pass"
        seconds, peak = measurement.read_text().split() if measurement.is_file() else ("-", "-")
        summary.append(SUMMARY_FORMAT.format(driver.name, driver.entry, status, seconds, peak))
        print(summary[-1], flush=True)
        if result.returncode:
            failed = True
            print(f"--- {driver.name} failed; last lines of {log}", file=sys.stderr)
            print("\n".join(log.read_text(errors="replace").splitlines()[-30:]), file=sys.stderr)
    if env.get("GITHUB_STEP_SUMMARY"):
        with Path(env["GITHUB_STEP_SUMMARY"]).open("a") as output:
            output.write("```\n" + "\n".join(summary) + "\n```\n")
    return int(failed)


def main() -> int:
    parser = arguments()
    args = parser.parse_intermixed_args()
    drivers = select_drivers(parser, args)
    if args.list:
        print(f"{'TEST':<28} {'TIER':<5} ENTRY")
        for driver in drivers:
            print(f"{driver.name:<28} {driver.tier:<5} {driver.entry}")
        return 0
    target = ROOT / (os.environ.get("CARGO_TARGET_DIR") or "target")
    try:
        with tempfile.TemporaryDirectory(prefix="dive-symbolic-regression-") as directory:
            return run_drivers(drivers, args, target, Path(directory))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
