#!/usr/bin/env python3
"""Build the 0.3 scoreboard from a symbolic corpus lane run.

The scoreboard is the work queue. It has four parts:

* `rows`: one per construct or configuration form, graded by running every
  strategy on a tiny model of the `scoreboard` corpus against its TLC golden;
* `commands`: one per command or flag, graded by CLI probes against TLC goldens;
* `apalache`: the grades of the queries asked of the pinned Apalache;
* `models`: every real specification (Examples and holdouts), classed in or out
  of scope, with each strategy's outcome and every blocker found for it.

A blocker is the refusal the strategy printed, plus every failing row whose
construct the specification reaches. Admission stops at its first refusal, so
the second kind is what remains after that one is fixed. It is found by reading
the source text and may miss or over-count a use.

A specification with no golden, or one TLC cannot finish, stays in scope and is
marked `ungraded`; it counts as neither answered nor blocked.

A row passes only on `agree`. A model also counts as answered when it differs
from TLC in a registered divergence (`expected`). `symbolic-path` asks about
paths of a bounded length, so its agreement is bounded and verdict-only.

It reads the reports of a symbolic lane run (any split by corpus) and the pinned
corpus checkouts:

    python3 scripts/scoreboard.py DIR/*/*.json --sha SHA --dive target/release/dive

Use a binary built from the measured source. Without `--dive`, commands in the
help remain untested. Only a successful probe earns `agree` for a command.

`--after-property` adds the second blockers of the temporal specifications from
a second run of the same corpora through `dive-without-properties.py`.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter
from collections.abc import Iterable, Sequence
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STRATEGIES = ("symbolic", "symbolic-path", "compiled", "auto")
PASSED = ("agree", "expected")
# A row is one tiny construct: only full agreement passes it.
ROW_PASSED = "agree"
AGREEMENT = {"symbolic-path": "bounded and verdict-only: paths up to the golden's depth or "
             "counterexample length, no state counts"}
# The closed list of reasons a specification is out of scope.
OUT_OF_SCOPE = {
    "reals": "uses the Reals or RealTime module",
    "unbounded-choose": "evaluates a CHOOSE with no bounding set",
    "host-io": "calls IOUtils or IOEnv, frozen through 0.3",
}
KEYWORDS = {
    "SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES",
    "CONSTANT", "CONSTANTS", "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS", "SYMMETRY", "VIEW", "ALIAS", "CHECK_DEADLOCK", "POSTCONDITION",
}
DEFINITION = re.compile(
    r"^(?:LOCAL\s+)?([A-Za-z_]\w*)\s*(?:\([^)]*\)\s*|\[[^\]]*\]\s*)?==", re.M)
# Modules the tools supply: a copy elsewhere in a checkout is not theirs.
STANDARD = {
    "Naturals", "Integers", "Reals", "RealTime", "Sequences", "FiniteSets", "TLC", "TLCExt",
    "Bags", "Randomization", "Json", "Toolbox", "TLAPS", "IOUtils", "Apalache", "Variants",
}
BOUNDARY = re.compile(
    r"^(?:(?:LOCAL\s+)?[A-Za-z_]\w*\s*(?:\([^)]*\)\s*|\[[^\]]*\]\s*)?==|"
    r"(?:VARIABLES?|CONSTANTS?|ASSUME|ASSUMPTION|AXIOM|THEOREM|LEMMA|COROLLARY|PROPOSITION|"
    r"EXTENDS|INSTANCE|RECURSIVE)\b|----|====)", re.M)


def load_lane():
    """The lane script, whose file name is not an identifier."""
    spec = importlib.util.spec_from_file_location("symbolic_lane", ROOT / "scripts/symbolic-lane.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def strip_comments(text: str) -> str:
    """Remove `(* *)` (nested) and `\\*` comments, keeping string literals."""
    out, depth, i, size = [], 0, 0, len(text)
    while i < size:
        pair = text[i:i + 2]
        if pair == "(*":
            depth, i = depth + 1, i + 2
        elif depth and pair == "*)":
            depth, i = depth - 1, i + 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif pair == "\\*":
            end = text.find("\n", i)
            i = size if end < 0 else end
        elif text[i] == '"':
            end = i + 1
            while end < size and text[end] not in '"\n':
                end += 2 if text[end] == "\\" else 1
            out.append(text[i:end + 1])
            i = end + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def units(source: str) -> list[tuple[str | None, str]]:
    """Split a stripped module into `(definition name or None, text)` units."""
    body = re.sub(r"^\s*-{4,}\s*MODULE\s+\w+\s*-{4,}", "", source)
    starts = [m.start() for m in BOUNDARY.finditer(body)] + [len(body)]
    result = []
    for begin, end in zip([0, *starts], starts):
        text = body[begin:end]
        if not text.strip() or re.match(r"(THEOREM|LEMMA|COROLLARY|PROPOSITION)\b", text):
            continue
        match = DEFINITION.match(text)
        result.append((match.group(1) if match else None, text))
    return result


def imports(source: str) -> list[str]:
    """Module names a stripped module extends or instantiates."""
    names = []
    for match in re.finditer(r"\bEXTENDS\s+([\w\s,]+?)(?=\n\s*\n|\n[^\s,]*\s*==|\n[A-Z_]{3,}|\Z|----)", source):
        names += re.findall(r"\w+", match.group(1))
    names += re.findall(r"\bINSTANCE\s+(\w+)", source)
    return names


def closure(root: Path, checkout: Path) -> tuple[list[str], set[str]]:
    """Stripped sources of the module at `root` and its local imports, and the
    names of the imports that have no file in the checkout (standard modules)."""
    index: dict[str, Path] = {}
    for path in sorted(checkout.rglob("*.tla")):
        index.setdefault(path.stem, path)
    sources, external, seen, todo = [], set(), set(), [root]
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        source = strip_comments(path.read_text(encoding="utf-8", errors="replace"))
        sources.append(source)
        for name in imports(source):
            local = path.with_name(f"{name}.tla")
            found = local if local.is_file() else None if name in STANDARD else index.get(name)
            if found is None:
                external.add(name)
            else:
                todo.append(found)
    return sources, external


def cfg_tokens(cfg: str) -> list[str]:
    return re.findall(r'"[^"]*"|<-|=|\{|\}|,|[\w!]+', strip_comments(cfg))


def cfg_names(cfg: str, keyword: str) -> list[str]:
    """Names listed under `keyword` or its plural."""
    wanted = {keyword, keyword + "S", keyword.replace("PROPERTY", "PROPERTIES")}
    names, active = [], False
    for token in cfg_tokens(cfg):
        if token in KEYWORDS:
            active = token in wanted
        elif active and re.fullmatch(r"[\w!]+", token):
            names.append(token)
    return names


def reachable(sources: Sequence[str], cfg: str) -> str:
    """Text of the definitions and assumptions the configuration reaches."""
    definitions: dict[str, list[str]] = {}
    roots_text = [cfg]
    for source in sources:
        for name, text in units(source):
            if name:
                definitions.setdefault(name, []).append(text)
            elif re.match(r"\s*(ASSUME|ASSUMPTION|AXIOM|INSTANCE|RECURSIVE)\b", text):
                roots_text.append(text)
    used: list[str] = []
    seen: set[str] = set()
    todo = [w for text in roots_text for w in re.findall(r"\w+", text)]
    while todo:
        name = todo.pop()
        if name in seen or name not in definitions:
            continue
        seen.add(name)
        for text in definitions[name]:
            used.append(text)
            todo += re.findall(r"[A-Za-z_]\w*", text)
    if not used:
        used = list(sources)
    return "\n".join(used + roots_text[1:])


def cfg_features(cfg: str, text: str, sources: Sequence[str]) -> set[str]:
    """Rows a specification needs because of its configuration."""
    found = set()
    tokens = cfg_tokens(cfg)
    words = set(tokens)
    for keyword, row in (("SYMMETRY", "symmetry"), ("VIEW", "view"), ("ALIAS", "alias"),
                         ("CONSTRAINT", "constraint"), ("ACTION_CONSTRAINT", "action-constraint"),
                         ("SPECIFICATION", "specification")):
        if cfg_names(cfg, keyword):
            found.add(row)
    if cfg_names(cfg, "SPECIFICATION") and re.search(r"\b[WS]F_", text):
        found.add("fairness-safety")
    properties = cfg_names(cfg, "PROPERTY")
    if properties:
        defined = {n: t for s in sources for n, t in units(s) if n}
        for name in properties:
            body = defined.get(name, "")
            if re.search(r"\[\]\s*\[(?!\])", body):
                found.add("action-property")
            elif not re.search(r"<>|~>|\b[WS]F_", body):
                found.add("property-invariant")
        if not found & {"action-property", "property-invariant"} or re.search(r"<>|~>", text):
            found.add("liveness-violated")
    invariants = cfg_names(cfg, "INVARIANT")
    if not invariants:
        found.add("no-invariant")
    if not any(re.search(r"(?i)type", name) for name in invariants):
        found.add("no-type-invariant")
    constants = set(cfg_names(cfg, "CONSTANT"))
    for i, token in enumerate(tokens[:-1]):
        if token != "<-":
            continue
        name = tokens[i - 1]
        operator = any(re.search(rf"^(?:LOCAL\s+)?{re.escape(name)}\s*(\([^)]*\))?\s*==", s, re.M)
                       for s in sources)
        found.add("operator-override" if operator else "constant-substitution")
    if "{" in words and constants:
        members = re.findall(r"=\s*\{([^}]*)\}", strip_comments(cfg))
        atoms = [a for group in members for a in re.findall(r"\b[A-Za-z]\w*\b", group)]
        if atoms:
            typed = any(re.match(r"[A-Za-z]_\w+$", a) for a in atoms)
            found.add("typed-model-values" if typed else "model-values")
    return found


def unbounded_choose(text: str, cfg: str) -> bool:
    """Whether a reached definition the configuration does not replace has a
    `CHOOSE x : P`."""
    replaced = set(re.findall(r"(\w+)\s*(?:=|<-)", strip_comments(cfg)))
    for name, body in units(text):
        if name not in replaced and re.search(r"\bCHOOSE\s+(?:\w+|<<[^>]*>>)\s*:", body):
            return True
    return False


def scope(external: set[str], text: str, cfg: str, verdict: str = "") -> str:
    """`in`, or a reason of the closed list. `unbounded-choose` means TLC cannot
    evaluate the `CHOOSE`: its `verdict` is an evaluation error and the model
    reaches one. Goldens keep no message text, so that is the test."""
    if external & {"Reals", "RealTime"}:
        return "reals"
    if re.search(r"\b(IOEnv|IOExec)\w*", text):
        return "host-io"
    if verdict == "evaluation-error" and unbounded_choose(text, cfg):
        return "unbounded-choose"
    return "in"


TYPE_DEFINITION = re.compile(r"(?i)type_?(ok|invariant|inv)?$|^type")
# Rows that matter only when the configuration asks for a property.
TEMPORAL = {"liveness-violated", "liveness-wf", "liveness-sf", "leads-to", "always-eventually"}


def constructs(rows: Iterable[dict], text: str) -> set[str]:
    """Rows whose construct the text uses."""
    typeless = "\n".join(body for name, body in units(text)
                         if not (name and TYPE_DEFINITION.search(name)))
    return {row["id"] for row in rows
            if re.search(row["detect"], typeless if row.get("outside_types") else text)}


def status(model: dict, lane) -> str:
    """A strategy's outcome on one report model."""
    outcome = model["outcome"]
    if outcome in ("agree", "expected-divergence"):
        core = lane.answered_by(model) == "core fallback"
        if core:
            return "core-fallback"
        return "agree" if outcome == "agree" else "expected"
    if outcome == "unsupported":
        return "refused: " + lane.reason_class(model.get("detail") or "")
    return outcome


def command_status(command: dict, help_text: str) -> str:
    """Whether the pinned help offers a command row's feature.

    `manyan` rows ask for TLC's command line, which Core answers. Every other row
    asks for a symbolic feature, so a flag that only Core or a trace tool takes
    does not count: on `check` it must be listed with the finite strategies (or
    be `shared`, taken by both), and elsewhere it must name `symbolic`."""
    if "out" in command:
        return "out: " + command["out"]
    blocks = re.split(r"^=== dive (.*?) --help ===$", help_text, flags=re.M)
    by_name = dict(zip(blocks[1::2], blocks[2::2]))
    flag = command.get("flag", "")
    text = by_name.get(command["subcommand"], "")
    if command["source"] != "manyan" and not command.get("shared"):
        if command["subcommand"] == "check":
            _, start, rest = text.partition("Finite strategies:")
            text, end, _ = rest.partition("Core options:")
            if not (start and end):
                raise ValueError("`dive check --help` no longer separates the finite strategies")
        elif "symbolic" not in flag:
            text = ""
    return "present" if flag and flag in text else "missing"


def command_probes(dive: Path, golden: Path) -> dict[str, str]:
    """Exercise commands against pinned TLC examples, including negative controls."""
    corpus = ROOT / "conformance/corpus/scoreboard/specifications"

    def reference(name):
        path = golden / f"scoreboard/specifications/{name}/{name}.cfg.json"
        return json.loads(path.read_text(encoding="utf-8"))["result"]

    def run(name, *args, command="check"):
        stem = corpus / name / name
        try:
            result = subprocess.run(
                [dive, command, stem.with_suffix(".tla"), "--config", stem.with_suffix(".cfg"),
                 "--output", "json", *args], capture_output=True, timeout=30, check=False)
            row = json.loads(result.stdout)
            if isinstance(row, dict):
                return result.returncode, row
        except (subprocess.TimeoutExpired, UnicodeDecodeError, json.JSONDecodeError):
            pass
        return None, {}

    violation = reference("Arithmetic")
    deadlock = reference("Deadlock")
    depth = violation["trace"]["length"]
    name = violation["violated_property"]
    if violation["verdict"] != "safety-violation" or depth < 2 or not name or deadlock["verdict"] != "deadlock":
        raise ValueError("scoreboard command controls changed, check Arithmetic and Deadlock")

    def path(bound):
        return run("Arithmetic", "--strategy", "symbolic-path", "--path-bound", str(bound))

    def violates(code, row, field, expected):
        ending = row.get("ending")
        return (code == violation["exit_code"] and row.get("verdict") == "invariant-violation"
                and row.get(field) == expected and row.get("trace_validated") is True
                and isinstance(ending, dict) and ending.get("kind") == "invariant"
                and ending.get("name") == name)

    # Before the first failing step and at it. A checker ignoring the bound
    # would give the same answer twice.
    before, safe = path(depth - 2)
    at, bad = path(depth - 1)
    completed = safe.get("completed_bounds")
    bounded = (before == 0 and safe.get("verdict") == "bounded-safe"
               and safe.get("model_proved") is False
               and safe.get("strategy") == bad.get("strategy") == "symbolic-path"
               and isinstance(completed, list) and len(completed) == 1 and isinstance(completed[0], dict)
               and completed[0].get("path_bound") == depth - 2
               and completed[0].get("bad_prefix") == "unsat"
               and violates(at, bad, "path_depth", depth - 1))

    symbolic = ("--strategy", "symbolic")
    with tempfile.TemporaryDirectory() as folder:
        trace = Path(folder) / "word.json"
        code, row = run("Arithmetic", *symbolic, "--trace", trace)
        report = (row.get("format") == "dive-symbolic-report-v1"
                  and violates(code, row, "depth", depth))
        replay = False
        if report and trace.is_file() and row.get("trace_file") == str(trace):
            status, checked = run("Arithmetic", "--trace", trace, command="validate-trace")
            replay = status == 0 and checked.get("result") == "valid"

    enabled, found = run("Deadlock", *symbolic)
    disabled, clear = run("Deadlock", *symbolic, "-deadlock")
    counts = deadlock["counts"]
    switch = (enabled == deadlock["exit_code"] and found.get("verdict") == "deadlock"
              and found.get("trace_validated") is True and found.get("depth") == counts["depth"]
              and disabled == 0 and clear.get("verdict") == "success"
              and clear.get("format") == "dive-symbolic-report-v1"
              and clear.get("distinct") == counts["distinct_states"]
              and clear.get("generated") == counts["states_generated"]
              and clear.get("depth") == counts["depth"])
    return {key: "agree" if passed else "failed" for key, passed in (
        ("bounded", bounded), ("json-report", report), ("replay-trace", replay), ("no-deadlock", switch))}


def command_grades(availability: dict[str, str], probes: dict[str, str]) -> dict[str, str]:
    """Help establishes availability only. A command must pass its own probe."""
    return {key: probes.get(key, "untested") if status == "present" else status
            for key, status in availability.items()}


def ungraded(model: dict, lane) -> bool:
    """Whether the oracle gives nothing to grade this model against."""
    return not lane.graded(model)


def queue(models: Sequence[dict], strategy: str) -> dict[str, list]:
    """The in-scope models a strategy does not answer, by what stands in front
    of them: each failing row (with the number for which it is the only failing
    row) and, separately, each refusal the strategy printed."""
    blocked, sole, first = Counter(), Counter(), Counter()
    for model in models:
        if model["scope"] != "in" or model[strategy] in (*PASSED, "ungraded"):
            continue
        refusal, *found = model["blockers"].get(strategy, [None])
        first[refusal] += 1
        blocked.update(found)
        if len(found) == 1:
            sole.update(found)

    def ranked(counts):
        return sorted(counts, key=lambda key: (-counts[key], key))

    return {"rows": [[row, blocked[row], sole[row]] for row in ranked(blocked)],
            "refusals": [[text, first[text]] for text in ranked(first)]}


def blockers(outcome: str, needed: set[str], rows: dict[str, dict], strategy: str) -> list[str]:
    """Every blocker of one unanswered model: what the strategy printed, if it
    was graded, then the failing rows."""
    if outcome in PASSED:
        return []
    found = [] if outcome == "ungraded" else [outcome.removeprefix("refused: ")]
    found += sorted(r for r in needed if rows[r][strategy] != ROW_PASSED)
    return found


def build(reports: dict[str, dict], table: dict, checkouts: dict[str, Path], goldens: Path,
          help_text: str, sha: str, lane) -> dict:
    """The scoreboard record from one report per strategy."""
    outcomes = {s: {(m["corpus"], m["model"]): m for m in r["models"]} for s, r in reports.items()}
    rows = {}
    for row in table["row"]:
        key = ("scoreboard", row["probe"])
        rows[row["id"]] = {s: status(outcomes[s][key], lane) if key in outcomes[s] else "not run"
                           for s in STRATEGIES}
    models = []
    real = sorted(k for k in outcomes["auto"] if k[0] == "examples" or k[0].startswith("holdout-"))
    for corpus, name in real:
        graded = not ungraded(outcomes["auto"][corpus, name], lane)
        verdict = outcomes["auto"][corpus, name].get("golden_verdict") or ""
        checkout = checkouts[corpus]
        module = outcomes["auto"][corpus, name]["module"]
        cfg_path = checkout / name
        cfg = cfg_path.read_text(encoding="utf-8", errors="replace") if cfg_path.is_file() else ""
        sources, external = closure(checkout / module, checkout)
        text = reachable(sources, cfg)
        needed = constructs(table["row"], text) | cfg_features(cfg, text, sources)
        needed &= set(rows)
        if not cfg_names(cfg, "PROPERTY"):
            needed -= TEMPORAL
        entry = {"model": f"{corpus}/{name}", "scope": scope(external, text, cfg, verdict),
                 "temporal": bool(cfg_names(cfg, "PROPERTY")), "blockers": {}}
        for strategy in STRATEGIES:
            model = outcomes[strategy][corpus, name]
            entry[strategy] = status(model, lane) if graded else "ungraded"
            found = blockers(entry[strategy], needed, rows, strategy)
            if found:
                entry["blockers"][strategy] = found
        models.append(entry)
    in_scope = [m for m in models if m["scope"] == "in"]
    return {
        "schema": 1,
        "head": sha,
        "summary": {
            "real_models": len(models),
            "in_scope": len(in_scope),
            "in_scope_ungraded": sum(m["auto"] == "ungraded" for m in in_scope),
            "out_of_scope": dict(Counter(m["scope"] for m in models if m["scope"] != "in")),
            "answered": {s: sum(m[s] in PASSED for m in in_scope) for s in STRATEGIES},
            "rows": len(rows),
            "rows_passing": {s: sum(r[s] == ROW_PASSED for r in rows.values()) for s in STRATEGIES},
        },
        "out_of_scope_reasons": OUT_OF_SCOPE,
        "agreement_is": AGREEMENT,
        "queue": {s: queue(models, s) for s in STRATEGIES},
        "rows": rows,
        "commands": {c["id"]: command_status(c, help_text) for c in table["command"]},
        "models": models,
    }


def encode(record: dict) -> str:
    """Compact JSON with one line per row, model and queue entry. Blocker and
    outcome texts are stored once in `texts` and referred to by index."""
    texts: list[str] = []
    index: dict[str, int] = {}

    def ref(text: str) -> int:
        if text not in index:
            index[text] = len(texts)
            texts.append(text)
        return index[text]

    def one(value) -> str:
        return json.dumps(value, separators=(",", ":"), sort_keys=True)

    models = [{"m": m["model"], "scope": m["scope"], "outcome": [ref(m[s]) for s in STRATEGIES],
               "blockers": [[ref(b) for b in m["blockers"].get(s, [])] for s in STRATEGIES]}
              for m in record["models"]]
    queues = {s: {"rows": q["rows"], "refusals": [[ref(t), n] for t, n in q["refusals"]]}
              for s, q in record["queue"].items()}
    rows = {name: [ref(v[s]) for s in STRATEGIES] for name, v in record["rows"].items()}
    head = {k: record[k] for k in ("schema", "head", "summary", "out_of_scope_reasons", "agreement_is", "commands")}
    for optional in ("apalache", "after_property"):
        if optional in record:
            head[optional] = record[optional]
    head["strategies"] = list(STRATEGIES)
    head["queue_columns"] = {"rows": ["row", "models", "only_failing_row_of"],
                             "refusals": ["text", "models"]}
    parts = [f"{one(k)}:{one(v)}" for k, v in head.items()]
    parts.append('"rows":{\n' + ",\n".join(f"{one(k)}:{one(v)}" for k, v in rows.items()) + "\n}")
    parts.append('"queue":{\n' + ",\n".join(f"{one(k)}:{one(v)}" for k, v in queues.items()) + "\n}")
    parts.append('"models":[\n' + ",\n".join(one(m) for m in models) + "\n]")
    parts.append('"texts":[\n' + ",\n".join(one(t) for t in texts) + "\n]")
    return "{\n" + ",\n".join(parts) + "\n}\n"


def after_property(record: dict, reports: Sequence[dict], sha: str, lane) -> dict:
    """What each strategy refuses in the in-scope temporal specifications once
    their properties are removed (`dive-without-properties.py`)."""
    temporal = {m["model"] for m in record["models"] if m["scope"] == "in" and m["temporal"]}
    result: dict = {"head": sha, "temporal_models": len(temporal), "strategies": {}}
    for report in lane.merge(reports):
        refusals, other = Counter(), Counter()
        for model in report["models"]:
            if f"{model['corpus']}/{model['model']}" not in temporal or not lane.graded(model):
                continue
            if model["outcome"] == "unsupported":
                refusals[lane.reason_class(model.get("detail") or "")] += 1
            else:
                other["timeout" if model["outcome"] == "timeout" else "admitted"] += 1
        result["strategies"][report["implementation"].removeprefix("dive:")] = {
            **dict(sorted(other.items())),
            "refusals": sorted(([k, n] for k, n in refusals.items()), key=lambda i: (-i[1], i[0])),
        }
    return result


def apalache_totals(tally: dict) -> dict:
    """Grades per strategy of an `apalache compare` tally."""
    return {"oracle": tally["oracle"], "queries": tally["queries"], "totals": tally["totals"]}


def checkout_dirs(root: Path, cache: Path) -> dict[str, Path]:
    config = tomllib.loads((root / "conformance/corpora.toml").read_text(encoding="utf-8"))
    return {c["id"]: root / c["path"] if "path" in c else cache / "git" / c["id"] / c["commit"]
            for c in config["corpus"] if "path" in c or "commit" in c}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("reports", type=Path, nargs="+", help="the lane run's report files")
    parser.add_argument("--sha", required=True, help="commit the lane measured")
    parser.add_argument("--dive", type=Path, help="binary built from --sha for command probes")
    parser.add_argument("--oracle", default="tlc-2026.10.06.014338")
    parser.add_argument("--cache", type=Path, default=Path(
        os.environ.get("DIVE_CACHE_DIR") or Path.home() / ".cache/dive"))
    parser.add_argument("--apalache", type=Path,
                        default=ROOT / "conformance/studies/apalache-lane.json",
                        help="an `apalache compare` tally")
    parser.add_argument("--after-property", type=Path, nargs="+",
                        help="reports of a run through dive-without-properties.py")
    parser.add_argument("--out", type=Path, default=ROOT / "conformance/studies/scoreboard.json")
    args = parser.parse_args(argv)
    lane = load_lane()
    parts = [json.loads(p.read_text(encoding="utf-8")) for p in args.reports]
    reports = {r["implementation"].removeprefix("dive:"): r for r in lane.merge(
        r for r in parts if str(r.get("implementation", "")).startswith("dive:"))}
    if missing := [name for name in STRATEGIES if name not in reports]:
        print(f"no report for {', '.join(missing)}", file=sys.stderr)
        return 2
    record = build(
        reports,
        tomllib.loads((ROOT / "conformance/scoreboard/rows.toml").read_text(encoding="utf-8")),
        checkout_dirs(ROOT, args.cache),
        ROOT / "conformance/golden" / args.oracle,
        (ROOT / "crates/dive-cli/tests/golden/command-help.txt").read_text(encoding="utf-8"),
        args.sha, lane)
    probes = command_probes(args.dive.resolve(), ROOT / "conformance/golden" / args.oracle) if args.dive else {}
    record["commands"] = command_grades(record["commands"], probes)
    record["summary"]["commands_passing"] = sum(v == "agree" for v in record["commands"].values())
    record["apalache"] = apalache_totals(json.loads(args.apalache.read_text(encoding="utf-8")))
    if args.after_property:
        record["after_property"] = after_property(record, [
            json.loads(p.read_text(encoding="utf-8")) for p in args.after_property], args.sha, lane)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(encode(record), encoding="utf-8")
    print(json.dumps(record["summary"], indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
