"""Shared helpers for the Y2 scale ladder: record paths, flattened reports and count comparison.

A path names a value inside a committed record: dotted keys and list steps, for
example `rows[2]`, `cells.symbolic-1` or `variants[0=local-1][1].full`. A step
`[k=v,...]` selects the one list element whose fields (or positions, for a
numeric k) have those values.
"""
import json
import os
import re

RELEASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(RELEASE, "y2-manifest.json")
COUNTS = ("distinct", "generated", "depth")


def load_manifest(path=None):
    with open(path or MANIFEST) as f:
        return json.load(f)


def process_baseline(row):
    """Only elapsed time for a whole process can stand beside the runner's wall time."""
    timing = row.get("python_baseline")
    if timing and timing["wall_key"] in ("wall_s", "wall_seconds"):
        return timing
    return None


def _steps(path):
    for part in re.findall(r"\[[^\]]*\]|[^.\[\]]+", path):
        yield part


def resolve(obj, path):
    for step in _steps(path):
        if step.startswith("["):
            inner = step[1:-1]
            if "=" in inner:
                want = dict(kv.split("=", 1) for kv in inner.split(","))
                found = [e for e in obj if all(str(_field(e, k)) == v for k, v in want.items())]
                if len(found) != 1:
                    raise KeyError(f"{path}: {step} selects {len(found)} elements")
                obj = found[0]
            else:
                obj = obj[int(inner)]
        else:
            obj = obj[step]
    return obj


def _field(element, key):
    if isinstance(element, (list, tuple)) and key.isdigit():
        return element[int(key)] if int(key) < len(element) else None
    return element.get(key) if isinstance(element, dict) else None


def flatten(obj, prefix=""):
    """Dotted keys for every scalar in a report; a list's elements are keyed by position."""
    out = {}
    items = obj.items() if isinstance(obj, dict) else enumerate(obj) if isinstance(obj, list) else None
    if items is None:
        return {prefix[:-1]: obj}
    for k, v in items:
        if isinstance(v, (dict, list)):
            out.update(flatten(v, f"{prefix}{k}."))
        else:
            out[f"{prefix}{k}"] = v
    return out


def same(actual, expected):
    """Exact agreement. Integers compare as integers whatever their JSON spelling (number or decimal string)."""
    if isinstance(expected, bool) or isinstance(actual, bool):
        return actual is expected
    if isinstance(expected, (int, str)) and isinstance(actual, (int, str)):
        try:
            return int(actual) == int(expected)
        except (TypeError, ValueError):
            return str(actual) == str(expected)
    return actual == expected


def report_view(report):
    """A flattened report, with the `_decimal` spellings of large counts folded into the plain keys."""
    flat = flatten(report)
    for k in list(flat):
        if k.endswith("_decimal"):
            flat.setdefault(k[: -len("_decimal")], flat[k])
    return flat


def compare(expect, report):
    """The expected keys whose value differs from the report's: [(key, expected, actual)]."""
    flat = report_view(report)
    diff = [(k, v, flat.get(k)) for k, v in expect.items() if not same(flat.get(k), v)]
    if expect.get("proof") == "inductive-safety" and isinstance(report, dict):
        # This proves the configured invariants. It cannot provide a graph or a word.
        for key in ("initial", *COUNTS, "trace", "trace_validated", "trace_file"):
            if key in report or key in flat:
                diff.append((key, "absent", "present"))
        if report.get("failed_obligation") is not None:
            diff.append(("failed_obligation", None, report["failed_obligation"]))
        if "invariants.0" in expect:
            for key, value in flat.items():
                if key.startswith("invariants.") and key not in expect:
                    diff.append((key, "absent", value))
    return diff


def parse_output(text, mode=None):
    """The JSON report a row's command printed: the last JSON object line, or every line for mode jsonl."""
    lines = [line for line in text.splitlines() if line.strip().startswith(("{", "["))]
    parsed = []
    for line in lines:
        try:
            parsed.append(json.loads(line))
        except ValueError:
            continue
    if mode == "jsonl":
        return parsed
    return parsed[-1] if parsed else None
