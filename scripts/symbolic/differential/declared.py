#!/usr/bin/env python3
"""Publish the differences recorded by the symbolic engine port."""

import argparse
from pathlib import Path
import re
import tomllib

HERE = Path(__file__).resolve().parent
DOCUMENT = HERE.parents[2] / "docs/developer/symbolic-port-differences.md"
NOTE = re.compile(r"# - ([\w-]+)(?: \(([^)]*)\))?: (.*)")


def notes(text):
    """Read differences documented outside the probe and report streams."""
    for lines in text.split("\n# - ")[1:]:
        first, *rest = ("# - " + lines).splitlines()
        match = NOTE.fullmatch(first)
        if match is None:
            raise ValueError(f"Invalid declared difference: {first}")
        name, qualifier, description = match.groups()
        if qualifier:
            name = f"{name} ({qualifier})"
        paragraphs = [description]
        for line in rest:
            if not line.startswith("#   "):
                break
            paragraphs.append(line[4:])
        yield name, " ".join(paragraphs)


def render():
    lines = [
        "# Symbolic engine port differences",
        "",
        "These differences compare the Rust engine with the Python finite symbolic",
        "preview. See the rules for declaring a difference in a probe or report row.",
        "[Differential rules](../../scripts/symbolic/differential/README.md#declared-differences)",
        "",
        "Regenerate this document with `python3 scripts/symbolic/differential/declared.py`.",
    ]
    for path in sorted((HERE / "normalize").glob("*.toml")):
        text = path.read_text()
        table = tomllib.loads(text)
        sources = f"../../scripts/symbolic/differential/normalize/{path.name}"
        section = []
        for rule in table.get("rule", []):
            section.append(f"- `{rule['id']}` (report row). {' '.join(rule['reason'].split())}")
        for probe in table.get("probe", []):
            description = probe.get("reason")
            if description is None:
                python = probe["python"].rstrip(".")
                rust = probe["rust"].rstrip(".")
                description = f"Python behaviour — {python}. Rust behaviour — {rust}."
            section.append(f"- `{probe['id']}` (probe). {' '.join(description.split())}")
        for mask in table.get("mask", []):
            description = mask.get("reason") or (
                f"Python: {mask['python'].rstrip('.')}. Rust: {mask['rust'].rstrip('.')}.")
            keys = ", ".join(f"`{key}`" for key in mask["keys"])
            section.append(f"- `{mask['id']}` (masked {keys} of `{mask['stage']}.{mask['field']}`). "
                           f"{' '.join(description.split())}")
        for name, description in notes(text):
            section.append(f"- `{name}`. {description}")
        if section:
            lines += ["", f"## [{path.stem}]({sources})", "", *section]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    expected = render()
    if args.check:
        if DOCUMENT.read_text() != expected:
            parser.exit(1, "Regenerate docs/developer/symbolic-port-differences.md with declared.py.\n")
    else:
        DOCUMENT.write_text(expected)


if __name__ == "__main__":
    main()
