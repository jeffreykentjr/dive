#!/usr/bin/env python3
"""`dive` with every `PROPERTY` removed from the configuration.

The scoreboard's second-blocker data: what a strategy refuses in a temporal
specification once properties are admitted. Pass it to the harness in place of
the binary; it rewrites `--config` to a temporary copy without the `PROPERTY`
and `PROPERTIES` sections and runs `target/release/dive` (or `$DIVE_REAL`) with
every other argument unchanged.

    dive-conformance run --impl dive:symbolic --dive-bin scripts/dive-without-properties.py ...

Only the refusals of such a run mean anything: its verdicts answer a different
question than the golden's.
"""

from __future__ import annotations

import os
import re
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
KEYWORDS = (
    "SPECIFICATION|INIT|NEXT|INVARIANTS?|PROPERTY|PROPERTIES|CONSTANTS?|CONSTRAINTS?|"
    "ACTION_CONSTRAINTS?|SYMMETRY|VIEW|ALIAS|CHECK_DEADLOCK|POSTCONDITION"
)
# Comments and strings are matched first so that no keyword is read inside one.
TOKEN = re.compile(rf'\(\*.*?\*\)|\\\*[^\n]*|"[^"\n]*"|\b(?:{KEYWORDS})\b', re.S)


def without_properties(cfg: str) -> str:
    """`cfg` without its `PROPERTY` and `PROPERTIES` sections."""
    kept, start, dropping = [], 0, False
    for match in TOKEN.finditer(cfg):
        word = match.group(0)
        if word[0] in '("\\':
            continue
        temporal = word in ("PROPERTY", "PROPERTIES")
        if temporal and not dropping:
            kept.append(cfg[start:match.start()])
        elif dropping and not temporal:
            start = match.start()
        dropping = temporal
    if not dropping:
        kept.append(cfg[start:])
    return "".join(kept)


def arguments(args: Sequence[str]) -> list[str]:
    """`args` with the configuration replaced by its copy without properties."""
    result = list(args)
    for index, value in enumerate(result[:-1]):
        if value == "--config":
            text = Path(result[index + 1]).read_text(encoding="utf-8", errors="replace")
            with tempfile.NamedTemporaryFile("w", suffix=".cfg", delete=False,
                                             encoding="utf-8") as copy:
                copy.write(without_properties(text))
            result[index + 1] = copy.name
    return result


def main() -> None:
    """Run the real `dive` on the rewritten arguments."""
    real = os.environ.get("DIVE_REAL") or str(ROOT / "target/release/dive")
    os.execv(real, [real, *arguments(sys.argv[1:])])


if __name__ == "__main__":
    main()
