"""The checker command line that the regression drivers spawn."""

import os
from pathlib import Path
import shlex


def checker():
    """Return the argv prefix of the checker under test.

    DIVE_SYMBOLIC_CHECKER names it; run-differential.sh sets it from
    --rust-checker. The default is the `symbolic_worker` example of the
    release target directory (CARGO_TARGET_DIR, or target/ in the checkout).
    """
    override = os.environ.get("DIVE_SYMBOLIC_CHECKER")
    if override:
        return shlex.split(override)
    repo = Path(__file__).resolve().parents[2]
    target = Path(os.environ.get("CARGO_TARGET_DIR", repo / "target"))
    if not target.is_absolute():
        target = repo / target
    return [str(target / "release/examples/symbolic_worker")]
