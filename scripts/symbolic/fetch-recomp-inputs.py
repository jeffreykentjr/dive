#!/usr/bin/env python3
"""Fetch the Recomp-Verify benchmark sources the differential tests read.

    fetch-recomp-inputs.py

Files go to $DIVE_CACHE_DIR/recomp-verify/<commit> (default ~/.cache/dive).
Every file is checked against its pinned SHA-256 on each use, so a partial
or damaged cache is repaired, and nothing is downloaded once the cache is
complete. Otherwise the pinned commit is downloaded once, as one archive,
with exponential backoff between attempts, and the missing files are read
from it. Each file goes to its own temporary file beside the target and is
renamed into place only after its digest matches, so concurrent runs on one
cache never see or remove each other's partial files.

Standard output carries only the directory, and only after every file has
verified. A download or digest failure exits 1 with the file named on
stderr. The archive's own bytes are not pinned: GitHub does not promise
they are stable, and each file taken from it is checked. Tests: scripts/symbolic/test-fetch-recomp-inputs.py.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import http.client
import io
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import time
from typing import Callable
import urllib.error
import urllib.request
import zlib

COMMIT = "0cbd95f0002af10f70f25c87638e8f2673229f2e"
URL = f"https://codeload.github.com/cmu-soda/recomp-verify/tar.gz/{COMMIT}"
PREFIX = f"recomp-verify-{COMMIT}/benchmarks/tla/"
ATTEMPTS = 7
"""Tries for the archive; the waits between them double from 2 s, 126 s in all."""
PINS = """\
91d0a91cf1c83255c486cc5d50fd9f5ca5966dc96e293bba4599bfeee41eeb83 client_server_ae/2-4-2/client_server_ae.tla
57782959ca6e9d9a576aa5dac95004b7784cebb543904bc68ed320ce28b5a3f2 client_server_ae/2-4-2/client_server_ae.cfg
4ae1f4e971b57b25db8733860c7e55da82c97ce6aa9fdce1942c48f5d746e81d learning_switch_i4/4-3/learning_switch_i4.tla
57782959ca6e9d9a576aa5dac95004b7784cebb543904bc68ed320ce28b5a3f2 learning_switch_i4/4-3/learning_switch_i4.cfg
773efb904d2b369eb1a61576781f4e6bf3840beff11828a75f026df7b6caf89c learning_switch_trans/3/learning_switch.tla
57782959ca6e9d9a576aa5dac95004b7784cebb543904bc68ed320ce28b5a3f2 learning_switch_trans/3/learning_switch.cfg
cf7a9fa627ce98e0081db3d86e993fab5df8b23d7c9c4adb41a3551d22ed4463 lockserv/20/lockserv.tla
68fc79e1013d3a184d6a75501b732f15cc96e167f436e2696231ad3a934b1361 lockserv/20/lockserv.cfg
ffcea6cb23ff339950253fe2253d76973108fd77c23ab0586c7aae38859cf7f2 lockserver/2-2/lockserver.tla
7f1b201aff42a6d76bd001a6c8957df2a6380e984fffcf475f951bd1e37f9308 lockserver/2-2/lockserver.cfg
f8a2f7c1ba9bac7d06734c3acba43c1ad8523e46cb7d4cae8d2cd0a41554d31b toy_mutex/2/ToyMutex.tla
68fc79e1013d3a184d6a75501b732f15cc96e167f436e2696231ad3a934b1361 toy_mutex/2/ToyMutex.cfg
fba2a25ac500f3b9a14cbefd1df72090f68997d881c9e0ea0adb2a79a5964961 two_phase_counter/9/TwoPhaseCounter.tla
7241e5516ee4aea7f0edf9dbf6d2e948269a970b24e75c01a9a9ce32be55bb3b two_phase_counter/9/TwoPhaseCounter.cfg
"""

# Fetches a URL's bytes; raises OSError (urllib.error.URLError is one) when it cannot.
Download = Callable[[str], bytes]


class Failure(Exception):
    """A file could not be fetched or did not verify."""


def pins() -> list[tuple[str, str]]:
    """(digest, relative path) for every pinned file."""
    return [(digest, path) for digest, path in (line.split() for line in PINS.splitlines() if line.strip())]


def download(url: str, attempts: int = ATTEMPTS) -> bytes:
    """The bytes at ``url``, retrying any failure up to ``attempts`` times."""
    request = urllib.request.Request(url, headers={"User-Agent": "dive-fetch-recomp-inputs"})
    for attempt in range(attempts):
        try:
            with urllib.request.urlopen(request, timeout=60) as response:
                return response.read()
        except (OSError, http.client.HTTPException) as error:
            if attempt == attempts - 1:
                raise OSError(f"{attempts} attempts: {error}") from None
            time.sleep(2 ** (attempt + 1))
    raise AssertionError("unreachable")


def sha256(path: Path) -> str | None:
    """The file's SHA-256, or None when it is not a readable regular file."""
    try:
        return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None
    except OSError:
        return None


def member(archive: tarfile.TarFile, name: str) -> bytes:
    """The bytes of one pinned file in the archive; only a regular file counts."""
    try:
        info = archive.getmember(PREFIX + name)
    except KeyError:
        raise Failure(f"not in the archive: {name}") from None
    stream = archive.extractfile(info) if info.isfile() else None
    if stream is None:
        raise Failure(f"not a regular file in the archive: {name}")
    return stream.read()


def store(path: Path, data: bytes) -> None:
    """Write ``data`` to ``path`` through a private temporary file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    handle, temporary = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".part", dir=path.parent)
    try:
        with os.fdopen(handle, "wb") as out:
            out.write(data)
        os.chmod(temporary, 0o644)
        os.replace(temporary, path)
    except BaseException:
        Path(temporary).unlink(missing_ok=True)
        raise


def fetch_all(cache: Path, fetch: Download = download) -> None:
    """Make every pinned file under ``cache`` match its digest, downloading only if one does not."""
    missing = [(digest, name) for digest, name in pins() if sha256(cache / name) != digest]
    if not missing:
        return
    try:
        data = fetch(URL)
    except OSError as error:
        raise Failure(f"download failed: {URL} ({error})") from None
    try:
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
            for digest, name in missing:
                content = member(archive, name)
                if hashlib.sha256(content).hexdigest() != digest:
                    raise Failure(f"digest mismatch: {name}")
                store(cache / name, content)
    except (tarfile.TarError, EOFError, zlib.error, gzip.BadGzipFile) as error:
        raise Failure(f"unreadable archive: {URL} ({error})") from None


def cache_dir() -> Path:
    """The pinned commit's directory in the dive cache."""
    base = os.environ.get("DIVE_CACHE_DIR") or str(Path.home() / ".cache/dive")
    return Path(base) / "recomp-verify" / COMMIT


def main(argv: list[str] | None = None) -> int:
    argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter).parse_args(argv)
    cache = cache_dir()
    try:
        fetch_all(cache, download)
    except Failure as failure:
        print(f"fetch-recomp-inputs: {failure}", file=sys.stderr)
        return 1
    print(cache)
    return 0


if __name__ == "__main__":
    sys.exit(main())
