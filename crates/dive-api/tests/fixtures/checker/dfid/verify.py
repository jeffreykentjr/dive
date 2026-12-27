#!/usr/bin/env python3
"""Verify every raw primary/secondary fixture against its generated manifest."""
import hashlib
import importlib.util
import json
from pathlib import Path


def oracle_runs():
    """The repository's scripts/oracle_runs.py, which reads and writes packed runs."""
    path = Path(__file__).resolve().parents[6] / 'scripts/oracle_runs.py'
    spec = importlib.util.spec_from_file_location('oracle_runs', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(base, path, packed={}):
    """The SHA-256 of a fixture file, or of a recorded stream packed in its directory."""
    file = base / path
    if file.suffix not in ('.stdout', '.stderr'):
        return hashlib.sha256(file.read_bytes()).hexdigest()
    if file.parent not in packed:
        packed[file.parent] = oracle_runs().load(file.parent)
    return hashlib.sha256(packed[file.parent][file.stem][file.suffix[1:]].encode('utf-8')).hexdigest()


base = Path(__file__).resolve().parent
for name in ('oracle-controls.json', 'secondary-controls.json'):
    report = json.loads((base / name).read_text())
    assert report['jar_sha256'] == '7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d'
    assert len(report['observations']) == report['selected']
    for path, expected in report['raw_files'].items():
        assert digest(base, path) == expected, path
    print(f"{name}: {len(report['raw_files'])} fixture hashes verified")
