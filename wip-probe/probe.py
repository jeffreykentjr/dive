"""Temporary probe: how Apalache ranks --init/--next against the configuration."""
import os, subprocess, pathlib, tempfile, glob

MOD = """---- MODULE M ----
EXTENDS Integers
VARIABLE
  \\* @type: Int;
  x
Init == x = 0
Init2 == x = 10
Next == x' = x + 1
Next2 == x' = x + 100
Spec == Init /\\ [][Next]_x
Inv == x < 5
====
"""
CASES = [
    ("both-cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n", []),
    ("cfg-override-init", "INIT Init\nNEXT Next\nINVARIANT Inv\n", ["--init=Init2"]),
    ("cfg-override-next", "INIT Init\nNEXT Next\nINVARIANT Inv\n", ["--next=Next2"]),
    ("spec-override-init", "SPECIFICATION Spec\nINVARIANT Inv\n", ["--init=Init2"]),
    ("spec-override-next", "SPECIFICATION Spec\nINVARIANT Inv\n", ["--next=Next2"]),
    ("spec-override-both", "SPECIFICATION Spec\nINVARIANT Inv\n", ["--init=Init2", "--next=Next2"]),
    ("only-inv-both", "INVARIANT Inv\n", ["--init=Init2", "--next=Next2"]),
    ("only-inv-init", "INVARIANT Inv\n", ["--init=Init2"]),
    ("only-inv-none", "INVARIANT Inv\n", []),
    ("only-next-cfg-init-cli", "NEXT Next\nINVARIANT Inv\n", ["--init=Init2"]),
    ("missing-name", "INIT Init\nNEXT Next\nINVARIANT Inv\n", ["--init=Nope"]),
    ("nocfg", None, ["--init=Init2", "--next=Next", "--inv=Inv"]),
]
fetch = subprocess.run(["cargo", "run", "-q", "-p", "dive-conformance", "--release", "--", "apalache", "fetch"],
                       capture_output=True, text=True, check=True).stdout
print(fetch)
jar = glob.glob(os.path.expanduser("~/.cache/dive/apalache/*/apalache.jar"))[0]
java = glob.glob(os.path.expanduser("~/.cache/dive/jre/2edef9e4*/**/bin/java"), recursive=True)[0]
for name, cfg, args in CASES:
    d = pathlib.Path(tempfile.mkdtemp())
    (d / "M.tla").write_text(MOD)
    if cfg is not None:
        (d / "M.cfg").write_text(cfg)
        args = args + ["--config=M.cfg"]
    r = subprocess.run([java, "-jar", jar, "check", "--length=8", "--out-dir=" + str(d / "out"), *args, "M.tla"],
                       cwd=d, capture_output=True, text=True, timeout=600)
    print("=== CASE", name, args, "exit", r.returncode, flush=True)
    for line in r.stdout.splitlines():
        if any(k in line for k in ("init", "Init", "next", "Next", "rror", "outcome", "violat", "Set ", "Config", "onfig", "Using")):
            print("   ", line[:220])
