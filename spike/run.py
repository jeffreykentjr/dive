"""Throwaway spike runner: TLC versus dive symbolic with choice bits off and on."""
import glob, json, os, pathlib, re, shutil, subprocess, sys, tempfile, urllib.request

root = pathlib.Path.cwd()
out = pathlib.Path(os.environ["FARM_OUT"])
cache = pathlib.Path.home() / ".cache/dive"
jar = sorted(glob.glob(str(cache / "**/tla2tools*.jar"), recursive=True))[-1]
java = sorted(p for p in glob.glob(str(cache / "**/bin/java"), recursive=True))[-1]
dive = str(root / "target/release/dive")
work = pathlib.Path(tempfile.mkdtemp())
models = work / "m"
shutil.copytree(root / "spike/models", models)
url = "https://raw.githubusercontent.com/tlaplus/Examples/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/bosco/"
for name in ["bosco.tla", "APbosco.tla", "APbosco.cfg"]:
    urllib.request.urlretrieve(url + name, models / name)

def run(cmd, env=None, seconds=200):
    try:
        p = subprocess.run(cmd, cwd=models, capture_output=True, text=True, timeout=seconds,
                           env={**os.environ, **(env or {})})
    except subprocess.TimeoutExpired:
        return 124, "", ""
    return p.returncode, p.stdout, p.stderr

def instructions(cmd, env):
    log = work / "perf"
    envs = [f"{k}={v}" for k, v in env.items()]
    run(["sudo", "-n", "perf", "stat", "-x", ",", "-e", "instructions", "-o", str(log), "--",
         "env", *envs, *cmd])
    text = log.read_text() if log.exists() else ""
    found = re.findall(r"^(\d+),,instructions", text, re.M)
    return int(found[0]) if found else None

def dive_row(args, env):
    code, stdout, stderr = run([dive, *args, "--output", "json", "--exit-codes", "tlc",
                                "--time-limit", "150s"], env)
    try:
        r = json.loads(stdout)
    except json.JSONDecodeError:
        return {"exit": code, "raw": (stderr or stdout)[-400:]}
    r.pop("trace", None)
    s = r.get("statistics") or {}
    stop = r.get("stopped") or {}
    return {"exit": code, "verdict": r.get("verdict"), "distinct": s.get("distinct"),
            "generated": s.get("generated"), "depth": s.get("depth") or r.get("path_depth"),
            "property": r.get("property"), "validated": r.get("trace_validated"),
            "keys": {k: v for k, v in r.items() if k in ("symbolic", "result", "statistics", "engine", "report")} or sorted(r),
            "bounds": r.get("completed_bounds"),
            "why": r.get("reason") or r.get("message") or stop.get("resource")
                   or [d.get("message") for d in r.get("diagnostics", []) if d.get("severity") == "error"][:2]}

only = sys.argv[1:] or ["Recv", "Free", "Dyn", "Two", "Bad", "Dead", "Guard", "Nested", "APbosco"]
with (out / "spike.jsonl").open("w") as log:
    for name in only:
        row = {"model": name}
        if True:
            code, stdout, _ = run([java, "-XX:+UseParallelGC", "-cp", jar, "tlc2.TLC", "-workers", "1",
                                   "-metadir", tempfile.mkdtemp(), "-config", f"{name}.cfg", f"{name}.tla"])
            gen = re.findall(r"^(\d[\d,]*) states generated.*?(\d[\d,]*) distinct", stdout, re.M)
            depth = re.findall(r"depth of the complete state graph search is (\d+)", stdout)
            row["tlc"] = {"exit": code, "counts": gen[-1] if gen else None, "depth": depth[:1],
                          "errors": re.findall(r"^Error: (.*)$", stdout, re.M)[:2]}
        strategies = {"symbolic-path": ["--strategy", "symbolic-path", "--path-bound", "5"]}
        strategies["symbolic"] = ["--strategy", "symbolic"]
        if name == "APbosco":
            strategies["symbolic-path-1"] = ["--strategy", "symbolic-path", "--path-bound", "1"]
        for label, extra in strategies.items():
            args = ["check", f"{name}.tla", "--config", f"{name}.cfg", *extra]
            for mode, env in [("off", {}), ("on", {"DIVE_SPIKE_CHOICE": "1"})]:
                got = dive_row(args, env)
                got["instructions"] = instructions([dive, *args, "--time-limit", "150s"], env)
                row[f"{label}/{mode}"] = got
        log.write(json.dumps(row) + "\n")
        log.flush()
        print(json.dumps(row, indent=1))
