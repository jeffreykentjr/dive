"""Differential: how TLC and dive resolve cfg entries across INSTANCE shapes."""
import collections, concurrent.futures, glob, itertools, os, pathlib, re, subprocess, tempfile

cache = os.path.expanduser("~/.cache/dive")
jar = glob.glob(cache + "/sha256/7beec0f0*/tla2tools.jar")[0]
java = glob.glob(cache + "/jre/*/*/bin/java")[0]
dive = os.path.abspath("target/release/dive")
LINKS = ("ext", "inst", "instk", "local", "localk")
K = ("instk", "localk")

def link(kind, child, const, actual):
    if kind == "ext":
        return None
    head = ("LOCAL " if kind.startswith("local") else "") + f"INSTANCE {child}"
    return head + (f" WITH {const} <- {actual}" if kind in K else "")

def modules(rm, ml, target, extra_r, param=False):
    """R over M over L; `target` is read from each of the three."""
    l_const, m_const = ml in K, rm in K
    body_l = ["EXTENDS Naturals"] + (["CONSTANT K"] if l_const else [])
    if target == "D":
        body_l.append("D(a) == a + 1" if param else "D == 1")
    use = f"{target}(0)" if param else target
    body_l.append(f"UL == {use}")
    m_ext = ["Naturals"] + (["L"] if ml == "ext" else [])
    body_m = ["EXTENDS " + ", ".join(m_ext)] + (["CONSTANT J"] if m_const else [])
    body_m += [x for x in [link(ml, "L", "K", "J" if m_const else "0")] if x]
    body_m += [f"UM == {use}", "VL == UL"]
    r_ext = ["Naturals"] + (["M"] if rm == "ext" else [])
    body_r = ["EXTENDS " + ", ".join(r_ext + extra_r)]
    body_r += [x for x in [link(rm, "M", "J", "0")] if x]
    return {"L": body_l, "M": body_m, "R": body_r}

def visible(name, rm, ml):
    return name != "D" or not ml.startswith("local")

def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=300)
    lines = (p.stdout + p.stderr).splitlines()
    state = []
    for i, l in enumerate(lines):
        if l.startswith("x = "):
            text = "".join("".join(lines[i:]).split())
            depth = 0
            for m in re.finditer(r"<<|>>", text):
                depth += 1 if m[0] == "<<" else -1
                if depth == 0:
                    state = [text[: m.end()]]
                    break
            break
    other = [l for l in lines if "rror" in l or "unsupported" in l]
    return p.returncode, (state[0] if state else (other[0][:100] if other else ""))

def check(case):
    name, mods, reads, cfg, rhs = case
    with tempfile.TemporaryDirectory() as w:
        for m, body in mods.items():
            extra = []
            if m == "R":
                extra = rhs + ["VARIABLE x", f"Init == x = <<{', '.join(reads)}>>", "Next == UNCHANGED x", "Inv == x = <<>>"]
            pathlib.Path(w, m + ".tla").write_text(f"---- MODULE {m} ----\n" + "\n".join(body + extra) + "\n====\n")
        pathlib.Path(w, "R.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS\n" + "".join(f"    {c}\n" for c in cfg))
        tlc = run([java, "-Xmx256m", "-XX:TieredStopAtLevel=1", "-cp", jar, "tlc2.TLC", "-workers", "1", "R.tla"], w)
        got = [run([dive, "check", *a, "R.tla"], w) for a in (["--workers", "1"], ["--compat=tlc"])]
    def same(a, b):
        return a[0] == b[0] and (a[0] != 12 or a[1] == b[1])
    return name, tlc, got, all(same(tlc, g) for g in got)

SCOPES = ("", "[R] ", "[M] ", "[L] ")

def entries(target, scopes, wrap):
    """(cfg line, rhs definition) for each scope and kind."""
    out = []
    for i, scope in enumerate(scopes):
        v, s = 11 + 2 * i, 12 + 2 * i
        out.append((f"{scope.strip()}{'v'}", f"{target} = {scope}{wrap(v)}", None))
        out.append((f"{scope.strip()}{'s'}", f"{target} <- {scope}S{i}", f"S{i} == {wrap(s)}"))
    return out

def combos(es):
    yield ()
    for e in es:
        yield (e,)
    for a, b in itertools.combinations(es, 2):
        yield (a, b)

def cases():
    probe = lambda t: f"{{i \\in 0..40 : i \\in {t}}}"
    for rm, ml in itertools.product(LINKS, LINKS):
        # A definition of the specification.
        reads = (["D"] if visible("D", rm, ml) else []) + ["UM", "VL"]
        for pick in combos(entries("D", SCOPES, str)):
            yield (f"user {rm} {ml} {' '.join(p[0] for p in pick) or '-'}", modules(rm, ml, "D", []), reads,
                   [p[1] for p in pick], [p[2] for p in pick if p[2]])
    std_scopes = ("", "[R] ", "[M] ", "[L] ", "[Naturals] ")
    for rm, ml in itertools.product(("ext", "inst", "local"), ("ext", "inst", "instk", "local")):
        for extra in ([], ["Sequences"]):
            mods = modules(rm, ml, "Nat", extra)
            if extra:
                mods["R"].insert(1, "LOCAL INSTANCE Naturals")
                mods["R"][0] = mods["R"][0].replace("Naturals, ", "").replace("EXTENDS Naturals", "EXTENDS Sequences")
                mods["R"][0] = mods["R"][0].replace("Sequences, Sequences", "Sequences")
            reads = [probe("Nat"), probe("UM"), probe("VL")]
            for pick in combos(entries("Nat", std_scopes, lambda v: f"{{{v}}}")):
                label = f"std {rm} {ml} {'li ' if extra else ''}{' '.join(p[0] for p in pick) or '-'}"
                base = (label, mods, reads, [p[1] for p in pick], [p[2] for p in pick if p[2]])
                yield base
                # The same beside another name that takes the target.
                if len(pick) == 1:
                    for how, decl, read, line in (("const", "CONSTANT C", "C", "C <- Nat"), ("def", "H == 0", "H", "H <- Nat"),
                                                  ("scoped", "H == 0", "H", "H <- [R] Nat")):
                        yield (label + " +" + how, mods, reads + [probe(read)], base[3] + [line], base[4] + [decl])
                    yield (label + " +any", mods, reads + [probe("C")], base[3] + ["C <- Any", "Any = {39}"], base[4] + ["CONSTANT C", "Any == 0"])
    for rm, ml in itertools.product(("ext", "inst", "instk"), ("ext", "inst", "instk")):
        es = []
        for i, scope in enumerate(SCOPES):
            es.append((f"{scope.strip()}s", f"D <- {scope}S{i}", f"S{i}(a) == {12 + 2 * i}"))
        for pick in combos(es):
            for how, decl, line, read in (("const", "CONSTANT C(_)", "C <- D", "C(0)"), ("def", "H(a) == 0", "H <- D", "H(0)"),
                                          ("scoped", "H(a) == 0", "H <- [R] D", "H(0)")):
                yield (f"chain {rm} {ml} {' '.join(p[0] for p in pick) or '-'} +{how}", modules(rm, ml, "D", [], True),
                       ["D(0)", "UM", "VL", read], [p[1] for p in pick] + [line], [p[2] for p in pick] + [decl])

if __name__ == "__main__":
    todo = list(cases())
    print("cases", len(todo), flush=True)
    bad = []
    with concurrent.futures.ThreadPoolExecutor(max(2, (os.cpu_count() or 4) // 2)) as pool:
        for name, tlc, got, ok in pool.map(check, todo):
            if not ok:
                bad.append((name, tlc, got))
    exits = collections.Counter()
    for name, tlc, got in bad:
        exits[(name.split()[0], tlc[0], got[0][0])] += 1
    print("disagree", len(bad))
    print(sorted(exits.items(), key=lambda kv: -kv[1]))
    for name, tlc, got in bad:
        print(f"{name} | tlc {tlc[0]} {tlc[1]} | dive {got[0][0]} {got[0][1]} | compat {got[1][0]} {got[1][1]}")
