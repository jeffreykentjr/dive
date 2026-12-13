#!/usr/bin/env python3
"""Writes occupancy-crew.json, occupancy-models.json and occupancy-support.json:
what the Python occupancy engine (scripts/symbolic/occupancy_source.py,
occupancy.py, occupancy_predicate.py) answers on the models below.
tests/occupancy.rs replays the files against dive_symbolic::occupancy.

    python3.11 -I make_occupancy.py            write the files beside this one
    python3.11 -I make_occupancy.py --check    fail if a committed file differs
    python3.11 -I make_occupancy.py --exporter PATH

Needs CPython 3.11 (the worker's interpreter: later versions word two JSON
errors differently), the standard library, and the bound exporter:

    cargo build --release --locked -p dive-api --example symbolic_input

occupancy-crew.json, occupancy-models.json
  modules   name -> TLA+ text, or {"file": path from the repository root,
            "name": the module's name when it differs,
            "replace": [old, new], an edit of the file's text}
  defaults  module -> the exported document of its first case, without "ir"
  cases     one list per case:
    [id, module, type invariant, doc, sha256, expect]
    doc      the fields of the exported document that differ from the
             module's default, after the case's patch. An owner set of more
             than 16 model values named <prefix><i> is written
             {"owners": [prefix, first, count]}.
    sha256   of the exporter's output line, or null when the case patches it.
             The test lowers the module itself and must arrive at these bytes.
    expect   {"refusal": reason} | {"stopped": reason} | {
               "source":   [name, owners, statuses, initial, invariants,
                            tables, violations]. tables has one string per
                            support mask: its moves as <source><target><count>
                            separated by spaces, "-" for no status.
                            violations maps a mask to the violated
                            invariant, or to null for a deadlock.
               "searches": [[limit, row or null, trace or null, stop or null]];
                            row and trace are json.dumps text, a trace above
                            2000 characters is {"sha256", "len"}; stop is
                            ["stopped" | "unsupported", reason]
               "closure":  the masks of occupancy_predicate.closure
               "verifies": [[masks, failed obligation or null]]
               "store":    the text of the support file for the closure}

occupancy-support.json
  model    the id of the case whose statuses the files are read against
  cases    [bytes, answer]: bytes is a list of runs, [text, repeat] with one
           character per byte or [hex, repeat, "hex"]; the answer is the
           list of masks occupancy_predicate.load returns or the text of its
           ValueError or UnicodeError
"""

import hashlib
import json
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO / "scripts" / "symbolic"))

import occupancy  # noqa: E402
import occupancy_predicate  # noqa: E402
from occupancy_source import PopulationSource, Unsupported  # noqa: E402

SUPPORT = HERE / "occupancy-support.json"
COMPACT = (",", ":")
TCOMMIT = "crates/dive-eval/tests/fixtures/examples/specifications/transaction_commit/TCommit.tla"

CREW = r"""---- MODULE Crew ----
CONSTANT CrewIds, Chief
VARIABLE job
Bounds == job \in [CrewIds -> {"idle","waiting","busy","broken"}]
Empty == job = [w \in CrewIds |-> "idle"]
StartState == Empty \/ Empty
Wait(w) == /\ job[w] = "idle" /\ job' = [job EXCEPT ![w] = "waiting"]
NoBusy == \A person \in CrewIds : job[person] # "busy"
Begin(w) == /\ job[w] = "waiting" /\ NoBusy /\ job' = [job EXCEPT ![w] = "busy"]
End(w) == /\ job[w] = "busy" /\ job' = [job EXCEPT ![w] = "idle"]
Step == \/ \E w \in CrewIds : Wait(w) \/ Wait(w) \/ Begin(w) \/ End(w) \/ UNCHANGED job
        \/ UNCHANGED job
Safe == \A w \in CrewIds : job[w] # "broken"
Once == \E w \in CrewIds : Wait(w) \/ Begin(w) \/ End(w) \/ UNCHANGED job
Break(w) == /\ job[w] = "busy" /\ job' = [job EXCEPT ![w] = "broken"]
Breaking == \E w \in CrewIds : Wait(w) \/ Begin(w) \/ Break(w)
Dead == FALSE /\ UNCHANGED job
Busy == job = [w \in CrewIds |-> "busy"]
Mixed == Empty \/ (Busy \/ Empty)
Pairs == \A v, u \in CrewIds : job[v] # "busy" \/ job[u] # "waiting"
SomeIdle == \E w \in CrewIds : job[w] = "idle"
Calm == ~(\E w \in CrewIds : job[w] \in {"busy", "broken"}) /\ TRUE
Forms == \E w \in CrewIds :
    /\ "idle" = job[w] /\ "busy" # job[w] /\ job[w] \notin {"busy", "broken"} /\ job[w] \in {"idle"}
    /\ TRUE /\ ~FALSE
    /\ job' = [job EXCEPT ![w] = "waiting"]
Keep == \E w \in CrewIds : job' = job
Still == UNCHANGED <<job>>
Quiet == (\E w \in CrewIds : Wait(w)) \/ Keep \/ Still
vars == <<job>>
Spec == StartState /\ [][Step]_job
SpecTuple == StartState /\ [][Step]_<<job>>
SpecVars == StartState /\ [][Step]_vars
SpecFair == /\ StartState
            /\ [][Step]_job
            /\ WF_job(Step)
SpecPair == StartState /\ [][Step]_<<job, job>>
SpecSafe == StartState /\ Safe
SpecAlways == StartState /\ []Safe
SpecEmpty == Empty /\ [][Step]_job
SpecOnce == StartState /\ [][Once]_job

TNotIn == job = [w \in CrewIds |-> "idle"]
TNotVar == Chief \in [CrewIds -> {"idle"}]
TNotFcnSet == job \in {Chief}
TDomain == job \in [{Chief} -> {"idle"}]
TScalar == job \in [Chief -> {"idle"}]
TRange == job \in [CrewIds -> Chief]
TNum == job \in [CrewIds -> {1, 2}]
TEmpty == job \in [CrewIds -> {}]
TNine == job \in [CrewIds -> {"1","2","3","4","5","6","7","8","9"}]
TTwice == job \in [CrewIds -> {"idle","idle"}]

INotEq == job \in [CrewIds -> {"idle"}]
IFlipped == [w \in CrewIds |-> "idle"] = job
ITuple == job = <<>>
IGroups == job = [w \in CrewIds, v \in CrewIds |-> "idle"]
IPartial == job = [w \in {Chief} |-> "idle"]
ITupleBinder == job = [<<w, v>> \in CrewIds |-> "idle"]
IThree == job = [w, v, u \in CrewIds |-> "idle"]
ITwo == job = [w, v \in CrewIds |-> "idle"]
IUnknown == job = [w \in CrewIds |-> "unknown"]
INum == job = [w \in CrewIds |-> 1]

FixedOwner == \E w \in CrewIds : /\ w = Chief /\ Wait(w)
Partial == \E w \in {Chief} : Wait(w)
OutOfType == \E w \in CrewIds : job' = [job EXCEPT ![w] = "unknown"]
NNested == \E w \in CrewIds : \E v \in CrewIds : Wait(v)
NForall == \A w \in CrewIds : Wait(w)
NPair == \E w, v \in CrewIds : Wait(w)
NTwice == \E w \in CrewIds : /\ job' = [job EXCEPT ![w] = "idle"] /\ job' = job
NNone == \E w \in CrewIds : job[w] = "idle"
NSub == UNCHANGED <<job, job>>
NOther == UNCHANGED Chief
NCons == \E w \in CrewIds : job' = [v \in CrewIds |-> "idle"]
NNoOwner == job' = [job EXCEPT ![Chief] = "idle"]
NTwoUpdates == \E w \in CrewIds : job' = [job EXCEPT ![w] = "idle", ![w] = "busy"]
NBase == \E w \in CrewIds : job' = [[v \in CrewIds |-> "idle"] EXCEPT ![w] = "busy"]
NPath == \E w \in CrewIds : job' = [job EXCEPT ![w][w] = "idle"]
NChief == \E w \in CrewIds : job' = [job EXCEPT ![Chief] = "idle"]
NDisj == \E w \in CrewIds : /\ (job[w] = "idle" \/ job[w] = "busy") /\ job' = [job EXCEPT ![w] = "waiting"]
NExists == \E w \in CrewIds : /\ (\E v \in CrewIds : job[v] = "busy") /\ job' = [job EXCEPT ![w] = "waiting"]
NNestedQ == \E w \in CrewIds : /\ (\A v \in CrewIds : \A u \in CrewIds : job[u] = "idle")
                               /\ job' = [job EXCEPT ![w] = "waiting"]
NPrimedRead == \E w \in CrewIds : /\ job'[w] = "idle" /\ job' = [job EXCEPT ![w] = "idle"]
NIn == \E w \in CrewIds : /\ job[w] \in Chief /\ job' = [job EXCEPT ![w] = "idle"]
NImplies == \E w \in CrewIds : /\ (job[w] = "idle" => TRUE) /\ job' = [job EXCEPT ![w] = "idle"]
NSubset == \E w \in CrewIds : /\ {job[w]} \subseteq {"idle"} /\ job' = [job EXCEPT ![w] = "idle"]
NIf == \E w \in CrewIds : /\ (IF TRUE THEN TRUE ELSE FALSE) /\ job' = [job EXCEPT ![w] = "idle"]
NLet == \E w \in CrewIds : LET L(v) == Wait(v) IN L(w)
RECURSIVE R(_)
R(w) == Wait(w)
NRec == \E w \in CrewIds : R(w)
Twice(F(_), w) == F(w)
NHigher == \E w \in CrewIds : Twice(Wait, w)
NLazy == \E w \in CrewIds : Wait(job[w])
ReadChief == job[Chief] = "idle"
INested == \A a \in CrewIds : \E b \in CrewIds : job[b] = "idle"

Half == \E w \in CrewIds :
HALF
Branches256 == Half \/ Half
Branches257 == Half \/ Half \/ Still
G0 == \A v \in CrewIds : job[v] # "broken"
G1 == G0 /\ G0
G2 == G1 /\ G1
G3 == G2 /\ G2
G4 == G3 /\ G3
G5 == G4 /\ G4
G6 == G5 /\ G5
G7 == G6 /\ G6
G8 == G7 /\ G7
G9 == G8 /\ G8
G10 == G9 /\ G9
G11 == G10 /\ G10
G12 == G11 /\ G11
G13 == G12 /\ G12
G14 == G13 /\ G13
NExpand == \E w \in CrewIds : /\ G14 /\ job' = [job EXCEPT ![w] = "waiting"]
NSmall == \E w \in CrewIds : /\ G8 /\ job' = [job EXCEPT ![w] = "waiting"]
====
""".replace("HALF", "\n".join(["    \\/ Wait(w)"] * 128))

PAIR = r"""---- MODULE Pair ----
CONSTANT Ids
VARIABLES left, right
Bounds == left \in [Ids -> {"a"}]
Init == left = [i \in Ids |-> "a"] /\ right = 0
Next == UNCHANGED <<left, right>>
====
"""

STD = r"""---- MODULE Std ----
EXTENDS FiniteSets
CONSTANT Ids
VARIABLE st
Bounds == st \in [Ids -> {"a", "b"}]
Init == st = [i \in Ids |-> "a"]
Move(i) == st' = [st EXCEPT ![i] = "b"]
Finite == \E i \in Ids : /\ IsFiniteSet(Ids) /\ Move(i)
Next == \E i \in Ids : Move(i)
====
"""

MACHINES = r"""---- MODULE Machines ----
CONSTANT Ids
VARIABLE mode
TypeInvariant == mode \in [Ids -> {"off","on"}]
Init == mode = [i \in Ids |-> "off"]
Next == \E i \in Ids : mode' = [mode EXCEPT ![i] = "on"]
AllOff == \A i \in Ids : mode[i] = "off"
SomeOff == \E i \in Ids : mode[i] = "off"
====
"""

ARM = r"""---- MODULE Arm ----
CONSTANT Id
VARIABLE st
Bounds == st \in [Id -> {"a","b","c"}]
Start == st = [i \in Id |-> "a"]
First(i) == /\ st[i] = "a" /\ (\A j \in Id : st[j] = "a")
            /\ st' = [st EXCEPT ![i] = "b"]
Last(i) == /\ st[i] = "b" /\ st' = [st EXCEPT ![i] = "c"]
Step == \E i \in Id : First(i) \/ Last(i)
Safe == ~((\E i \in Id : st[i] = "b") /\ (\E j \in Id : st[j] = "c"))
====
"""

# Eight statuses: every support mask up to 255, and search keys of seven digits.
WHEEL = r"""---- MODULE Wheel ----
CONSTANT Ids
VARIABLE at
Bounds == at \in [Ids -> {"n", "ne", "e", "se", "s", "sw", "w", "nw"}]
Init == at = [i \in Ids |-> "n"] \/ at = [i \in Ids |-> "s"]
Turn(i, from, to) == at[i] = from /\ at' = [at EXCEPT ![i] = to]
Clear == \A j \in Ids : at[j] \notin {"e", "w"}
Next == \E i \in Ids :
    \/ at[i] = "n" /\ at' = [at EXCEPT ![i] = "ne"]
    \/ at[i] = "ne" /\ Clear /\ at' = [at EXCEPT ![i] = "e"]
    \/ at[i] = "e" /\ at' = [at EXCEPT ![i] = "se"]
    \/ at[i] = "se" /\ at' = [at EXCEPT ![i] = "s"]
    \/ at[i] = "s" /\ at' = [at EXCEPT ![i] = "sw"]
    \/ at[i] = "sw" /\ Clear /\ at' = [at EXCEPT ![i] = "w"]
    \/ at[i] = "w" /\ at' = [at EXCEPT ![i] = "nw"]
    \/ at[i] = "nw" /\ at' = [at EXCEPT ![i] = "n"]
Apart == \A i, j \in Ids : at[i] # "e" \/ at[j] # "w"
====
"""

# Statuses that need escapes in the support file.
LABELS = r"""---- MODULE Labels ----
CONSTANT Ids
VARIABLE st
Bounds == st \in [Ids -> {"a b", "a\"b", "a\\b", "a/b"}]
Init == st = [i \in Ids |-> "a b"]
Next == \E i \in Ids : \/ st[i] = "a b" /\ st' = [st EXCEPT ![i] = "a\"b"]
                       \/ st[i] = "a\"b" /\ st' = [st EXCEPT ![i] = "a\\b"]
====
"""

# A chain of definitions, each nine negations of the one before: N67 nests
# 603 deep.
DEEP = (
    "---- MODULE Deep ----\nCONSTANT Ids\nVARIABLE st\n"
    'Bounds == st \\in [Ids -> {"a"}]\nInit == st = [i \\in Ids |-> "a"]\nNext == UNCHANGED st\n'
    'N0 == \\A i \\in Ids : st[i] = "a"\n'
    + "".join(f"N{i + 1} == ~~~~~~~~~N{i}\n" for i in range(67))
    + "====\n"
)

MODULES = {
    "Crew": CREW,
    "Pair": PAIR,
    "Std": STD,
    "Machines": MACHINES,
    "Arm": ARM,
    "Wheel": WHEEL,
    "Labels": LABELS,
    "Deep": DEEP,
    "TCommit": {"file": TCOMMIT},
    # check_transaction_commit.py's edit: a commit needs every manager prepared.
    "NoCommit": {"file": TCOMMIT, "name": "TCommit",
                 "replace": ["THEOREM TCSpec", 'NoCommit == \\A r \\in RM : rmState[r] # "committed"\nTHEOREM TCSpec']},
}


def crew(init="StartState", step="Step", invariants="Bounds Safe", ids="{a,b,c}", deadlock="FALSE"):
    return (f"CONSTANTS CrewIds={ids} Chief=a\nINIT {init}\nNEXT {step}\n"
            f"INVARIANTS {invariants}\nCHECK_DEADLOCK {deadlock}\n")


def crew_spec(name, invariants="Bounds Safe"):
    return f"CONSTANTS CrewIds={{a,b,c}} Chief=a\nSPECIFICATION {name}\nINVARIANTS {invariants}\nCHECK_DEADLOCK FALSE\n"


def owners(prefix, count, first=1):
    return "{" + ", ".join(f"{prefix}{first + i}" for i in range(count)) + "}"


def tcommit(count, extra=""):
    return (f"CONSTANT RM = {owners('r', count)}\nINVARIANTS TCTypeOK TCConsistent\n"
            f"SPECIFICATION TCSpec\nCHECK_DEADLOCK FALSE\n{extra}")


def machines(count, invariants="TypeInvariant", deadlock=""):
    return f"CONSTANT Ids = {owners('m', count)}\nINIT Init NEXT Next INVARIANTS {invariants}\n{deadlock}"


def simple(constants, invariants="Bounds", init="Init", step="Next", deadlock="CHECK_DEADLOCK FALSE"):
    return f"CONSTANTS {constants}\nINIT {init}\nNEXT {step}\nINVARIANTS {invariants}\n{deadlock}\n"


# Document patches: what no configuration reaches, or what the exporter
# refuses before the occupancy engine sees it.
def patch_all(doc, keys):
    if "format" in keys:
        doc["format"] = "dive-orbit-proof-input-v2"
    if "symmetry" in keys:
        doc["symmetry"] = {"atoms": ["a", "b"], "maps": [[1, 0]]}
    if "constraints" in keys:
        doc["constraints"] = [doc["init"]]
    if "assumptions" in keys:
        doc["assumptions"] = [["", doc["init"]]]
    if "overrides" in keys:
        doc["overrides"] = {"0": {"model": "a"}}


def patches(*keys):
    return lambda doc: patch_all(doc, keys)


def specification(name):
    def patch(doc):
        doc["specification"] = name
    return patch


def constant(position, value):
    def patch(doc):
        doc["constants"][position] = value
    return patch


def double_type(doc):
    doc["invariants"].append(list(doc["invariants"][0]))


BIG = 1_000_000
# (id, module, cfg, type invariant, patch, search limits). A limit of None
# stands for the number of occupancies and -1 for one fewer.
CASES = [
    # check_occupancy.py and installed-smoke.py
    ("crew", "Crew", crew(), "Bounds", None, [BIG, 1, None, -1]),
    ("crew-two-inits", "Crew", crew(init="Mixed"), "Bounds", None, [BIG, 1, 2]),
    ("crew-one-init", "Crew", crew(init="Empty"), "Bounds", None, [BIG]),
    ("crew-once", "Crew", crew(init="Empty", step="Once"), "Bounds", None, [BIG]),
    ("crew-no-busy", "Crew", crew(invariants="Bounds Safe NoBusy"), "Bounds", None, [BIG, 2]),
    ("crew-breaking", "Crew", crew(step="Breaking"), "Bounds", None, [BIG]),
    ("crew-dead", "Crew", crew(step="Dead", deadlock="TRUE"), "Bounds", None, [BIG]),
    ("crew-dead-unchecked", "Crew", crew(step="Dead"), "Bounds", None, [BIG]),
    ("crew-deadlock-later", "Crew", crew(step="Breaking", invariants="Bounds", deadlock="TRUE"), "Bounds", None, [BIG]),
    ("crew-empty", "Crew", crew(ids="{}"), "Bounds", None, [BIG]),
    ("crew-empty-dead", "Crew", crew(ids="{}", step="Breaking", deadlock="TRUE"), "Bounds", None, [BIG]),
    ("crew-one", "Crew", crew(ids="{a}"), "Bounds", None, [BIG]),
    ("crew-seven", "Crew", crew(ids=owners("c", 7)), "Bounds", None, [BIG]),
    ("crew-pairs", "Crew", crew(invariants="Bounds Pairs Safe"), "Bounds", None, [BIG]),
    ("crew-some-idle", "Crew", crew(invariants="SomeIdle Bounds"), "Bounds", None, [BIG]),
    ("crew-some-idle-empty", "Crew", crew(ids="{}", invariants="SomeIdle Bounds"), "Bounds", None, [BIG]),
    ("crew-calm", "Crew", crew(invariants="Bounds Calm"), "Bounds", None, [BIG]),
    ("crew-forms", "Crew", crew(step="Forms"), "Bounds", None, [BIG]),
    ("crew-quiet", "Crew", crew(step="Quiet"), "Bounds", None, [BIG]),
    ("crew-spec", "Crew", crew_spec("Spec"), "Bounds", None, [BIG]),
    ("crew-spec-tuple", "Crew", crew_spec("SpecTuple"), "Bounds", None, [BIG]),
    ("crew-spec-vars", "Crew", crew_spec("SpecVars"), "Bounds", None, [BIG]),
    ("crew-256-branches", "Crew", crew(step="Branches256"), "Bounds", None, [BIG]),
    ("crew-small-guard", "Crew", crew(step="NSmall"), "Bounds", None, [BIG]),
    ("machines", "Machines", machines(2), "TypeInvariant", None, [BIG]),
    ("machines-all-off", "Machines", machines(2, "TypeInvariant AllOff"), "TypeInvariant", None, [BIG]),
    ("machines-deadlock", "Machines", machines(2, deadlock="CHECK_DEADLOCK TRUE\n"), "TypeInvariant", None, [BIG]),
    ("machines-315", "Machines", machines(315, "TypeInvariant SomeOff"), "TypeInvariant", None, [BIG]),
    ("machines-316", "Machines", machines(316, "TypeInvariant SomeOff"), "TypeInvariant", None, [BIG, 316]),
    ("arm", "Arm", "CONSTANT Id={p,q,r}\nINIT Start NEXT Step INVARIANTS Bounds Safe\nCHECK_DEADLOCK FALSE\n",
     "Bounds", None, [BIG]),
    ("arm-one", "Arm", "CONSTANT Id={p}\nINIT Start NEXT Step INVARIANTS Bounds Safe\nCHECK_DEADLOCK FALSE\n",
     "Bounds", None, [BIG]),
    ("wheel", "Wheel", simple("Ids={a,b,c,d,e}"), "Bounds", None, [BIG, None, -1]),
    ("wheel-apart", "Wheel", simple("Ids={a,b,c}", "Bounds Apart"), "Bounds", None, [BIG]),
    ("wheel-2000", "Wheel", simple("Ids=" + owners("w", 2000)), "Bounds", None, [3000]),
    ("labels", "Labels", simple("Ids={a,b}"), "Bounds", None, [BIG]),
    *((f"tcommit-{n}", "TCommit", tcommit(n), "TCTypeOK", None, [BIG]) for n in range(6)),
    ("tcommit-no-commit", "NoCommit", tcommit(3, "INVARIANT NoCommit\n"), "TCTypeOK", None, [BIG]),
    ("tcommit-8192", "TCommit", tcommit(8192), "TCTypeOK", None, [1000]),
    ("tcommit-8193", "TCommit", tcommit(8193), "TCTypeOK", None, [BIG]),
    # The document, in the order the checks are made.
    ("doc-format", "Crew", crew(), "Bounds",
     patches("format", "symmetry", "constraints", "assumptions", "overrides"), []),
    ("doc-symmetry", "Crew", crew(), "Bounds", patches("symmetry", "constraints", "assumptions", "overrides"), []),
    ("doc-constraint", "Crew", crew(), "Bounds", patches("constraints", "assumptions", "overrides"), []),
    ("doc-assume", "Crew", crew(), "Bounds", patches("assumptions", "overrides"), []),
    ("doc-override", "Crew", crew(), "Bounds", patches("overrides"), []),
    ("two-tables", "Pair", simple("Ids={a}"), "Bounds", None, []),
    ("type-not-configured", "Crew", crew(), "Safer", None, []),
    ("type-configured-twice", "Crew", crew(), "Bounds", double_type, []),
    # The table type.
    ("type-not-membership", "Crew", crew(invariants="TNotIn"), "TNotIn", None, []),
    ("type-not-the-table", "Crew", crew(invariants="TNotVar"), "TNotVar", None, []),
    ("type-not-a-function-set", "Crew", crew(invariants="TNotFcnSet"), "TNotFcnSet", None, []),
    ("type-domain", "Crew", crew(invariants="TDomain"), "TDomain", None, []),
    ("type-scalar-domain", "Crew", crew(invariants="TScalar"), "TScalar", None, []),
    ("type-unbound-domain", "Crew", crew(), "Bounds", constant(0, {"unbound": "CrewIds"}), []),
    ("type-two-field-domain", "Crew", crew(), "Bounds", constant(0, {"set": [], "extra": 1}), []),
    ("type-integer-owners", "Crew", crew(ids="{1,2}"), "Bounds", None, []),
    ("type-typed-owners", "Crew", crew(ids="{a_1,a_2}"), "Bounds", None, []),
    ("type-mixed-owners", "Crew", crew(), "Bounds", constant(0, {"set": [{"model": "a"}, {"model": "b", "t": 1}]}), []),
    ("type-repeated-owner", "Crew", crew(), "Bounds", constant(0, {"set": [{"model": "a"}, {"model": "a"}]}), []),
    ("type-range", "Crew", crew(invariants="TRange"), "TRange", None, []),
    ("type-number-status", "Crew", crew(invariants="TNum"), "TNum", None, []),
    ("type-no-status", "Crew", crew(invariants="TEmpty"), "TEmpty", None, []),
    ("type-nine-statuses", "Crew", crew(invariants="TNine"), "TNine", None, []),
    ("type-repeated-status", "Crew", crew(invariants="TTwice"), "TTwice", None, []),
    # The specification.
    ("spec-missing", "Crew", crew(), "Bounds", specification("Missing"), []),
    ("spec-not-a-junction", "Crew", crew(), "Bounds", specification("Bounds"), []),
    ("spec-disjunction", "Crew", crew(), "Bounds", specification("StartState"), []),
    ("spec-fair", "Crew", crew(), "Bounds", specification("SpecFair"), []),
    ("spec-other-init", "Crew", crew(), "Bounds", specification("SpecEmpty"), []),
    ("spec-not-always", "Crew", crew(), "Bounds", specification("SpecSafe"), []),
    ("spec-not-a-step", "Crew", crew(), "Bounds", specification("SpecAlways"), []),
    ("spec-other-next", "Crew", crew(), "Bounds", specification("SpecOnce"), []),
    ("spec-pair-subscript", "Crew", crew(), "Bounds", specification("SpecPair"), []),
    # The initial predicate.
    ("init-not-equality", "Crew", crew(init="INotEq"), "Bounds", None, []),
    ("init-flipped", "Crew", crew(init="IFlipped"), "Bounds", None, []),
    ("init-tuple", "Crew", crew(init="ITuple"), "Bounds", None, []),
    ("init-groups", "Crew", crew(init="IGroups"), "Bounds", None, []),
    ("init-partial", "Crew", crew(init="IPartial"), "Bounds", None, []),
    ("init-tuple-binder", "Crew", crew(init="ITupleBinder"), "Bounds", None, []),
    ("init-three", "Crew", crew(init="IThree"), "Bounds", None, []),
    ("init-two", "Crew", crew(init="ITwo"), "Bounds", None, []),
    ("init-unknown", "Crew", crew(init="IUnknown"), "Bounds", None, []),
    ("init-number", "Crew", crew(init="INum"), "Bounds", None, []),
    # The next-state action.
    ("next-fixed-owner", "Crew", crew(step="FixedOwner"), "Bounds", None, []),
    ("next-partial", "Crew", crew(step="Partial"), "Bounds", None, []),
    ("next-out-of-type", "Crew", crew(step="OutOfType"), "Bounds", None, []),
    ("next-nested", "Crew", crew(step="NNested"), "Bounds", None, []),
    ("next-forall", "Crew", crew(step="NForall"), "Bounds", None, []),
    ("next-pair", "Crew", crew(step="NPair"), "Bounds", None, []),
    ("next-twice", "Crew", crew(step="NTwice"), "Bounds", None, []),
    ("next-none", "Crew", crew(step="NNone"), "Bounds", None, []),
    ("next-subscript", "Crew", crew(step="NSub"), "Bounds", None, []),
    ("next-unchanged-other", "Crew", crew(step="NOther"), "Bounds", None, []),
    ("next-constructor", "Crew", crew(step="NCons"), "Bounds", None, []),
    ("next-no-owner", "Crew", crew(step="NNoOwner"), "Bounds", None, []),
    ("next-two-updates", "Crew", crew(step="NTwoUpdates"), "Bounds", None, []),
    ("next-base", "Crew", crew(step="NBase"), "Bounds", None, []),
    ("next-path", "Crew", crew(step="NPath"), "Bounds", None, []),
    ("next-chief", "Crew", crew(step="NChief"), "Bounds", None, []),
    ("next-disjunctive-guard", "Crew", crew(step="NDisj"), "Bounds", None, []),
    ("next-existential-guard", "Crew", crew(step="NExists"), "Bounds", None, []),
    ("next-nested-quantifier", "Crew", crew(step="NNestedQ"), "Bounds", None, []),
    ("next-primed-read", "Crew", crew(step="NPrimedRead"), "Bounds", None, []),
    ("next-set", "Crew", crew(step="NIn"), "Bounds", None, []),
    ("next-implies", "Crew", crew(step="NImplies"), "Bounds", None, []),
    ("next-subset", "Crew", crew(step="NSubset"), "Bounds", None, []),
    ("next-if", "Crew", crew(step="NIf"), "Bounds", None, []),
    ("next-let", "Crew", crew(step="NLet"), "Bounds", None, []),
    ("next-recursive", "Crew", crew(step="NRec"), "Bounds", None, []),
    ("next-higher-order", "Crew", crew(step="NHigher"), "Bounds", None, []),
    ("next-lazy-argument", "Crew", crew(step="NLazy"), "Bounds", None, []),
    ("next-standard", "Std", simple("Ids={a}", step="Finite"), "Bounds", None, []),
    ("next-257-branches", "Crew", crew(step="Branches257"), "Bounds", None, []),
    ("next-expansion", "Crew", crew(step="NExpand"), "Bounds", None, []),
    # Invariants other than the type.
    ("invariant-chief", "Crew", crew(invariants="Bounds ReadChief"), "Bounds", None, []),
    ("invariant-nested", "Crew", crew(invariants="Bounds INested"), "Bounds", None, []),
    ("invariant-deep", "Deep", simple("Ids={a}", "Bounds N67"), "Bounds", None, []),
    ("invariant-chain", "Deep", simple("Ids={a}", "Bounds N22 N23"), "Bounds", None, [BIG]),
]

# The files and the modules whose cases each holds.
FILES = {
    HERE / "occupancy-crew.json": ("Crew", "Pair", "Std"),
    HERE / "occupancy-models.json": ("Machines", "Arm", "Wheel", "Labels", "Deep", "TCommit", "NoCommit"),
}
# The model the support files are read against.
SUPPORT_MODEL = "tcommit-3"


# Roles the exporter binds for every module below.
DEFAULT_ROLES = {"Crew": ("StartState", "Step", "Bounds Safe"), "Std": ("Init", "Next", "Bounds")}
ROLES = re.compile(r"INIT (\w+)\nNEXT (\w+)\nINVARIANTS ([\w ]+)\n")


def run_exporter(exporter, folder, module, cfg):
    name, text = module, MODULES[module]
    if isinstance(text, dict):
        name, (old, new) = text.get("name", module), text.get("replace", ("", ""))
        text = (REPO / text["file"]).read_text()
        assert text.count(old) == 1 or not old
        text = text.replace(old, new)
    (folder / f"{name}.tla").write_text(text)
    (folder / "Model.cfg").write_text(cfg)
    return subprocess.run([exporter, f"{name}.tla", "Model.cfg"], cwd=folder, capture_output=True, text=True)


def export(exporter, folder, module, cfg):
    """The exported document and the digest of its line. The exporter binds
    and evaluates the roles, so it refuses some of the models whose refusal
    by the occupancy engine is wanted here; those are exported with the
    module's default roles and the roles are then pointed at the definitions
    the configuration names."""
    process = run_exporter(exporter, folder, module, cfg)
    if not process.returncode:
        line = process.stdout.rstrip("\n")
        return json.loads(line), hashlib.sha256(line.encode()).hexdigest()
    named = ROLES.search(cfg)
    if named is None or module not in DEFAULT_ROLES:
        raise SystemExit(f"exporter refused {module}: {process.stderr.strip()}\n{cfg}")
    init, step, invariants = DEFAULT_ROLES[module]
    base = ROLES.sub(f"INIT {init}\nNEXT {step}\nINVARIANTS {invariants}\n", cfg)
    process = run_exporter(exporter, folder, module, base)
    if process.returncode:
        raise SystemExit(f"exporter refused {module}: {process.stderr.strip()}\n{base}")
    doc = json.loads(process.stdout)
    bodies = {d["name"]: d["body"] for d in doc["ir"]["defs"] if d["scope"] == "TopLevel"}
    doc["init"] = bodies[named[1]]
    doc["next"] = bodies[named[2]]
    doc["invariants"] = [[name, bodies[name]] for name in named[3].split()]
    return doc, None


def compact_owners(value):
    """{"owners": [prefix, first, count]} for a long regular owner set."""
    members = value.get("set") if isinstance(value, dict) and set(value) == {"set"} else None
    if not members or len(members) <= 16 or not all(isinstance(m, dict) and set(m) == {"model"} for m in members):
        return value
    names = [m["model"] for m in members]
    prefix = names[0].rstrip("0123456789")
    first = int(names[0][len(prefix):])
    if names != [f"{prefix}{first + i}" for i in range(len(names))]:
        return value
    return {"owners": [prefix, first, len(names)]}


def big_text(text):
    if len(text) <= 2000:
        return text
    return {"sha256": hashlib.sha256(text.encode()).hexdigest(), "len": len(text)}


def search(model, limit):
    """occupancy.check_model's exact search, without the trace validator."""
    if len(model.ids) > 8192:
        return [limit, None, None, ["unsupported", "exact search owner count exceeds 8192"]]
    try:
        row, trace = occupancy.search(model, limit)
    except occupancy.Budget as error:
        return [limit, None, None, ["stopped", str(error)]]
    return [limit, json.dumps(row), None if trace is None else big_text(json.dumps(trace)), None]


def verifies(model, closure):
    count = 1 << len(model.statuses)
    probes = [sorted(closure), [], list(range(count))]
    probes += [[1 << status] for status in range(len(model.statuses))]
    ordered = sorted(closure)
    probes += [sorted(closure - {mask}) for mask in (ordered if count <= 16 else ordered[:3] + ordered[-2:])]
    if count <= 16:
        rng = random.Random(len(model.ids) * 131 + count)
        probes += [sorted(rng.sample(range(count), rng.randrange(count + 1))) for _ in range(6)]
    seen, result = set(), []
    for probe in probes:
        if tuple(probe) not in seen:
            seen.add(tuple(probe))
            result.append([probe, occupancy_predicate.verify(model, set(probe))])
    return result


def store(model, masks):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "support.json"
        occupancy_predicate.store(path, model, masks)
        return path.read_bytes().decode("utf-8")


def answer(doc, type_name, limits):
    try:
        model = PopulationSource(doc, type_name)
    except Unsupported as error:
        return {"refusal": str(error)}, None
    except RecursionError:
        # occupancy.main reports it this way.
        return {"stopped": "bound expression nesting limit"}, None
    count = 1 << len(model.statuses)

    def digit(status):
        return "-" if status is None else str(status)

    tables = [" ".join(digit(a) + digit(b) + str(n) for a, b, n in model.tables[mask]) for mask in range(count)]
    violations = {str(mask): ending.get("name") for mask, ending in sorted(model.violations.items())}
    ids = model.ids
    if len(ids) > 16:
        ids = compact_owners({"set": [{"model": name} for name in ids]})
    searches = []
    for limit in limits:
        if limit is None or limit == -1:
            complete = json.loads(search(model, BIG)[1])
            limit = complete["occupancies"] + (limit or 0)
        searches.append(search(model, limit))
    closure = occupancy_predicate.closure(model)
    return {
        "source": [model.name, ids, model.statuses, model.initial, model.invariants, tables, violations],
        "searches": searches,
        "closure": sorted(closure),
        "verifies": verifies(model, closure),
        "store": store(model, closure),
    }, model


def models(exporter):
    """One document per file of FILES, and every admitted model by case id."""
    documents = {path: {"modules": {}, "defaults": {}, "cases": []} for path in FILES}
    sources = {}
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        for ident, module, cfg, type_name, patch, limits in CASES:
            document = documents[next(path for path, names in FILES.items() if module in names)]
            doc, digest = export(exporter, folder, module, cfg)
            if digest is None:
                print("roles patched:", ident, file=sys.stderr)
            if patch is not None:
                patch(doc)
                digest = None
            expect, model = answer(doc, type_name, limits)
            sources[ident] = model
            del doc["ir"]
            doc["constants"] = [compact_owners(value) for value in doc["constants"]]
            document["modules"][module] = MODULES[module]
            default = document["defaults"].setdefault(module, doc)
            changed = {key: value for key, value in doc.items() if default[key] != value}
            document["cases"].append([ident, module, type_name, changed, digest, expect])
    return documents, sources


def run_of(data, repeat=1):
    """[text, repeat] with one character per byte, or [hex, repeat, "hex"]
    when that is shorter."""
    text = data.decode("latin-1")
    if len(json.dumps(text)) <= 2 * len(data) + 8:
        return [text, repeat]
    return [data.hex(), repeat, "hex"]


def runs(*parts):
    """Bytes as runs."""
    return [run_of(part) if isinstance(part, bytes) else run_of(*part) for part in parts]


def expand(parts):
    return b"".join((bytes.fromhex(run[0]) if len(run) == 3 else run[0].encode("latin-1")) * run[1] for run in parts)


def support_inputs(model):
    statuses = model.statuses
    good = {"format": occupancy_predicate.FORMAT, "statuses": statuses, "masks": [1, 3, 10]}

    def doc(**changes):
        return json.dumps({**good, **changes}).encode()

    text = json.dumps(good, separators=COMPACT)
    raw = text.encode()
    reverse = statuses[::-1]
    inputs = [
        runs(raw), runs(raw + b"\n"), runs(b" \t\r\n" + raw + b" \n\t\r"), runs(doc()),
        runs(doc(masks=[])), runs(doc(masks=list(range(16)))), runs(doc(masks=list(range(17)))),
        runs(doc(masks=[True])), runs(doc(masks=[1, 1])), runs(doc(masks=[16])), runs(doc(masks=[-1])),
        runs(doc(masks=[1.0])), runs(doc(masks=["1"])), runs(doc(masks=[None])), runs(doc(masks=[[1]])),
        runs(doc(masks={"1": 1})), runs(doc(masks=7)), runs(doc(masks=[0, 15])),
        runs(raw.replace(b"[1,3,10]", b"[-0,3]")), runs(raw.replace(b"[1,3,10]", b"[0,-0]")),
        runs(raw.replace(b"[1,3,10]", b"[1e0]")), runs(raw.replace(b"[1,3,10]", b"[NaN]")),
        runs(raw.replace(b"[1,3,10]", b"[Infinity,-Infinity]")),
        runs(raw.replace(b"[1,3,10]", b"[18446744073709551616]")),
        runs(raw.replace(b"[1,3,10]", b"[340282366920938463463374607431768211456,1]")),
        runs(doc(statuses=reverse)), runs(doc(statuses=reverse, masks=[1, 2, 4, 8, 5])),
        runs(doc(statuses=statuses[1:] + statuses[:1], masks=[1, 9])),
        runs(doc(statuses=["??"])), runs(doc(statuses=statuses[:-1])), runs(doc(statuses=statuses + ["x"])),
        runs(doc(statuses=statuses[:-1] + [statuses[0]])), runs(doc(statuses=statuses[:-1] + ["x"])),
        runs(doc(statuses=statuses[:-1] + [1])), runs(doc(statuses=statuses[:-1] + [[statuses[-1]]])),
        runs(doc(statuses="working")), runs(doc(statuses={s: 1 for s in statuses})),
        runs(doc(statuses=[s.upper() for s in statuses])),
        runs(raw.replace(b"working", b"work\\u0069ng")), runs(raw.replace(b"working", b"work\\ud83d\\ude00")),
        runs(raw.replace(b"working", b"work\\ud83d")), runs(raw.replace(b"working", b"w\\/\\b\\f\\n\\r\\t\\\"\\\\")),
        runs(doc(format="dive-occupancy-support-v2")), runs(doc(format=1)), runs(doc(format=None)),
        runs(doc(extra=1)), runs(json.dumps({k: v for k, v in good.items() if k != "masks"}).encode()),
        runs(json.dumps({"format": good["format"]}).encode()), runs(b"{}"), runs(b"[]"), runs(b"null"),
        runs(b"true"), runs(b"false"), runs(b"0"), runs(b"-0"), runs(b"1.5"), runs(b'"text"'), runs(b"NaN"),
        runs(b"Infinity"), runs(b"-Infinity"), runs(b"[" + raw + b"]"),
        runs(raw[:-1] + b',"masks":[1]}'), runs(raw[:-1] + b',"format":"x"}'),
        runs(b'{"a":{"b":1,"b":2}'), runs(b'{"a":{"b":1,"b":2},'), runs(b'[{"a":1,"a":2}, {'),
        runs(b'{"a":1,"\\u0061":2}'), runs(b'{"\\ud800":1,"\\ud800":2}'), runs(b'{"\\ud800":1,"\\udc00":2}'),
        runs(b""), runs(b" "), runs(b" \n"), runs(b"\n\n  x"), runs(b"[\n\n  x"), runs(b"1 2"), runs(b"[1 2]"),
        runs(b"[1,]"), runs(b"[,1]"), runs(b"[1,,2]"), runs(b"["), runs(b"[1"), runs(b"[1,"), runs(b"]"),
        runs(b"{"), runs(b'{"a"'), runs(b'{"a":'), runs(b'{"a":1'), runs(b'{"a":1,'), runs(b'{"a":1,}'),
        runs(b'{"a" 1}'), runs(b"{1}"), runs(b"{,}"), runs(b'{"a":1 "b":2}'), runs(b"}"), runs(b'{"a":}'),
        runs(b"[1\r\n,\r\n}"), runs(b'{\n"a"\n:\n[\n1\n,\n]}'), runs(b"-"), runs(b"--1"), runs(b"-a"),
        runs(b"+1"), runs(b".5"), runs(b"1."), runs(b"1.e5"), runs(b"1e"), runs(b"1e+"), runs(b"1e5"),
        runs(b"1E-5"), runs(b"1e+5x"), runs(b"[1e]"), runs(b"[1e+]"), runs(b"[1.]"), runs(b"[1.5e]"),
        runs(b"[0e0]"), runs(b"01"), runs(b"[00]"), runs(b"[-01]"), runs(b"0x10"), runs(b"1_0"),
        runs(b"nul"), runs(b"nulll"), runs(b"[nul]"), runs(b"tru"), runs(b"fals"), runs(b"[true,false,null]"),
        runs(b"Na"), runs(b"Infinit"), runs(b"-Infinit"), runs(b"-Infinityx"), runs(b"[-Infinity]"),
        runs(b"-NaN"), runs(b"None"), runs(b"'a'"),
        runs(b'"'), runs(b'"a'), runs(b'"\\'), runs(b'"\\"'), runs(b'"\\x"'), runs(b'"\\u'), runs(b'"\\u"'),
        runs(b'"\\u12'), runs(b'"\\u123"'), runs(b'"\\u1234'), runs(b'"\\u1234"'), runs(b'"\\uzzzz"'),
        runs(b'"\\u12g4" '), runs(b'"\\uD83D\\uDE00"'), runs(b'"\\ud83d\\ude0"'), runs(b'"\\ud83d\\ude0g" '),
        runs(b'"\\ud800\\uzzzz" '), runs(b'"\\ud800\\u0041"'), runs(b'"\\ud800\\ud800\\udc00"'),
        runs(b'"\\udc00\\ud800"'), runs(b'"\\ud800x"'), runs(b'"\\ud800\\n"'), runs(b'"\\ud83d\\ude00'),
        runs(b'["\\ud83d\\ude00]'), runs(b'"a\nb"'), runs(b'"a\tb"'), runs(b'"a\x00b"'), runs(b'"a\x1fb"'),
        runs(b'"a\x7fb"'), runs(b'["a", "b\n"]'), runs(b'"\xc3\xa9"'), runs(b'["\xc3\xa9", x]'),
        runs(b'["\xf0\x9f\x98\x80", x]'), runs(b"\x0b1"), runs(b"\x0c1"), runs(b"\xc2\xa01"), runs(b"1\x00"),
        # Encodings json.loads detects.
        runs(b"\xef\xbb\xbf" + raw), runs(b"\xef\xbb\xbf\xef\xbb\xbf" + raw), runs(b"\xef\xbb\xbf"),
        runs(b"\xef\xbb\xbf\xff"), runs(b"\xef\xbb"), runs(b"\xef\xbb\xbf[\n\xff"),
        runs(text.encode("utf-16")), runs(text.encode("utf-16-le")), runs(text.encode("utf-16-be")),
        runs(b"\xfe\xff" + text.encode("utf-16-be")), runs(text.encode("utf-32")),
        runs(text.encode("utf-32-le")), runs(text.encode("utf-32-be")),
        runs(b"\x00\x00\xfe\xff" + text.encode("utf-32-be")), runs(text.encode("utf-16") + b"\x00"),
        runs(text.encode("utf-16-le") + b"]"), runs(text.encode("utf-16-be")[:-1]),
        runs(text.encode("utf-32-le") + b"\x00"), runs(text.encode("utf-32-be") + b"\x00\x00"),
        runs(text.encode("utf-32") + b"\x00\x00\x00"), runs(text.encode("utf-32-le")[:-2]),
        runs('["\U0001f600", x]'.encode("utf-16-le")), runs('["\U0001f600", x]'.encode("utf-16-be")),
        runs('["\U0001f600", x]'.encode("utf-32-le")), runs('["é\n", x]'.encode("utf-16")),
        runs(b"\xff\xfe"), runs(b"\xfe\xff"), runs(b"\xff\xfe\x00\x00"), runs(b"\x00\x00\xfe\xff"),
        runs(b"\xff\xfe1\x00\x00"), runs(b"\xff\xfe\x00\xd8"), runs(b"\xfe\xff\xdc\x00"),
        runs(b"\xff\xfe\x00\xd8\x00"), runs(b"\xff\xfe[\x00\x00\xd8]\x00A"), runs(b"\xff\xfe[\x00\x00\xdc\x00\xd8]\x00"),
        runs(b"\xff\xfe\x3d\xd8\x00\xde"), runs(b"\xff\xfe\x00\xde\x3d\xd8"), runs(b"\xff\xfe\xff\xfe1\x00"),
        runs(b"1\x00\x00\x00\x00\x00\x11\x00"), runs(b"1\x00\x00\x00\x00"), runs(b"1\x00\x00\x00\x00\x00"),
        runs(b"1\x00\x00\x00\x00\x00\x00"), runs(b"\xff\xfe\x00\x00\x00\x00\x11\x00"),
        runs(b"\x00\x00\xfe\xff\x00\x00\xd8\x00"), runs(b"\x00\x00\xfe\xff\x00\x11\x00\x00"),
        runs(b"\x00\x00\xfe\xff\xff\xff\xff\xff"), runs(b"\x00\x00\x00[\x00\x00\x00]"),
        runs(b"\x00\x00\x00[\x00\x00\x00]\x00"), runs(b"\x00\x00\x00"), runs(b"\x00\x00\x00\x00"),
        runs(b"\x00\x00"), runs(b"\x00"), runs(b"1\x00"), runs(b"\x001"), runs(b"1\x002\x00"),
        runs(b"\x001\x002"), runs(b"[\x00]\x00\x00\x00"), runs(b"[\x00]\x00 \x00"), runs(b"[\x00\x00]"),
        runs(b"[\x00]"), runs(b"\x00[\x00]"), runs(b"\x00[\x00]\x00"), runs(b"[\x00\x00\x00]"),
        runs(b"[\x00\x00\x00]\x00\x00\x00"), runs(b"[\x00\x00\x00]\x00\x00"), runs(b"[\x00\x00\x00\xff\xff\xff\xff"),
        runs(b"\x00[\xd8\x00\x00]"), runs(b"\x00[\xd8\x3d\xde\x00\x00]"),
        # UTF-8 that is not.
        runs(b"\xff"), runs(b"\x80"), runs(b"\xc0\x80"), runs(b"\xc1\xbf"), runs(b"\xc2"), runs(b"\xc2 "),
        runs(b"\xdf\xc0"), runs(b"[\xe0"), runs(b"\xe0\x80\x80"), runs(b"\xe0\xa0"), runs(b"\xe0\xa0 "),
        runs(b"\xe1\x80"), runs(b"\xe1 \x80"), runs(b"\xe1\x80 "), runs(b"\xed\x9f\xbf"),
        runs(b"\xed\xa0\x80"), runs(b'"\xed\xa0"'), runs(b"\xed\xa0"), runs(b'"\xed\xa0\x80"'),
        runs(b'"\xed\xbf\xbf\xed\xa0\x80"'), runs(b'"\xed\xa0\x80\xed\xb0\x80"'), runs(b"\xed\xa0 "),
        runs(b'{"\xed\xa0\x80":1,"\\ud800":2}'), runs(b"\xee\x80"), runs(b"\xef\xbf\xbe"),
        runs(b"\xf0\x80\x80\x80"), runs(b"\xf0\x90"), runs(b"\xf0\x90\x80"), runs(b"\xf0\x90 \x80"),
        runs(b"\xf0\x90\x80 "), runs(b"\xf0\x90\x80\x80"), runs(b"\xf0 "), runs(b"[1,\xf0"),
        runs(b"\xf4\x8f\xbf\xbf"), runs(b"\xf4\x90\x80\x80"), runs(b"\xf4\x90"), runs(b"\xf5\x80\x80\x80"),
        runs(b"\xf8\x88\x80\x80\x80"), runs(b"[1, 2\n, \xe9]"), runs(b'"\xe9"'),
        # Sizes.
        runs((b" ", occupancy_predicate.MAX_BYTES - len(raw)), raw),
        runs((b" ", occupancy_predicate.MAX_BYTES - len(raw) + 1), raw),
        runs((b"x", occupancy_predicate.MAX_BYTES + 1)),
        runs((b"1", 8000)), runs((b"1", 8001)), runs(b"-", (b"1", 8000)), runs(b"-", (b"9", 9000)),
        runs(b"[", (b"1", 8001), b","), runs(b"[1", (b"0", 7999), b".5, x"), runs(b"[1e", (b"9", 9000), b", x"),
        runs((b"[", 100), (b"]", 100)), runs((b"[", 991), (b"]", 991)), runs((b"[", 992), (b"]", 992)),
        runs((b"[", 991), b"x"), runs((b"[", 992), b"x"), runs((b"[", 1600), b"0", (b"]", 1600)),
        runs((b'{"a":', 991), b"1", (b"}", 991)), runs((b'{"a":', 992), b"1", (b"}", 992)),
        runs((b'[{"a":', 495), b"[[]]", (b"}]", 495)), runs((b'[{"a":', 495), b"[[[]]]", (b"}]", 495)),
        runs((b"[", 200_000)),
    ]
    # Damaged copies of a good file.
    rng = random.Random(1409)
    pieces = [b'"', b"\\", b"{", b"}", b"[", b"]", b",", b":", b"-", b"e", b".", b"u", b"0", b"7", b"\n", b" ",
              b"\x00", b"\x1f", b"\x80", b"\xc3", b"\xed", b"\xf0", b"\xff", b"\\u12", b"\\ud83d", b"\\ude00",
              b"\\n", b"\\x", b"null", b"NaN", b"1e5", b"\xed\xa0\x80", b"\xc3\xa9", b"\xef\xbb\xbf"]
    bases = [raw, raw, raw, doc(statuses=reverse), text.encode("utf-16"), text.encode("utf-16-be"),
             text.encode("utf-32-le"), b"\xef\xbb\xbf" + raw]
    for _ in range(150):
        damaged = bytearray(rng.choice(bases))
        for _ in range(rng.choice((1, 1, 1, 2, 3))):
            at = rng.randrange(len(damaged) + 1)
            kind = rng.randrange(5)
            if kind == 0:
                del damaged[at:at + rng.randrange(1, 6)]
            elif kind == 1:
                damaged[at:at] = rng.choice(pieces)
            elif kind == 2:
                damaged[at:at + 1] = rng.choice(pieces)
            elif kind == 3:
                del damaged[at:]
            else:
                end = min(len(damaged), at + rng.randrange(1, 12))
                damaged[end:end] = damaged[at:end]
        inputs.append(runs(bytes(damaged)))
    return [parts for position, parts in enumerate(inputs) if parts not in inputs[:position]]


def check_model(model, inputs, folder):
    """occupancy.check_model's call of occupancy_predicate.load."""
    cases = []
    path = folder / "support.json"
    for parts in inputs:
        path.write_bytes(expand(parts))
        try:
            found = sorted(occupancy_predicate.load(path, model))
        except (ValueError, UnicodeError) as error:
            found = str(error)
        cases.append([parts, found])
    return cases


def run(model, inputs, folder):
    return check_model(model, inputs, folder)


def main():
    """Returns the files' text. occupancy_predicate.load is called at the
    interpreter stack depth of the worker (module, main, run, check_model),
    which is where its recursion limit puts the nesting limit."""
    assert sys.version_info[:2] == (3, 11), "the worker runs on CPython 3.11"
    # occupancy.main raises the interpreter's integer limit to this.
    if 0 < sys.get_int_max_str_digits() < 8_000:
        sys.set_int_max_str_digits(8_000)
    arguments = sys.argv[1:]
    exporter = REPO / "target" / "release" / "examples" / "symbolic_input"
    if "--exporter" in arguments:
        exporter = Path(arguments[arguments.index("--exporter") + 1]).resolve()
    documents, sources = models(exporter)
    model = sources[SUPPORT_MODEL]
    with tempfile.TemporaryDirectory() as folder:
        cases = run(model, support_inputs(model), Path(folder))
    texts = {path: render(document) for path, document in documents.items()}
    texts[SUPPORT] = render({"model": SUPPORT_MODEL, "cases": cases})
    return arguments, texts


def render(document):
    lines = ["{"]
    keys = list(document)
    for key in keys:
        value = document[key]
        last = key == keys[-1]
        if key == "cases":
            lines.append('"cases":[')
            lines += [json.dumps(case, separators=COMPACT) + ("," if case is not value[-1] else "") for case in value]
            lines.append("]" if last else "],")
        else:
            lines.append(json.dumps(key) + ":" + json.dumps(value, separators=COMPACT) + ("" if last else ","))
    lines.append("}")
    return "\n".join(lines) + "\n"


arguments, texts = main()
if "--check" in arguments:
    stale = [path.name for path, text in texts.items() if path.read_text() != text]
    if stale:
        sys.exit("stale: " + ", ".join(stale) + " (run make_occupancy.py)")
else:
    for path, text in texts.items():
        path.write_text(text)
for path, text in texts.items():
    print(f"{path.name}: {len(text)} bytes")
