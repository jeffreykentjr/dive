#!/usr/bin/env python3
"""Compare two probe streams and stop at the first unequal event. README.md defines the protocol.

    compare.py run [--left CMD] [--right CMD] [--mode self|port] [--base REF] [--slice NAME]... [--entry ID]...
    compare.py diff LEFT.jsonl RIGHT.jsonl [--through STAGE] [--optional]
    compare.py selftest [--entry ID]...
    compare.py list

`run` builds every corpus entry of corpus/*.toml in a work directory, exports
its revisions, runs both probe commands on the same request and compares the
streams as far as gates/*.toml require. Exit status: 0 agreement, 1 a
divergence or a port that is not where its gate says, 2 a harness failure.
"""

import argparse
import copy
from concurrent.futures import ThreadPoolExecutor
import functools
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
KINDS = ("source", "permuted", "property", "induction", "path", "whole")
LOCATED = ("refusal", "retry", "grow", "unported")
ENVELOPE = ("stage", "index", "entry", "kind", "revision", "attempt", "trial")


def release_dir():
    """Cargo's release directory: `$CARGO_TARGET_DIR/release` when it is set, as cargo builds there."""
    target = os.environ.get("CARGO_TARGET_DIR")
    return (Path(target).resolve() if target else REPO / "target") / "release"


class Harness(Exception):
    """The comparison could not be made."""


def load_tables(folder):
    for path in sorted((HERE / folder).glob("*.toml")):
        yield path, tomllib.loads(path.read_text())


def load_corpus():
    entries = {}
    for path, table in load_tables("corpus"):
        for entry in table.get("entry", []):
            if entry["id"] in entries:
                raise Harness(f"{path.name}: duplicate corpus entry {entry['id']}")
            if entry["kind"] not in KINDS:
                raise Harness(f"{path.name}: {entry['id']} has unknown kind {entry['kind']}")
            entries[entry["id"]] = {**entry, "slice": path.stem}
    return entries


def load_gates():
    """The stage order and every gate, from all gate files."""
    order, added, gates, mutations = [], [], [], []
    for path, table in load_tables("gates"):
        order.extend(table.get("order", []))
        added.extend((path, stage) for stage in table.get("stage", []))
        gates.extend({**gate, "slice": path.stem} for gate in table.get("gate", []))
        mutations.extend(table.get("mutation", []))
    return {name: rank for rank, name in enumerate(stage_order(order, added))}, gates, mutations


def stage_order(order, added):
    """The base order with every `[[stage]]` inserted after the stage it names, whichever file declares that one."""
    order, waiting = list(order), list(added)
    while waiting:
        ready = [item for item in waiting if item[1]["after"] in order]
        if not ready:
            path, stage = waiting[0]
            declared = {item[1]["name"] for item in waiting}
            fault = "is in a cycle with" if stage["after"] in declared else "follows undeclared"
            raise Harness(f"{path.name}: stage {stage['name']} {fault} {stage['after']}")
        for item in ready:
            order.insert(order.index(item[1]["after"]) + 1, item[1]["name"])
            waiting.remove(item)
    if len(set(order)) != len(order):
        raise Harness("a stage is declared twice in gates/*.toml")
    return order


def gates_of(entry, gates, mode, slices=()):
    """The gates of `mode` that name this entry, from the given slices or from all."""
    for gate in gates:
        if gate.get("mode", "port") != mode or (slices and gate["slice"] not in slices):
            continue
        if "kinds" in gate and entry["kind"] not in gate["kinds"]:
            continue
        if any(fnmatchcase(entry["id"], pattern) for pattern in gate["entries"]):
            yield gate


def required_through(entry, gates, ranks, mode):
    """The last stage the oracle must agree with itself through, or None when no gate requires it."""
    best = None
    for gate in gates_of(entry, gates, mode):
        if gate["through"] not in ranks:
            raise Harness(f"gates/{gate['slice']}.toml: undeclared stage {gate['through']}")
        if best is None or ranks[gate["through"]] > ranks[best]:
            best = gate["through"]
    return best


# A port gate names a position in the oracle's stream of an entry: the last
# event of a stage in one segment, or a count of events.

SEGMENT = ("revision", "attempt", "trial")


def located(event):
    return event.get("at") if event["stage"] in LOCATED else event["stage"]


def gate_text(gate):
    if "events" in gate:
        return f"events = {gate['events']}"
    words = [f"through = \"{gate['through']}\""]
    words += [f"{key} = {json.dumps(gate[key])}" for key in (*SEGMENT, "kind", "index") if key in gate]
    return ", ".join(words)


def gate_position(gate, oracle, ranks):
    """How many events of the oracle's stream a port gate requires the port to agree on."""
    origin = f"gates/{gate.get('slice', '?')}.toml"
    if "events" in gate:
        if not 0 < gate["events"] <= len(oracle):
            raise Harness(f"{origin}: {gate_text(gate)}, but the oracle's stream has {len(oracle)} events")
        return gate["events"]
    if gate.get("through") not in ranks:
        raise Harness(f"{origin}: undeclared stage {gate.get('through')}")
    if gate["through"] == "end":
        return len(oracle)
    where = {key: gate.get(key, 0) for key in SEGMENT}
    where.update({key: gate[key] for key in ("kind", "index") if key in gate})
    found = [number for number, event in enumerate(oracle) if located(event) == gate["through"]
             and all(event.get(key) == value for key, value in where.items())]
    if not found:
        raise Harness(f"{origin}: the oracle's stream has no event for {gate_text(gate)} "
                      f"(revision, attempt and trial are 0 unless given)")
    return found[-1] + 1


def port_requirement(entry, gates, oracle, ranks):
    """The furthest position any port gate gives this entry, as (events, gate), or (None, None)."""
    best = None, None
    for gate in gates_of(entry, gates, "port"):
        count = gate_position(gate, oracle, ranks)
        if best[0] is None or count > best[0]:
            best = count, gate
    return best


def suggest_gate(oracle, count, ranks):
    """The shortest gate that names the first `count` events of the oracle's stream."""
    event = oracle[count - 1]
    if count == len(oracle):
        return dict(through="end")
    gate = dict(through=located(event), **{key: event[key] for key in SEGMENT if event.get(key)})
    for extra in ((), ("index",), ("kind",), ("index", "kind")):
        if all(key in event for key in extra):
            trial = {**gate, **{key: event[key] for key in extra}}
            try:
                if gate_position(trial, oracle, ranks) == count:
                    return trial
            except Harness:
                pass
    return dict(events=count)


def volatile():
    """Dropped fields as (stage, path of field names, key pattern)."""
    table = tomllib.loads((HERE / "volatile.toml").read_text())
    return [(stage, names, pattern) for stage, *names, pattern in (item.split(".") for item in table["probe"]["drop"])]


def scrub(event, patterns):
    """The event without `seq`, `note` and its volatile fields. Nothing below a named field is touched."""
    event = {key: copy.deepcopy(value) for key, value in event.items() if key not in ("seq", "note")}
    for stage, names, pattern in patterns:
        node = event if stage == event["stage"] else None
        for name in names:
            node = node.get(name) if isinstance(node, dict) else None
        if isinstance(node, dict):
            for key in [key for key in node if fnmatchcase(key, pattern)]:
                del node[key]
    return event


def read_stream(path):
    events = []
    for number, line in enumerate(Path(path).read_text().splitlines(), 1):
        try:
            event = json.loads(line)
        except json.JSONDecodeError as error:
            raise Harness(f"{path}:{number}: not a JSON event: {error}") from error
        if not isinstance(event, dict) or "stage" not in event:
            raise Harness(f"{path}:{number}: an event is an object with a stage")
        events.append(event)
    return events


def rank(event, ranks):
    stage = event.get("at") if event["stage"] in LOCATED else event["stage"]
    if stage is None and event["stage"] == "unported":
        return 0
    if stage not in ranks:
        raise Harness(f"stage {stage!r} is not declared in gates/*.toml (event {event.get('seq')})")
    return ranks[stage]


def difference(left, right, path=""):
    """The first differing field as (path, left value, right value), or None."""
    if isinstance(left, dict) and isinstance(right, dict):
        keys = [key for key in ENVELOPE if key in left or key in right]
        keys += [key for key in left if key not in keys]
        keys += [key for key in right if key not in keys]
        for key in keys:
            where = f"{path}.{key}" if path else key
            if key not in left or key not in right:
                return where, left.get(key, "<absent>"), right.get(key, "<absent>")
            found = difference(left[key], right[key], where)
            if found:
                return found
        return None
    if isinstance(left, list) and isinstance(right, list):
        for index, (a, b) in enumerate(zip(left, right)):
            found = difference(a, b, f"{path}[{index}]")
            if found:
                return found
        if len(left) != len(right):
            return f"{path}.length", len(left), len(right)
        return None
    # bool is an int in Python; JSON true and 1 are different values.
    if type(left) is not type(right) or left != right:
        return path, left, right
    return None


def label(event):
    if event is None:
        return "end of stream"
    text = event["stage"] + (f"[{event['index']}]" if "index" in event else "")
    if event["stage"] in LOCATED:
        text += f" at {event.get('at')}"
    return text


def well_formed(name, events):
    if not events:
        raise Harness(f"the {name} stream is empty")
    if events[-1]["stage"] != "end":
        raise Harness(f"the {name} stream does not finish with an end event")
    if any(not isinstance(event.get("revision"), int) for event in events):
        raise Harness(f"the {name} stream has an event without a revision")


def select(events, ranks, limit):
    """The events a gate covers: every event up to its stage, in every revision, attempt and trial.

    A control event located past that stage ends its revision: what follows
    depends on work the gate does not require. Returns the kept events and the
    revision in which a refusal or `unported` past the stage ended the stream.
    """
    kept, stopped, ended = [], set(), None
    for event in events:
        if event["revision"] in stopped:
            continue
        if rank(event, ranks) <= limit:
            kept.append(event)
        elif event["stage"] in LOCATED:
            stopped.add(event["revision"])
            if event["stage"] in ("refusal", "unported"):
                ended = event["revision"]
    if ended is not None and any(event["revision"] > ended for event in kept):
        ended = None
    return kept, ended


def compare_streams(left, right, ranks, through=None, required=True, patterns=()):
    """Walk the covered events of both streams in step."""
    limit = ranks[through] if through is not None else max(ranks.values())
    well_formed("left", left)
    well_formed("right", right)
    selected = [select(side, ranks, limit) for side in (left, right)]
    # A side that stopped past the gate's stage does not say whether later revisions exist.
    last = min((ended for _, ended in selected if ended is not None), default=None)
    sides = [[event for event in kept if last is None or event["revision"] <= last] for kept, _ in selected]
    previous = reached = None
    for position in range(max(map(len, sides))):
        a, b = (side[position] if position < len(side) else None for side in sides)
        unported = next((event for event in (a, b) if event and event["stage"] == "unported"), None)
        found = None
        if unported is not None and not required and not (a and b and a["stage"] == b["stage"]):
            side, other = (sides[1], a) if unported is b else (sides[0], b)
            found = misplaced(unported, other, sides[0][position - 1] if position else None, side[position + 1:], ranks)
            if found is None:
                return dict(status="partial", stage=unported.get("at"), feature=unported.get("feature"),
                            compared=position, last=previous, reached=reached)
        elif a is None or b is None:
            found = ("stage", label(a), label(b))
        elif a is not b:
            x, y = scrub(a, patterns), scrub(b, patterns)
            if a["stage"] == b["stage"] and a["stage"] in ("refusal", "retry") and "accidental" in (
                    a.get("class"), b.get("class")):
                # A text one emitter did not word is compared by where it happened and what came of it.
                for event in (x, y):
                    event.pop("reason", None)
                    event.pop("class", None)
            found = difference(x, y)
        if found:
            event = a or b
            located = event["stage"] in LOCATED
            return dict(status="diverged", stage=event.get("at") if located else event["stage"],
                        event=label(event), index=event.get("index"), field=found[0], left=found[1], right=found[2],
                        envelope={key: event.get(key) for key in ENVELOPE[2:]}, compared=position, last=previous,
                        left_seq=a and a.get("seq"), right_seq=b and b.get("seq"),
                        left_note=a and a.get("note"), right_note=b and b.get("note"))
        previous = reached = label(a)
    return dict(status="agree", compared=len(sides[0]), last=previous, reached=reached)


@functools.cache
def stage_spans():
    """For each kind, the first and last place of each stage in README.md's sequence for it."""
    block = re.search(r"```sequences\n(.*?)```", (HERE / "README.md").read_text(), re.S)
    spans = {}
    for line in (block[1].splitlines() if block else ()):
        kind, _, items = line.partition(":")
        places = spans.setdefault(kind.strip(), {})
        for place, stage in enumerate(re.findall(r"[a-z.]+", items)):
            places[stage] = (places.get(stage, (place,))[0], place)
    return spans


def may_precede(kind, earlier, later, ranks):
    """Whether an event of stage `earlier` can come before one of `later` in a segment of `kind`.

    README.md's sequences decide, since a stage can repeat out of rank order
    (`certify` after the sweeps); the rank order decides for a stage they do not list.
    """
    if earlier == later:
        return True
    places = stage_spans().get(kind, {})
    if earlier in places and later in places:
        return places[earlier][0] < places[later][1]
    return ranks[earlier] < ranks[later]


def misplaced(unported, other, before, after, ranks):
    """What is wrong with where a stream says it stopped, as a difference, or None.

    `other` is the event the other stream has there and `before` the last
    agreeing event. The stop is located between them: not past the stage the
    other stream reaches next, and not before the stage both already agreed
    on when that was a stage event of the same segment (a control event opens
    a segment, whose stages start over). Only `end` may follow it.
    """
    if other is None:
        return "stage", label(None), label(unported)
    at = unported.get("at")
    if at not in ranks:
        return "at", located(other), at
    if unported.get("entry") != other.get("entry"):
        return "entry", other.get("entry"), unported.get("entry")
    segment = lambda event: tuple(event.get(key) for key in ("kind", *SEGMENT))  # noqa: E731
    kind = unported.get("kind")
    rank(other, ranks)
    if segment(unported) == segment(other) and not may_precede(kind, at, located(other), ranks):
        return "at", located(other), at
    staged = before is not None and before["stage"] not in LOCATED
    if staged and segment(unported) == segment(before) and not may_precede(kind, before["stage"], at, ranks):
        return "at", located(other), at
    if segment(unported) != segment(other) and (before is None or segment(unported) != segment(before)):
        return "envelope", {key: other.get(key) for key in ("kind", *SEGMENT)}, {
            key: unported.get(key) for key in ("kind", *SEGMENT)}
    if [event["stage"] for event in after] != ["end"]:
        return "after unported", "end", " ".join(label(event) for event in after) or "nothing"
    return None


def judge_port(entry, oracle, port, gates, base_gates, ranks, patterns=(), declarations=(), masks=()):
    """Hold a port to its gate exactly, and its gate to the base's.

    Every event the port emits must agree. The number of agreeing events must
    be the number the entry's furthest gate names: fewer and the port has
    regressed, more and a gate file must record it in the same change. That
    number may not be lower than the base's gates give. A divergence that a
    `[[probe]]` of normalize/*.toml declares ends the port's agreement there,
    as `unported` does, and is graded DECLARED. The keys a `[[mask]]` names
    for this entry are left out of the comparison, and every other field of
    their events is still compared; the outcome names the masks.
    """
    named = [mask for mask in masks if entry["id"] in mask["entries"]]
    outcome = compare_streams(oracle, port, ranks, None, False, [*patterns, *mask_patterns(named)])
    if named:
        outcome["masked"] = [f"{mask['id']} (normalize/{mask['slice']}.toml)" for mask in named]
    return hold(outcome, entry, oracle, gates, base_gates, ranks, declarations)


def hold(outcome, entry, oracle, gates, base_gates, ranks, declarations=()):
    """`judge_port` for a comparison already made."""
    required, gate = port_requirement(entry, gates, oracle, ranks)
    if required is None:
        raise Harness(f"no port gate in gates/*.toml names entry {entry['id']}")
    outcome.update(required=required, gate=gate_text(gate), measured=outcome["compared"])
    if outcome["status"] == "diverged":
        declared = declared_by(entry, outcome, declarations)
        if declared is None:
            return outcome
        outcome.update(status="declared", declared=declared)
    base, base_gate = port_requirement(entry, base_gates, oracle, ranks) if base_gates is not None else (None, None)
    if outcome["compared"] != required:
        outcome["status"] = "behind" if outcome["compared"] < required else "ahead"
        if outcome["compared"]:
            outcome["suggest"] = gate_text(suggest_gate(oracle, outcome["compared"], ranks))
    elif base is not None and required < base:
        outcome.update(status="lowered", base=base, base_gate=f"gates/{base_gate['slice']}.toml: {gate_text(base_gate)}")
    return outcome


# Declared differences: the `[[probe]]` tables of normalize/*.toml. A
# divergence one of them names is reported as DECLARED with its id and the
# event, never as agreement. Like `unported`, it ends the port's agreement, so
# the entry's gate is held exactly to the events before it.

NORMALIZE_TABLES = ("rule", "probe", "mask")


GLOB = set("*?[")


def probe_faults(declaration, ranks, corpus=None):
    """What is wrong with a `[[probe]]` table. `corpus` is the set of entry ids, when known.

    A declaration names exact entry ids and the exact first differing field, never a pattern, so it cannot
    grade a divergence it was not written for (a verdict flip, another entry) as declared.
    """
    faults = [f"no {key}" for key in ("id", "stage") if not declaration.get(key)]
    if not declaration.get("reason") and not (declaration.get("python") and declaration.get("rust")):
        faults.append("no reason (or python and rust)")
    if declaration.get("stage") and declaration["stage"] not in ranks:
        faults.append(f"undeclared stage {declaration['stage']}")
    entries = declaration.get("entries", [])
    if not isinstance(entries, list) or not all(isinstance(item, str) and item for item in entries):
        faults.append("entries is not a list of entry ids")
        entries = []
    for item in entries:
        if GLOB & set(item):
            faults.append(f"entries names {item!r}, a pattern; a declaration names exact entry ids")
        elif corpus is not None and item not in corpus:
            faults.append(f"entries names {item!r}, which no corpus entry has")
    field = declaration.get("field")
    if entries and not (isinstance(field, str) and field):
        faults.append("no field: a declaration with entries names the exact first differing field")
    elif field is not None and (not isinstance(field, str) or GLOB & set(field)):
        faults.append(f"field {field!r} is a pattern; a declaration names the exact field")
    return faults


def load_declarations(ranks, tables=None, corpus=None):
    """Every `[[probe]]` of normalize/*.toml. One without `entries` documents a difference no corpus entry shows."""
    corpus = set(load_corpus()) if corpus is None else corpus
    declarations, seen = [], set()
    for path, table in load_tables("normalize") if tables is None else tables:
        unknown = sorted(set(table) - set(NORMALIZE_TABLES))
        if unknown:
            raise Harness(f"normalize/{path.name}: unknown table {', '.join(unknown)} (known: rule, probe, mask)")
        for declaration in table.get("probe", []):
            faults = probe_faults(declaration, ranks, corpus)
            if faults:
                raise Harness(f"normalize/{path.name}: probe {declaration.get('id')}: {'; '.join(faults)}")
            if declaration["id"] in seen:
                raise Harness(f"normalize/{path.name}: duplicate probe declaration {declaration['id']}")
            seen.add(declaration["id"])
            declarations.append({**declaration, "slice": path.stem})
    return declarations


# Masked fields: the `[[mask]]` tables of normalize/*.toml. A mask names exact
# entries, a stage no earlier than `result`, a field path and exact keys
# directly inside it; a key may be absent on either side. For those
# entries the port comparison and the frozen digests leave the keys out, as
# volatile.toml's drops are left out of every entry. Every other field of the
# event is still compared, so a mask never ends agreement or hides a verdict.

PROTECTED = ("exit", "verdict", "reason", "class", "row", "values", "value", "trace")


def mask_faults(mask, ranks, corpus=None):
    """What is wrong with a `[[mask]]` table. `corpus` is the set of entry ids, when known."""
    faults = [f"no {key}" for key in ("id", "stage", "field") if not mask.get(key)]
    if not mask.get("reason") and not (mask.get("python") and mask.get("rust")):
        faults.append("no reason (or python and rust)")
    if mask.get("stage") and mask["stage"] not in ranks:
        faults.append(f"undeclared stage {mask['stage']}")
    elif mask.get("stage") and ranks[mask["stage"]] < ranks["result"]:
        faults.append(f"stage {mask['stage']} comes before result; a mask covers only the result and later events")
    entries = mask.get("entries")
    if not isinstance(entries, list) or not entries or not all(isinstance(item, str) and item for item in entries):
        faults.append("entries is not a non-empty list of entry ids")
        entries = []
    for item in entries:
        if GLOB & set(item):
            faults.append(f"entries names {item!r}, a pattern; a mask names exact entry ids")
        elif corpus is not None and item not in corpus:
            faults.append(f"entries names {item!r}, which no corpus entry has")
    field = mask.get("field")
    if field and (not isinstance(field, str) or GLOB & set(field) or "" in field.split(".")):
        faults.append(f"field {field!r} is not a dotted path of exact names")
    keys = mask.get("keys")
    if not isinstance(keys, list) or not keys or not all(isinstance(key, str) and key for key in keys):
        faults.append("keys is not a non-empty list of key names")
        keys = []
    for key in keys:
        if GLOB & set(key) or "." in key:
            faults.append(f"keys names {key!r}; a mask names exact keys directly inside its field")
        elif key in PROTECTED:
            faults.append(f"keys names {key!r}, which carries the event's outcome")
    return faults


def load_masks(ranks, tables=None, corpus=None):
    """Every `[[mask]]` of normalize/*.toml."""
    corpus = set(load_corpus()) if corpus is None else corpus
    masks, seen = [], set()
    for path, table in load_tables("normalize") if tables is None else tables:
        for mask in table.get("mask", []):
            faults = mask_faults(mask, ranks, corpus)
            if faults:
                raise Harness(f"normalize/{path.name}: mask {mask.get('id')}: {'; '.join(faults)}")
            if mask["id"] in seen:
                raise Harness(f"normalize/{path.name}: duplicate mask {mask['id']}")
            seen.add(mask["id"])
            masks.append({**mask, "slice": path.stem})
    return masks


def mask_drops(entry_id, masks):
    """The `stage.field.key` drops the masks naming this entry add, in volatile.toml's form, sorted."""
    return sorted({f"{mask['stage']}.{mask['field']}.{key}" for mask in masks if entry_id in mask["entries"]
                   for key in mask["keys"]})


def mask_patterns(masks):
    """`scrub` patterns for these masks."""
    return [(mask["stage"], mask["field"].split("."), key) for mask in masks for key in mask["keys"]]


def declared_by(entry, outcome, declarations):
    """The declaration naming this divergence: by entry id, by the stage it is at and by its first differing field."""
    for declaration in declarations:
        if (entry["id"] in declaration.get("entries", []) and outcome.get("stage") == declaration["stage"]
                and outcome.get("field") == declaration.get("field")):
            return declaration
    return None


def git(*words):
    done = subprocess.run(["git", "-C", str(REPO), *words], capture_output=True, text=True)
    if done.returncode:
        raise Harness(f"git {' '.join(words)}: {done.stderr.strip() or 'failed'}")
    return done.stdout


def base_tables(base, folder):
    """The TOML files of a differential directory as they are in commit `base`."""
    where = f"{HERE.relative_to(REPO).as_posix()}/{folder}"
    names = [name for name in git("ls-tree", "--name-only", f"{base}:{where}").split() if name.endswith(".toml")] \
        if git("ls-tree", "--name-only", base, where).strip() else []
    for name in sorted(names):
        try:
            yield Path(name), tomllib.loads(git("show", f"{base}:{where}/{name}"))
        except tomllib.TOMLDecodeError as error:
            raise Harness(f"{base}:{where}/{name}: {error}") from error


def resolve_base(base):
    """The commit whose gates may not be lowered: `base`, or where this branch left origin/main."""
    try:
        if base is None:
            return git("merge-base", "HEAD", "origin/main").strip()
        return git("rev-parse", "--verify", f"{base}^{{commit}}").strip()
    except Harness as error:
        raise Harness("cannot read the base commit the gates are held to "
                      f"({error}); fetch origin/main or pass --base REF") from error


def base_gates_for(entry, base_gates, base_entries):
    """The base's gates for an entry the base had; None for a new entry, which no base glob binds."""
    return base_gates if base_gates is not None and entry["id"] in base_entries else None


def failing(status, allow_ahead=False):
    """Whether an entry's status fails the run. On the merged result of two changes AHEAD is only reported."""
    return status in ("diverged", "behind", "lowered") or (status == "ahead" and not allow_ahead)


def declared_text(outcome):
    """The DECLARED lines of a report: the declaration and the divergence it stands for."""
    declaration = outcome["declared"]
    envelope = ", ".join(f"{key} {value}" for key, value in outcome["envelope"].items() if key != "entry")
    return (f"  DECLARED difference {declaration['id']} (normalize/{declaration['slice']}.toml) at "
            f"{outcome['event']} ({envelope}), field {outcome['field']}\n"
            f"    left:  {short(outcome['left'])}\n    right: {short(outcome['right'])}")


def load_base(base):
    """The port gates and the corpus entry ids of the base commit."""
    commit = resolve_base(base)
    gates = [{**gate, "slice": path.stem} for path, table in base_tables(commit, "gates") for gate in table.get("gate", [])]
    entries = {entry["id"] for _, table in base_tables(commit, "corpus") for entry in table.get("entry", [])}
    return commit, gates, entries


def short(value, width=300):
    text = json.dumps(value)
    return text if len(text) <= width else text[:width] + f"... ({len(text)} characters)"


def report(entry, through, outcome):
    text = report_outcome(entry, through, outcome)
    if outcome.get("masked"):
        text += f"\n  masked: {', '.join(outcome['masked'])}"
    return text


def report_outcome(entry, through, outcome):
    if outcome["status"] == "agree":
        return f"{entry}: agree ({outcome['compared']} events{', through ' + through if through else ''})"
    if outcome["status"] in ("partial", "behind", "ahead", "lowered", "declared") or "required" in outcome and \
            outcome["status"] == "agree":
        missing = f"{outcome['stage']} ({outcome['feature']})" if outcome.get("feature") else outcome.get("stage")
        text = (f"{entry}: agree for {outcome['compared']} events through {outcome['last'] or 'nothing'}"
                + "\n" + declared_text(outcome)) if outcome.get("declared") else (
            f"{entry}: agree for {outcome['compared']} events through {outcome['reached'] or 'nothing'}"
            + (f", then not ported at {missing}" if missing else ""))
        if outcome["status"] == "behind":
            text += f"\n  BEHIND its gate ({outcome['gate']}), which requires {outcome['required']} agreeing events"
        if outcome["status"] == "ahead":
            text += (f"\n  AHEAD of its gate ({outcome['gate']}, {outcome['required']} events): add a [[gate]] "
                     f"with {outcome['suggest']} for this entry to the slice's file in gates/")
        if outcome["status"] == "lowered":
            text += (f"\n  LOWERED: its gate ({outcome['gate']}, {outcome['required']} events) is behind the "
                     f"base's ({outcome['base_gate']}, {outcome['base']} events)")
        return text
    envelope = ", ".join(f"{key} {value}" for key, value in outcome["envelope"].items() if key != "entry")
    lines = [f"{entry}: DIVERGED at {outcome['event']} ({envelope})",
             f"  last agreeing event: {outcome['last'] or 'none'}",
             f"  field {outcome['field']}",
             f"    left:  {short(outcome['left'])}",
             f"    right: {short(outcome['right'])}"]
    for side in ("left", "right"):
        if outcome.get(side + "_note"):
            lines.append(f"  {side} provenance: {short(outcome[side + '_note'], 600)}")
    return "\n".join(lines)


# README.md is the contract a second emitter is written from; a real stream must fit it.


def parse_sequence(text):
    """`a b* (c d?)+` as nested ("seq", items), ("*", item), ("+", item), ("?", item) and stage names."""
    tokens = re.findall(r"[a-z.]+|[()?*+]", text)

    def sequence(at):
        items = []
        while at < len(tokens) and tokens[at] != ")":
            if tokens[at] == "(":
                node, at = sequence(at + 1)
                at += 1
            else:
                node, at = tokens[at], at + 1
            if at < len(tokens) and tokens[at] in "?*+":
                node, at = (tokens[at], node), at + 1
            items.append(node)
        return ("seq", items), at

    return sequence(0)[0]


def reach(node, stages, starts, exhausted):
    """The positions at which `node` can stop, having started at any of `starts`."""
    if len(stages) in starts:
        exhausted.append(True)
    if isinstance(node, str):
        return {at + 1 for at in starts if at < len(stages) and stages[at] == node}
    operator, body = node
    if operator == "seq":
        for item in body:
            starts = reach(item, stages, starts, exhausted)
        return starts
    if operator == "?":
        return starts | reach(body, stages, starts, exhausted)
    found, frontier = (set(starts) if operator == "*" else set()), starts
    while frontier := reach(body, stages, frontier, exhausted) - found:
        found |= frontier
    return found


def readme_contract():
    text = (HERE / "README.md").read_text()
    rows = {}
    for line in text.splitlines():
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        head = re.fullmatch(r"`([a-z.]+)(\[[a-z]\])?`(?: \(batch\))?", cells[0])
        if not line.startswith("|") or len(cells) != 4 or head is None:
            continue
        kinds = KINDS if cells[1] == "all" else tuple(kind.strip() for kind in cells[1].split(","))
        names = re.findall(r"`([a-z_0-9]+\??)`", cells[2])
        for kind in kinds:
            if kind not in KINDS or (head[1], kind) in rows:
                raise Harness(f"README.md: stage table row for {head[1]} and kind {kind!r} is unknown or repeated")
            rows[head[1], kind] = (head[2] is not None, {name for name in names if not name.endswith("?")},
                                   {name.rstrip("?") for name in names})
    block = re.search(r"```sequences\n(.*?)```", text, re.S)
    if block is None:
        raise Harness("README.md: no sequences block")
    sequences = {kind.strip(): parse_sequence(items) for kind, items in
                 (line.split(":", 1) for line in block[1].splitlines() if line.strip())}
    return rows, sequences


def check_contract(name, events, contract):
    """Every event has the README's fields and index, and every segment its kind's stage sequence."""
    rows, sequences = contract
    segments = []
    opened = None
    for event in events:
        stage, kind = event["stage"], event.get("kind")
        if (stage, kind) not in rows:
            raise Harness(f"{name}: README.md has no row for stage {stage} of kind {kind} (seq {event['seq']})")
        indexed, needed, allowed = rows[stage, kind]
        fields = set(event) - set(ENVELOPE) - {"seq", "note"}
        if not needed <= fields <= allowed:
            raise Harness(f"{name}: {label(event)} of kind {kind} has fields {sorted(fields)}, "
                          f"README.md says {sorted(needed)} of {sorted(allowed)}")
        if indexed != ("index" in event):
            raise Harness(f"{name}: {label(event)} of kind {kind} and README.md disagree on having an index")
        if stage in LOCATED or stage == "end":
            if stage != "end" and segments:
                segments[-1]["cut"] = True
            opened = event.get("cause", stage) if stage in ("retry", "grow") else None
            continue
        key = tuple(event[field] for field in ("revision", "attempt", "trial", "kind"))
        if not segments or opened is not None or segments[-1]["key"] != key:
            segments.append(dict(key=key, stages=[], counts={}, cut=False, opened=opened))
            opened = None
        segment = segments[-1]
        if indexed and event["index"] != segment["counts"].get(stage, 0):
            raise Harness(f"{name}: {label(event)} is event {segment['counts'].get(stage, 0)} of its stage "
                          f"in {key}; README.md numbers from 0")
        segment["counts"][stage] = segment["counts"].get(stage, 0) + 1
        segment["stages"].append(stage)
    for segment in segments:
        stages, kind = segment["stages"], segment["key"][3]
        exhausted = []
        whole = len(stages) in reach(sequences[kind], stages, {0}, exhausted)
        if not (whole or (segment["cut"] and exhausted)):
            raise Harness(f"{name}: segment {segment['key']} does not fit README.md's sequence for {kind}: "
                          f"{' '.join(stages)}")
        if (stages[0] == "input") == (segment["opened"] in ("value-permutation", "whole-values", "layout-growth", "layout-choice")):
            raise Harness(f"{name}: segment {segment['key']} opened by {segment['opened']} "
                          f"{'has' if stages[0] == 'input' else 'lacks'} an input event")


# Building a corpus entry and running the two probes on it.


def root_of(scheme, roots):
    if scheme not in roots:
        raise Harness(f"unknown file root {scheme!r}")
    if roots[scheme] is None:
        raise Harness(f"the {scheme} corpus is not available")
    return roots[scheme]


def materialize(entry, folder, roots):
    for name, source in entry.get("files", {}).items():
        target = folder / name
        target.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(source, dict) and "text" in source:
            text = source["text"]
        else:
            origin = source if isinstance(source, str) else source["from"]
            scheme, _, relative = origin.partition(":")
            text = (root_of(scheme, roots) / relative).read_text()
            for old, new in ([] if isinstance(source, str) else source.get("replace", [])):
                if text.count(old) != 1:
                    raise Harness(f"{entry['id']}: {name}: expected one occurrence of {old!r}")
                text = text.replace(old, new)
        target.write_text(text)


def command_of(text):
    """Leading NAME=VALUE words set the environment of the command."""
    words = shlex.split(text)
    env = dict(os.environ)
    while words and "=" in words[0] and not words[0].startswith(("-", "/", ".")):
        name, _, value = words.pop(0).partition("=")
        env[name] = value
    return words, env


def run_entry(entry, args, roots, ranks, gates, patterns, base_gates=None):
    folder = Path(args.work) / entry["id"]
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    try:
        materialize(entry, folder, roots)
    except OSError as error:
        raise Harness(f"{entry['id']}: {error}") from error
    revisions = []
    for number, (module, config) in enumerate(entry["revisions"]):
        document = f"revision-{number}.json"
        # Relative names keep the document, and so its digest, the same on every machine.
        exported = subprocess.run([args.exporter, module, config], cwd=folder, capture_output=True, text=True)
        if exported.returncode:
            raise Harness(f"{entry['id']}: the exporter refused {module} {config}: {exported.stderr.strip()}")
        (folder / document).write_text(exported.stdout)
        revisions.append(dict(module=module, config=config, document=document))
    request = dict(entry=entry["id"], kind=entry["kind"], options=entry.get("options", {}), revisions=revisions)
    (folder / "request.json").write_text(json.dumps(request, indent=1) + "\n")

    def probe(side, extra=()):
        words, env = command_of(getattr(args, side))
        with (folder / f"{side}.jsonl").open("w") as stream:
            return subprocess.Popen([*words, *extra, "request.json"], cwd=folder, env=env, stdout=stream,
                                    stderr=subprocess.PIPE, text=True)

    processes = {side: probe(side) for side in ("left", "right")}
    for side, process in processes.items():
        _, errors = process.communicate()
        if process.returncode:
            raise Harness(f"{entry['id']}: the {side} probe exited {process.returncode}: {errors.strip()[-2000:]}")
    left, right = (read_stream(folder / f"{side}.jsonl") for side in ("left", "right"))
    if args.mode == "port":
        outcome = judge_port(entry, left, right, gates, base_gates, ranks, patterns,
                             getattr(args, "declarations", ()), getattr(args, "masks", ()))
        through = outcome["gate"]
    else:
        through = required_through(entry, gates, ranks, args.mode)
        outcome = compare_streams(left, right, ranks, through, through is not None, patterns)
    if outcome["status"] == "diverged" and args.dump:
        for side in ("left", "right"):
            if outcome[side + "_seq"] is not None:
                target = Path(args.dump).resolve() / entry["id"] / side
                probe(side, ["--dump-seq", str(outcome[side + "_seq"]), "--dump-dir", str(target)]).communicate()
    return through, outcome


def examples_root():
    pins = tomllib.loads((REPO / "conformance/corpora.toml").read_text())["corpus"]
    commit = next(item["commit"] for item in pins if item["id"] == "examples")
    cache = Path(os.environ.get("DIVE_CACHE_DIR", Path.home() / ".cache/dive"))
    folder = cache / "git/examples" / commit / "specifications"
    return folder if folder.is_dir() else None


def recomp_root():
    fetched = subprocess.run([sys.executable, "-I", HERE.parent / "fetch-recomp-inputs.py"], capture_output=True, text=True)
    return Path(fetched.stdout.strip()) if fetched.returncode == 0 else None


def command_run(args):
    if args.mode is None:
        args.mode = "self" if args.right == args.left else "port"
    ranks, gates, _ = load_gates()
    corpus = load_corpus()
    chosen = [corpus[name] for name in args.entry] if args.entry else list(corpus.values())
    if args.slice:
        # A slice's entries are the ones its gates name. Every gate file still applies to them.
        chosen = [entry for entry in chosen if any(gates_of(entry, gates, args.mode, args.slice))]
        if not chosen:
            raise Harness(f"no {args.mode} gate of {', '.join(args.slice)} names a chosen entry")
    roots = dict(repo=REPO, examples=Path(args.examples) if args.examples else examples_root(),
                 recomp=Path(args.recomp) if args.recomp else recomp_root())
    patterns = volatile()
    status = 0
    base_gates, base_entries = None, set()
    args.declarations = load_declarations(ranks) if args.mode == "port" else ()
    args.masks = load_masks(ranks) if args.mode == "port" else ()
    if args.mode == "port":
        commit, base_gates, base_entries = load_base(args.base)
        for name in sorted(base_entries - set(corpus)):
            print(f"{name}: FAILED: the corpus entry of {commit[:12]} is gone", flush=True)
            status = 2
    cleanup = None
    if args.work is None:
        cleanup = tempfile.TemporaryDirectory(prefix="dive-probe-")
        args.work = cleanup.name
    try:
        with ThreadPoolExecutor(args.jobs) as pool:
            jobs = [(entry, pool.submit(run_entry, entry, args, roots, ranks, gates, patterns,
                                        base_gates_for(entry, base_gates, base_entries))) for entry in chosen]
            for entry, job in jobs:
                try:
                    through, outcome = job.result()
                except Harness as error:
                    print(f"{entry['id']}: FAILED: {error}", flush=True)
                    status = 2
                    continue
                if args.json:
                    keys = ("status", "stage", "index", "field", "compared", "reached", "required")
                    print(json.dumps(dict(entry=entry["id"], through=through,
                                          **{key: outcome.get(key) for key in keys},
                                          declared=(outcome.get("declared") or {}).get("id"))), flush=True)
                else:
                    print(report(entry["id"], through, outcome), flush=True)
                if failing(outcome["status"], args.allow_ahead):
                    status = status or 1
                elif outcome["status"] == "ahead":
                    print("  reported only (--allow-ahead): the next change records that gate line", flush=True)
    finally:
        if cleanup is not None:
            cleanup.cleanup()
    return status


# Paths whose change cannot alter what `selftest` checks: the Rust engine (except the
# input format the exporter writes), the BDD engine, prose, and the port-only
# declarations in normalize/. Corpus and gate files are compared table by table. Any other changed path reruns the whole selftest.
# selftest runs only probe.py and the exporter; `export_file` in dive-api's
# symbolic.rs never reaches the engine modules under symbolic/, and the CLI,
# dive-api's tests and its other examples are not in the exporter at all.
SELFTEST_INERT = ("crates/dive-symbolic/", "crates/dive-bdd/", "docs/",
                  "crates/dive-api/src/symbolic/", "crates/dive-api/tests/", "crates/dive-cli/")
SELFTEST_EXPORTER = "crates/dive-api/examples/symbolic_input.rs"


def selftest_scope(base, corpus):
    """None to check everything, else the corpus entries new or changed since `base`."""
    commit = resolve_base(base)
    here = HERE.relative_to(REPO).as_posix()
    tables = (f"{here}/gates/", f"{here}/corpus/")
    for path in git("diff", "--name-only", commit, "--").split():
        # Checker rows feed checker_rows, never the probe streams.
        if path.startswith(tables) or path.startswith((f"{here}/normalize/", f"{here}/rows/")):
            continue
        inert = (path.startswith(SELFTEST_INERT) or path.endswith(".md")
                 or (path.startswith("crates/dive-api/examples/") and path != SELFTEST_EXPORTER))
        if not inert or path == "crates/dive-symbolic/src/input.rs":
            return commit, None, f"{path} changed"

    def oracle_tables(pairs):
        order, stages, mutations, selfs = [], [], [], []
        for _, table in pairs:
            order.extend(table.get("order", []))
            stages.extend(table.get("stage", []))
            mutations.extend(table.get("mutation", []))
            selfs.extend(gate for gate in table.get("gate", []) if gate.get("mode") == "self")
        return json.dumps([order, stages, mutations, selfs], sort_keys=True)

    if oracle_tables(base_tables(commit, "gates")) != oracle_tables(load_tables("gates")):
        return commit, None, "the stage order, self gates or mutations changed"
    before = {entry["id"]: entry for _, table in base_tables(commit, "corpus") for entry in table.get("entry", [])}
    changed = [entry for name, entry in corpus.items()
               if json.dumps(before.get(name), sort_keys=True) !=
               json.dumps({key: value for key, value in entry.items() if key != "slice"}, sort_keys=True)]
    return commit, changed, None


def command_selftest(args):
    """The oracle agrees with itself under two hash seeds, and each planted mutation is found where declared."""
    ranks, gates, mutations = load_gates()
    corpus = load_corpus()
    roots = dict(repo=REPO, examples=Path(args.examples) if args.examples else examples_root(),
                 recomp=Path(args.recomp) if args.recomp else recomp_root())
    patterns = volatile()
    probe = f"{shlex.quote(sys.executable)} {shlex.quote(str(HERE / 'probe.py'))}"
    status = 0
    with tempfile.TemporaryDirectory(prefix="dive-probe-") as work, ThreadPoolExecutor(args.jobs) as pool:
        def submit(entry, folder, right):
            options = argparse.Namespace(work=str(Path(work) / folder), exporter=args.exporter, mode="self",
                                         allow_ahead=False,
                                         dump=None, left="PYTHONHASHSEED=1 " + probe, right=right)
            return pool.submit(run_entry, entry, options, roots, ranks, gates, patterns)

        contract = readme_contract()
        chosen = [corpus[name] for name in args.entry] if args.entry else list(corpus.values())
        whole = not args.entry
        if args.base is not None and not args.entry:
            commit, changed, reason = selftest_scope(args.base, corpus)
            if changed is None:
                print(f"selftest: whole corpus ({reason} since {commit[:12]})", flush=True)
            else:
                chosen, mutations, whole = changed, [], False
                print(f"selftest: {len(chosen)} corpus entries new or changed since {commit[:12]}; "
                      "nothing else that selftest reads changed", flush=True)
        jobs = [(entry["id"], None, submit(entry, "seeds", "PYTHONHASHSEED=2 " + probe)) for entry in chosen]
        jobs += [(f"{m['entry']} --mutate {m['name']}", m,
                  submit(corpus[m["entry"]], m["name"], f"PYTHONHASHSEED=1 {probe} --mutate {m['name']}"))
                 for m in mutations if not args.entry or m["entry"] in args.entry]
        for name, mutation, job in jobs:
            try:
                _, outcome = job.result()
            except Harness as error:
                print(f"{name}: FAILED: {error}", flush=True)
                status = 2
                continue
            if mutation is None:
                good = outcome["status"] == "agree"
                text = f"agree under two hash seeds ({outcome['compared']} events)" if good else None
                if good:
                    try:
                        check_contract(name, read_stream(Path(work) / "seeds" / name / "left.jsonl"), contract)
                    except Harness as error:
                        print(f"{name}: FAILED: {error}", flush=True)
                        status = 2
                        continue
            else:
                where = f"{mutation['stage']}[{mutation['index']}]"
                good = outcome["status"] == "diverged" and outcome["event"] == where
                text = f"found at {where}" if good else f"expected a divergence at {where}"
            print(f"{name}: {text}" if good else f"{name}: {text or 'UNEXPECTED'}\n{report(name, None, outcome)}",
                  flush=True)
            status = status or int(not good)
        if not status and whole:
            for name, good in comparator_cases(Path(work) / "seeds", ranks, patterns):
                print(f"comparator: {name}: {'found' if good else 'MISSED'}", flush=True)
                status = status or int(not good)
    return status


def comparator_cases(streams, ranks, patterns):
    """Streams the comparator must not pass, built from the real ones (for the entries that were run)."""

    def stream(entry):
        path = streams / entry / "left.jsonl"
        return read_stream(path) if path.exists() else None

    def refused(left, right, **options):
        try:
            compare_streams(left, right, ranks, patterns=patterns, **options)
        except Harness:
            return True
        return False

    def raises(action):
        try:
            action()
        except Harness:
            return True
        return False

    def planted(events, through, change, **where):
        """Change the last event matching `where`; the comparison must diverge there."""
        position = max(n for n, event in enumerate(events)
                       if all(event.get(key) == value for key, value in where.items()))
        edited = copy.deepcopy(events)
        change(edited[position])
        outcome = compare_streams(events, edited, ranks, through, patterns=patterns)
        return (outcome["status"] == "diverged" and outcome["event"] == label(events[position])
                and outcome["envelope"]["revision"] == events[position]["revision"])

    any_stream = next((events for events in map(stream, sorted(p.name for p in streams.iterdir())) if events), None)
    if any_stream:
        yield "two empty streams", refused([], [], through="end")
        yield "two streams cut before end", refused(any_stream[:-1], any_stream[:-1], through="end")
        yield "two streams cut before end, gated through input", refused(any_stream[:1], any_stream[:1], through="input")
    proof = stream("toy-mutex")
    if proof:
        yield "certify after the sweeps, gated through certify", planted(
            proof, "certify", lambda event: event.update(failed="planted"), stage="certify")
    session = stream("kvs-small-edits")
    if session:
        yield "layer of a later revision, gated through layer", planted(
            session, "layer", lambda event: event["reached"].update(nodes=event["reached"]["nodes"] + 1),
            stage="layer", revision=1, index=2)
    def stops(oracle, count, at=None, **envelope):
        """A port that agrees on the first `count` events, says where it stops and ends."""
        following = oracle[count]
        envelope = {**{key: following[key] for key in ENVELOPE[2:]}, **envelope}
        return [*oracle[:count], dict(seq=count, stage="unported", at=at or located(following), **envelope),
                dict(seq=count + 1, stage="end", exit=2, **envelope)]

    def port(oracle, right, *gates, base=None):
        entry = dict(id=oracle[0]["entry"], kind="source")
        gates = [dict(entries=["*"], slice="test", **gate) for gate in gates]
        base = base and [dict(entries=["*"], slice="base", **gate) for gate in base]
        try:
            return judge_port(entry, oracle, right, gates, base, ranks, patterns)["status"]
        except Harness:
            return "harness"

    if any_stream:
        # A port's stream against its gate: stopping where the gate says passes, and nothing else does.
        first, second = dict(through="input"), suggest_gate(any_stream, 2, ranks)
        yield "a port that stops where its gate says passes", port(any_stream, stops(any_stream, 1), first) == "partial"
        yield "a port behind its gate", port(any_stream, stops(any_stream, 1), first, second) == "behind"
        yield "a port ahead of its gate", port(any_stream, stops(any_stream, 2), first) == "ahead"
        yield "a port that ends without saying where it stopped", port(
            any_stream, stops(any_stream, 1)[::2], first) == "diverged"
        yield "a port that stops with a wrong event before it", port(
            any_stream, [any_stream[0], {**any_stream[1], "planted": True}, *stops(any_stream, 2)[2:]],
            first) == "diverged"
        yield "an empty port stream", refused(any_stream, [], required=False)
        yield "a port entry that no gate names", port(any_stream, stops(any_stream, 1)) == "harness"
        yield "a gate lowered below the base's", port(
            any_stream, stops(any_stream, 1), first, base=[second]) == "lowered"
        yield "a gate at the base's passes", port(any_stream, stops(any_stream, 2), second, base=[second]) == "partial"
        yield "a gate for a stage the oracle never reaches", port(
            any_stream, stops(any_stream, 1), dict(through="input", revision=99)) == "harness"
        yield "a base commit that cannot be read", raises(lambda: load_base("no-such-commit"))
        last = ranks[located(any_stream[1])]
        later = next((stage for stage, value in ranks.items() if value > last), None)
        yield "a port that says it stops past the next stage", port(
            any_stream, stops(any_stream, 1, at=later), first) == "diverged"
        yield "a port that stops in another entry's envelope", port(
            any_stream, stops(any_stream, 1, entry="another"), first) == "diverged"
        cut = stops(any_stream, 1)
        yield "a result after the port said it stopped", port(
            any_stream, [*cut[:2], {**cut[1], "stage": "result", "row": {"verdict": "success"}}, cut[2]],
            first) == "diverged"
        yield from declaration_cases(any_stream, ranks, patterns, first, second)
    if session:
        # Positions past the first revision: the gate names the segment, and the count of events decides.
        results = [number + 1 for number, event in enumerate(session) if event["stage"] == "result"]
        inputs = [number + 1 for number, event in enumerate(session) if event["stage"] == "input"]
        gate = dict(through="result", revision=1)
        yield "a port gated through a later revision's result", port(
            session, stops(session, results[1]), gate) == "partial"
        yield "a port that lost the later revision", port(session, stops(session, inputs[1]), gate) == "behind"
        yield "a port that gained the next revision", port(session, stops(session, results[2]), gate) == "ahead"
        yield "a later revision's gate against the first revision's", port(
            session, stops(session, results[0]), dict(through="result"), base=[gate]) == "lowered"
        layers = [number + 1 for number, event in enumerate(session)
                  if event["stage"] == "layer" and event["revision"] == 0]
        indexed = dict(through="layer", index=1)
        yield "a port gated through layer[1]", port(session, stops(session, layers[1]), indexed) == "partial"
        yield "a port that lost layer[1]", port(session, stops(session, layers[0]), indexed) == "behind"
        yield "a port that gained layer[2]", port(session, stops(session, layers[2]), indexed) == "ahead"
    # Every place a port can stop, in every stream: the gate the report suggests holds it there exactly.
    wrong = []
    for name in sorted(path.name for path in streams.iterdir()):
        oracle = stream(name)
        entry = dict(id=name, kind="source")
        suggested = {}

        def gate_at(count):
            if count not in suggested:
                suggested[count] = [dict(entries=["*"], slice="test", **suggest_gate(oracle, count, ranks))]
            return suggested[count]

        for count in range(1, len(oracle or ()) + 1):
            stopped = oracle if count == len(oracle) else stops(oracle, count)
            outcome = compare_streams(oracle, stopped, ranks, None, False, patterns)
            wanted = [(count, ("partial", "agree"))]
            wanted += [(count - 1, ("ahead",))] if count > 1 else []
            wanted += [(count + 1, ("behind",))] if count < len(oracle) else []
            for gated, statuses in wanted:
                if hold(dict(outcome), entry, oracle, gate_at(gated), None, ranks)["status"] not in statuses:
                    wrong.append(f"{name} {count}")
    yield ("every position of every stream: its gate passes, one earlier is behind, one later is ahead"
           + (f" (wrong at {', '.join(wrong[:8])})" if wrong else "")), not wrong
    if any_stream:
        entry = dict(id=any_stream[0]["entry"], kind="source")
        gates = [dict(entries=["*"], slice="base", through="end")]
        yield "a new corpus entry is not held to the base's globs", (
            base_gates_for(entry, gates, set()) is None and base_gates_for(entry, gates, {entry["id"]}) is gates)
        yield "an entry ahead of its gate fails a change", failing("ahead")
        yield "an entry ahead of its gate on the merged result is reported", not failing("ahead", allow_ahead=True)
        yield "an entry behind its gate on the merged result", all(
            failing(status, allow_ahead=True) for status in ("behind", "diverged", "lowered"))
    here = Path("gates/A1.toml"), Path("gates/W1.toml")
    late = [(here[0], dict(name="auto", after="whole.x")), (here[1], dict(name="whole.x", after="input"))]
    yield "a stage that follows one a later file declares", stage_order(["input", "end"], late) == [
        "input", "whole.x", "auto", "end"]
    yield "stages that follow each other", raises(lambda: stage_order(
        ["input"], [(here[0], dict(name="a", after="b")), (here[1], dict(name="b", after="a"))]))
    yield "a stage that follows an unknown one", raises(lambda: stage_order(
        ["input"], [(here[0], dict(name="a", after="nowhere"))]))
    if any_stream:
        # A refusal one emitter did not word agrees by place and verdict; two worded ones by their text too.
        def refusals(stage, left, right, **fields):
            envelope = {key: any_stream[0][key] for key in ENVELOPE[2:]}
            ends = [dict(seq=2, stage="end", exit=3, **envelope)]
            streams = [[any_stream[0], dict(seq=1, stage=stage, at="assume", **fields, **side, **envelope), *ends]
                       for side in (left, right)]
            return compare_streams(*streams, ranks, patterns=patterns)["status"]

        accidental = {"reason": "KeyError: 'x'", "class": "accidental"}
        named = {"reason": "the constant x has no value", "class": "named"}
        yield "an accidental refusal against a named one agrees", refusals(
            "refusal", accidental, named, verdict="error") == "agree"
        yield "an accidental retry against a named one agrees", refusals(
            "retry", accidental, named, cause="restart") == "agree"
        yield "two named refusals with different reasons", refusals(
            "refusal", named, {**named, "reason": "other"}, verdict="error") == "diverged"
        yield "an accidental refusal with another verdict", refusals(
            "refusal", {**accidental, "verdict": "error"}, {**named, "verdict": "unsupported"}) == "diverged"
    yield from sample_cases(stream, ranks)
    import rowdiff
    yield from rowdiff.cases()
    import digest
    yield from digest.cases(ranks)
    named = stream("volatile-names")
    if named:
        yield "a state variable named seconds", planted(
            named, None, lambda event: event["values"].update(seconds=7), stage="trace")
        yield "a record field named delay_ms", planted(
            named, None, lambda event: event["values"]["r"]["record"].update(delay_ms=7), stage="trace")


def declaration_cases(oracle, ranks, patterns, first, second):
    """`[[probe]]` declarations: a divergence one names is DECLARED, never agreement, and nothing else is."""
    entry = dict(id=oracle[0]["entry"], kind="source")
    stage = located(oracle[1])
    # The port agrees on the first event, then differs in the second (a field the oracle does not have).
    differs = [oracle[0], {**oracle[1], "planted": True}, *oracle[2:]]
    declared = dict(id="planted", entries=[entry["id"]], stage=stage, field="planted", reason="a test", slice="test")

    def grade(*declarations, gate=first, port=differs):
        gates = [dict(entries=["*"], slice="test", **gate)]
        outcome = judge_port(entry, oracle, port, gates, None, ranks, patterns, declarations)
        return outcome["status"], outcome

    status, outcome = grade(declared)
    yield "a declared divergence is DECLARED", status == "declared" and outcome["declared"]["id"] == "planted"
    yield "a declared divergence is reported with its id and event", (
        "DECLARED difference planted (normalize/test.toml)" in report(entry["id"], None, outcome)
        and label(oracle[1]) in report(entry["id"], None, outcome))
    yield "a declared divergence does not fail the run", not failing("declared")
    yield "a declared divergence before the entry's gate is behind it", grade(declared, gate=second)[0] == "behind"
    yield "a declaration for another entry", grade({**declared, "entries": ["another-*"]})[0] == "diverged"
    yield "a declaration for another stage", grade(
        {**declared, "stage": next(name for name in ranks if name != stage)})[0] == "diverged"
    yield "a declaration for another field", grade({**declared, "field": "other"})[0] == "diverged"
    flipped = [oracle[0], {**oracle[1], "verdict": "flipped"}, *oracle[2:]]
    yield "a verdict flip at a declared stage", grade(declared, port=flipped)[0] == "diverged"
    yield "a declaration without entries names no ladder entry", grade(
        {key: value for key, value in declared.items() if key != "entries"})[0] == "diverged"
    yield "a declaration does not touch an agreeing port", grade(declared, port=oracle)[0] in ("agree", "ahead")

    def loads(*tables):
        try:
            return bool(load_declarations(ranks, [(Path(f"T{n}.toml"), table) for n, table in enumerate(tables)],
                                          {entry["id"], "other-entry"}))
        except Harness:
            return False

    good = {key: value for key, value in declared.items() if key != "slice"}
    yield "a declaration loads", loads({"probe": [good]})
    yield "a declaration with python and rust texts loads", loads(
        {"probe": [{**{key: value for key, value in good.items() if key != "reason"}, "python": "a", "rust": "b"}]})
    yield "a declaration without a stage", not loads({"probe": [{**good, "stage": ""}]})
    yield "a declaration at an undeclared stage", not loads({"probe": [{**good, "stage": "nowhere"}]})
    yield "a declaration without a reason", not loads({"probe": [{**good, "reason": ""}]})
    for pattern in ("*", "*-*", "?*", "[a-z]*", entry["id"][:-1] + "*"):
        yield f"a declaration of entries {pattern!r}", not loads({"probe": [{**good, "entries": [pattern]}]})
    yield "a declaration of an entry the corpus lacks", not loads({"probe": [{**good, "entries": ["no-such-entry"]}]})
    yield "a declaration of two exact entries loads", loads({"probe": [{**good, "entries": [entry["id"], "other-entry"]}]})
    yield "a declaration with entries and no field", not loads(
        {"probe": [{key: value for key, value in good.items() if key != "field"}]})
    for pattern in ("*", "pla*", "?lanted"):
        yield f"a declaration of field {pattern!r}", not loads({"probe": [{**good, "field": pattern}]})
    yield "a declaration without entries or field loads", loads(
        {"probe": [{key: value for key, value in good.items() if key not in ("entries", "field")}]})
    yield "two declarations with one id", not loads({"probe": [good]}, {"probe": [good]})
    yield "a normalize table that is neither rule nor probe", not loads({"probe": [good], "probes": []})
    try:
        load_declarations(ranks)
        yield "the declarations of normalize/*.toml load", True
    except Harness as error:
        yield f"the declarations of normalize/*.toml load ({error})", False


def readme_samples():
    """Every ```toml block of README.md, parsed."""
    for number, text in enumerate(re.findall(r"```toml\n(.*?)```", (HERE / "README.md").read_text(), re.S)):
        try:
            yield number, tomllib.loads(text)
        except tomllib.TOMLDecodeError as error:
            raise Harness(f"README.md: TOML sample {number} does not parse: {error}") from error


def sample_cases(stream, ranks):
    """README.md's samples are used as written: each must load like the file it stands for.

    `stream(entry)` is the oracle's stream of a corpus entry, or None when it was not run.
    """
    import rowdiff
    corpus = load_corpus()
    tables = ("entry", "gate", "row", "rule", "probe", "mask")
    try:
        samples = list(readme_samples())
    except Harness as error:
        yield str(error), False
        return
    yield "README.md shows a sample of every file", {key for _, sample in samples for key in sample} >= set(tables)
    for number, sample in samples:
        good = bool(sample) and set(sample) <= set(tables)
        for entry in sample.get("entry", []):
            good = good and entry["kind"] in KINDS and all(len(pair) == 2 for pair in entry["revisions"])
        for gate in sample.get("gate", []):
            gate = {**gate, "slice": "README"}
            named = [entry for entry in corpus.values() if any(gates_of(entry, [gate], gate.get("mode", "port")))]
            good = good and bool(named)
            for entry in named if gate.get("mode", "port") == "port" else ():
                oracle = stream(entry["id"])
                if oracle is None:
                    continue
                # The gate names a position of the entry's real stream and holds a port that stops there.
                try:
                    count = gate_position(gate, oracle, ranks)
                    stopped = oracle if count == len(oracle) else [
                        *oracle[:count], dict(oracle[count], stage="unported", at=located(oracle[count])),
                        dict(oracle[count], stage="end", exit=2)]
                    good = good and judge_port(entry, oracle, stopped, [gate], None, ranks)["status"] in (
                        "partial", "agree")
                except Harness:
                    good = False
        for row in sample.get("row", []):
            good = good and not rowdiff.row_faults(row, corpus)
        for rule in sample.get("rule", []):
            good = good and not rowdiff.rule_faults(rule)
        for declaration in sample.get("probe", []):
            good = good and not probe_faults(declaration, ranks, set(corpus))
        for mask in sample.get("mask", []):
            good = good and not mask_faults(mask, ranks, set(corpus))
        yield f"README.md TOML sample {number} loads and runs", good


def command_diff(args):
    ranks, _, _ = load_gates()
    outcome = compare_streams(read_stream(args.left), read_stream(args.right), ranks, args.through,
                              not args.optional, volatile())
    print(report(f"{args.left} {args.right}", args.through, outcome))
    return int(outcome["status"] == "diverged")


def command_list(_args):
    ranks, gates, _ = load_gates()
    print("stages:", " ".join(ranks))
    for entry in load_corpus().values():
        port = "; ".join(dict.fromkeys(gate_text(gate) for gate in gates_of(entry, gates, "port")))
        print(f"{entry['id']:28} {entry['kind']:10} {entry['slice']:4} "
              f"self through {required_through(entry, gates, ranks, 'self') or '-':12} port gates: {port or 'NONE'}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    run = commands.add_parser("run", help="probe corpus entries with two commands and compare")
    python = f"{shlex.quote(sys.executable)} {shlex.quote(str(HERE / 'probe.py'))}"
    run.add_argument("--left", default=python, help="probe command; the request path is appended")
    run.add_argument("--right", default=python)
    run.add_argument("--mode", choices=("self", "port"),
                     help="which gates apply: the oracle against itself (the default without --right), "
                          "or the port against the oracle")
    run.add_argument("--slice", action="append", default=[], help="run only the entries this slice's gates name")
    run.add_argument("--allow-ahead", action="store_true",
                     help="port mode: report an entry ahead of its gate without failing (for the merged "
                          "result of two changes that each passed)")
    run.add_argument("--base", help="port mode: the commit whose gates may not be lowered "
                                    "(default: where this branch left origin/main)")
    run.add_argument("--entry", action="append", default=[])
    run.add_argument("--exporter", default=str(release_dir() / "examples/symbolic_input"))
    run.add_argument("--examples", help="specifications directory of the pinned Examples corpus")
    run.add_argument("--recomp", help="directory printed by fetch-recomp-inputs.py")
    run.add_argument("--work", help="keep requests, documents and streams here")
    run.add_argument("--dump", help="on a divergence, write both sides' diagrams of that event here")
    run.add_argument("--jobs", type=int, default=4)
    run.add_argument("--json", action="store_true", help="one JSON line per entry")
    run.set_defaults(function=command_run)
    diff = commands.add_parser("diff", help="compare two saved streams")
    diff.add_argument("left")
    diff.add_argument("right")
    diff.add_argument("--through")
    diff.add_argument("--optional", action="store_true", help="an unported event ends the comparison in agreement")
    diff.set_defaults(function=command_diff)
    selftest = commands.add_parser("selftest", help="two hash seeds over the corpus, then the planted mutations")
    selftest.add_argument("--entry", action="append", default=[])
    selftest.add_argument("--exporter", default=str(release_dir() / "examples/symbolic_input"))
    selftest.add_argument("--examples")
    selftest.add_argument("--recomp")
    selftest.add_argument("--jobs", type=int, default=4)
    selftest.add_argument("--base", help="check only the corpus entries new or changed since this commit, unless "
                                         "anything else selftest reads changed (CI passes the merge base)")
    selftest.set_defaults(function=command_selftest)
    commands.add_parser("list", help="print the stage order and every corpus entry").set_defaults(function=command_list)
    args = parser.parse_args()
    try:
        return args.function(args)
    except Harness as error:
        print(f"compare: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
