#!/usr/bin/env python3
"""The file format of the assurance report of scripts/assumptions.py (docs/assumptions-audit.md#report-file).

    python3 scripts/assurance_report.py REPORT      print the report as indented plain JSON

The report repeats itself: a theorem carries its graph node's dependency list, and every name
occurs in thousands of lists. The file therefore holds each distinct value once, and a value refers
to its parts by index. Nothing is left out: `decode(encode(report)) == report` for every report, so a
reader checks what it would check on the plain report. Every reader goes through `decode`, which
refuses a file it cannot decode exactly.

    {"format": FORMAT, "schema_version": 2, "atoms": [...], "shapes": [...], "rows": [...]}

- `atoms`: the distinct strings, numbers, booleans and null.
- `shapes`: the distinct key lists of the objects.
- `rows`: the distinct arrays `[0, part...]` and objects `[s, part...]`, whose keys are `shapes[s - 1]`.
  A part is an index into the atoms followed by the rows before this one, so no value contains
  itself. The last row is the report.

Equal parts of a decoded report are one Python object: copy before changing a part in place.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

FORMAT = "air2lean-assurance-report"
SCHEMA = 2  # of the file; the report inside keeps its own `schema_version`
FIELDS = {"format", "schema_version", "atoms", "shapes", "rows"}
# The size limits follow from one stated capacity, the theorems of an all-shipped report, times what
# a theorem may take on average with its share of the graph. Measured on 2026-12-25 (62397
# theorems): 1056 bytes and 315 values each (the plain JSON took 5738 bytes).
THEOREM_CAPACITY = 200_000
THEOREM_BYTES = 1536
THEOREM_VALUES = 512
MAX_BYTES = THEOREM_CAPACITY * THEOREM_BYTES
MAX_VALUES = THEOREM_CAPACITY * THEOREM_VALUES  # written out: a small file may share its way to a huge value
MAX_DEPTH = 64


def demand(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError("assurance report file: " + message)


def encode(report: dict) -> dict:
    """The file's JSON value for `report`, a tree of JSON values. Deterministic in key order."""
    atoms: dict = {}
    shapes: dict[tuple, int] = {}
    rows: dict[tuple, int] = {}

    def add(value) -> int:
        """An atom's index i, or -1 - i for row i (the atom count is not known yet)."""
        if type(value) is str:
            return atoms.setdefault(value, len(atoms))
        if type(value) is list:
            row = (0, *map(add, value))
        elif type(value) is dict:
            demand(all(type(key) is str for key in value), "an object key is not a string")
            row = (shapes.setdefault(tuple(value), len(shapes) + 1), *map(add, value.values()))
        else:  # By its JSON text, in a tuple: 1, 1.0, true and "1" are four atoms.
            return atoms.setdefault((json.dumps(value, allow_nan=False),), len(atoms))
        return -1 - rows.setdefault(row, len(rows))

    add(report)
    last = len(atoms) - 1
    return {"format": FORMAT, "schema_version": SCHEMA,
            "atoms": [atom if type(atom) is str else json.loads(atom[0]) for atom in atoms],
            "shapes": [list(shape) for shape in shapes],
            "rows": [[shape, *(part if part >= 0 else last - part for part in parts)] for shape, *parts in rows]}


def is_encoded(document) -> bool:
    return isinstance(document, dict) and document.get("format") == FORMAT


def decode(document) -> dict:
    """The report of a file's JSON value; ValueError when the file is anything but one exact report."""
    demand(is_encoded(document), f"not in the {FORMAT} format; re-run scripts/assumptions.py")
    version = document.get("schema_version")
    demand(type(version) is int and version == SCHEMA, f"unsupported schema version {version!r}, expected {SCHEMA}")
    demand(set(document) == FIELDS, f"missing or unknown fields: {sorted(set(document) ^ FIELDS)}")
    atoms, shapes, rows = document["atoms"], document["shapes"], document["rows"]
    demand(all(type(table) is list for table in (atoms, shapes, rows)), "a table is not an array")
    demand(not any(isinstance(atom, (list, dict)) for atom in atoms), "an atom is an array or object")
    demand(len(set(map(json.dumps, atoms))) == len(atoms), "duplicate atom")
    demand(all(type(shape) is list and all(type(key) is str for key in shape) and len(set(shape)) == len(shape)
               for shape in shapes), "a shape is not a list of distinct keys")
    demand(len(set(map(tuple, shapes))) == len(shapes), "duplicate shape")
    demand(all(type(row) is list and row and set(map(type, row)) == {int} for row in rows),
           "a row is not a nonempty list of indices")
    demand(len(set(map(tuple, rows))) == len(rows), "duplicate row")
    values, sizes, depths = list(atoms), [1] * len(atoms), [0] * len(atoms)
    for shape, *parts in rows:
        demand(not parts or (min(parts) >= 0 and max(parts) < len(values)), "unknown index in a row")
        demand(0 <= shape <= len(shapes), "unknown shape index in a row")
        sizes.append(1 + sum([sizes[part] for part in parts]))
        depths.append(1 + max([depths[part] for part in parts], default=0))
        demand(sizes[-1] <= MAX_VALUES and depths[-1] <= MAX_DEPTH, "the report exceeds the value or nesting bound")
        value = [values[part] for part in parts]
        if shape:
            keys = shapes[shape - 1]
            demand(len(keys) == len(value), "an object row does not match its shape's fields")
            value = dict(zip(keys, value))
        values.append(value)
    demand(bool(rows) and type(values[-1]) is dict, "the last row is not an object")
    return values[-1]


def plain(document):
    """The report of a file's JSON value in the report format; any other JSON value as it is."""
    return decode(document) if is_encoded(document) else document


def dumps(report: dict) -> str:
    """The file's text, refused here when it is over the capacity its readers accept."""
    demand(len(report.get("theorems", ())) <= THEOREM_CAPACITY, f"more than {THEOREM_CAPACITY} theorems")
    text = json.dumps(encode(report), separators=(",", ":")) + "\n"
    demand(len(text) <= MAX_BYTES, f"over {MAX_BYTES} bytes")  # ASCII: a character is a byte
    return text


def load(path: Path) -> dict:
    """The report in the file at `path`."""
    with open(path, "rb") as stream:
        raw = stream.read(MAX_BYTES + 1)
    demand(len(raw) <= MAX_BYTES, f"over {MAX_BYTES} bytes: {path}")
    return decode(json.loads(raw))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: assurance_report.py REPORT")
    json.dump(load(Path(sys.argv[1])), sys.stdout, indent=2)
    print()
