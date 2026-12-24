#!/usr/bin/env python3
"""Tuple-in-memory CLI regressions for a built translator (`test_cli.py <air2lean>`, L07).

Each case edits the committed 0.17.1 export of `tuple_memory.storeLoad` (the tuple
`struct { u8, u32, u8 }`: offsets 0, 4, 8, 12 bytes, alignment 4) and requires a stable
rejection: a layout that is not the tuple rule (fields out of declaration order, padding
dropped), a size that is not a multiple of the alignment, an alignment above the largest field
alignment. The real export of such a size (`docs/upstream/tuple-size-alignment.md`) is
`zero_align.zig`'s row of `check.sh`. Edits of `tuple_fields.zig`'s exports: an instruction that
addresses a comptime field, a constant with a comptime field on a self-hosted backend of 0.15.2, and
a coercion into an error set that lacks a source error. The unedited exports translate. Never
builds or invokes a compiler.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EXPORT = HERE / "air" / "0.17.1" / "tuple_memory" / "tuple_memory.storeLoad.json"


def translate(binary, document, directory, *args):
    air = directory / "air"
    air.mkdir()
    (air / EXPORT.name).write_text(json.dumps(document))
    out = directory / "Gen.lean"
    out.write_text("sentinel\n")
    result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "T",
                             "--prefix", "tuple_memory.", *args], text=True, capture_output=True,
                            check=False, timeout=120)
    return result, out


ACCEPTED, REJECTED = [], []


def reject(binary, document, marker, *args):
    REJECTED.append(marker)
    with tempfile.TemporaryDirectory(prefix="air2lean-tuple-memory-") as d:
        result, out = translate(binary, document, Path(d), *args)
        assert result.returncode == 1, (marker, result.returncode, result.stderr)
        assert marker in result.stderr, (marker, result.stderr)
        assert out.read_text() == "sentinel\n", "a rejected input replaced the output"


def field_pointers(body, old, new):
    """The field pointers to field `old` in `body`, readdressed to field `new`; their number."""
    count = 0
    for i in body:
        if i["tag"] == f"struct_field_ptr_index_{old}":
            i["tag"], count = f"struct_field_ptr_index_{new}", count + 1
    return count


def tuple3(document):
    """The tuple type `struct { u8, u32, u8 }` of the export."""
    found = [t for t in document["types"] if t.get("k") == "tuple" and len(t["fields"]) == 3]
    assert len(found) == 1, found
    t = found[0]
    assert [f["offset"] for f in t["fields"]] == [0, 4, 8] and t["abi_size"] == 12, t
    return t


def fields_export(version, function):
    """The export of `tuple_fields.<function>`, which translates."""
    return json.loads((HERE / "air" / version / "tuple_fields" / f"tuple_fields.{function}.json").read_text())


def accept(binary, document, *args):
    ACCEPTED.append(document["name"])
    with tempfile.TemporaryDirectory(prefix="air2lean-tuple-memory-") as d:
        result, _ = translate(binary, document, Path(d), *args)
        assert result.returncode == 0, result.stderr


def main():
    binary = Path(sys.argv[1])
    base = json.loads(EXPORT.read_text())
    accept(binary, base)

    # The fields out of declaration order (an `auto` struct's reordering): offsets 4, 0, 8.
    doc = copy.deepcopy(base)
    fs = tuple3(doc)["fields"]
    fs[0]["offset"], fs[1]["offset"] = 4, 0
    reject(binary, doc, "is not the tuple rule: field 0 is at offset 4")

    # Padding dropped: the last field right after the second, size 9 rounded to 12 kept.
    doc = copy.deepcopy(base)
    tuple3(doc)["fields"][2]["offset"] = 9
    reject(binary, doc, "is not the tuple rule: field 2 is at offset 9")

    # The trailing padding dropped: size 9, not a multiple of the alignment 4.
    doc = copy.deepcopy(base)
    tuple3(doc)["abi_size"] = 9
    reject(binary, doc, "is not the tuple rule: its size 9 is not a multiple of its alignment 4")

    # An alignment above the largest field alignment.
    doc = copy.deepcopy(base)
    tuple3(doc)["abi_align"] = 8
    reject(binary, doc, "its alignment 8 is not its largest field alignment 4")

    # `&gc[2]` readdressed to field 1, the comptime one.
    base = fields_export("0.17.1", "comptimeFieldPtr")
    accept(binary, base)
    doc = copy.deepcopy(base)
    edited = field_pointers(doc["body"], 2, 1)
    assert edited == 1, edited
    reject(binary, doc, "field 1 is a comptime field, which has no runtime storage")

    # The constant items of `ga` on the self-hosted x86_64 backend.
    base = fields_export("0.15.2", "comptimeArray")
    accept(binary, base, "--allow-unqualified-build-mode")
    doc = copy.deepcopy(base)
    doc["profile"]["backend"] = "stage2_x86_64"
    reject(binary, doc, "writes its runtime fields at wrong offsets", "--allow-unqualified-build-mode")

    # `Small!u32` into a set without `Odd`.
    base = fields_export("0.17.1", "widen")
    doc = copy.deepcopy(base)
    large = [t for t in doc["types"] if t.get("errors") == ["Big", "Odd", "Other"]]
    assert len(large) == 1, large
    large[0]["errors"] = ["Big", "Other"]
    reject(binary, doc, "an opaque bitcast involving optional, aggregate or error-union error storage")

    print(f"tuple-memory CLI regressions passed ({len(ACCEPTED)} accepted, {len(REJECTED)} rejected)")


if __name__ == "__main__":
    main()
