#!/usr/bin/env python3
"""Tuple-in-memory CLI regressions for a built translator (`test_cli.py <air2lean>`, L07).

Each case edits the committed 0.17.1 export of `tuple_memory.storeLoad` (the tuple
`struct { u8, u32, u8 }`: offsets 0, 4, 8, 12 bytes, alignment 4) and requires a stable
rejection: a layout that is not the tuple rule (fields out of declaration order, padding
dropped), a comptime field with runtime bits, a size that is not a multiple of the alignment
(`docs/upstream/tuple-size-alignment.md`). The unedited export translates. Never builds or
invokes a compiler.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EXPORT = HERE / "air" / "0.17.1" / "tuple_memory" / "tuple_memory.storeLoad.json"


def translate(binary, document, directory):
    air = directory / "air"
    air.mkdir()
    (air / EXPORT.name).write_text(json.dumps(document))
    out = directory / "Gen.lean"
    out.write_text("sentinel\n")
    result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "T",
                             "--prefix", "tuple_memory."], text=True, capture_output=True,
                            check=False, timeout=120)
    return result, out


def reject(binary, document, marker):
    with tempfile.TemporaryDirectory(prefix="air2lean-tuple-memory-") as d:
        result, out = translate(binary, document, Path(d))
        assert result.returncode == 1, (marker, result.returncode, result.stderr)
        assert marker in result.stderr, (marker, result.stderr)
        assert out.read_text() == "sentinel\n", "a rejected input replaced the output"


def tuple3(document):
    """The tuple type `struct { u8, u32, u8 }` of the export."""
    found = [t for t in document["types"] if t.get("k") == "tuple" and len(t["fields"]) == 3]
    assert len(found) == 1, found
    t = found[0]
    assert [f["offset"] for f in t["fields"]] == [0, 4, 8] and t["abi_size"] == 12, t
    return t


def main():
    binary = Path(sys.argv[1])
    base = json.loads(EXPORT.read_text())
    with tempfile.TemporaryDirectory(prefix="air2lean-tuple-memory-") as d:
        result, _ = translate(binary, base, Path(d))
        assert result.returncode == 0, result.stderr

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

    # A comptime field (`struct { u8, comptime u32 = 5, u8 }`'s marker): no storage.
    doc = copy.deepcopy(base)
    tuple3(doc)["fields"][1]["comptime"] = True
    reject(binary, doc, "a comptime field (no runtime storage)")

    # An alignment above the largest field alignment.
    doc = copy.deepcopy(base)
    tuple3(doc)["abi_align"] = 8
    reject(binary, doc, "its alignment 8 is not its largest field alignment 4")

    # A zero-bit field's alignment (`struct { u8, [0]u64 }`: size 1, alignment 8): a `[0]u64`
    # field appended, the size left at 12.
    doc = copy.deepcopy(base)
    t = tuple3(doc)
    u64 = len(doc["types"])
    doc["types"].append({"k": "int", "signed": False, "bits": 64, "abi_size": 8, "abi_align": 8})
    zero = len(doc["types"])
    doc["types"].append({"k": "array", "len": 0, "child": u64, "sentinel": False,
                         "abi_size": 0, "abi_align": 8})
    t["fields"].append({"ty": zero, "offset": 0})
    t["abi_align"] = 8
    reject(binary, doc, "its size 12 is not a multiple of its alignment 8")

    print("tuple-memory CLI regressions passed (1 accepted, 6 rejected)")


if __name__ == "__main__":
    main()
