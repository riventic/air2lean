#!/usr/bin/env python3
"""B1 `noreturn` in memory: CLI checks for a root-built translator.

Every export of `exports.json` translates (`air/<version>`: `?noreturn` fields as in
`std.Io.Threaded.Thread`, `[3]?noreturn`, a pointer to a `?noreturn`; `air-capture/<version>`:
the value capture of an `E!noreturn`, whose 0.14.1 export ends a dead branch with an
`unwrap_errunion_payload` of type `noreturn`). Sema folds every read of a `?noreturn` (it has one
value), so the pointer operations are edits of the 0.17.1 export of `waiterPtrNull`:

* `is_non_null_ptr` and `optional_payload_ptr_set` on a `*?noreturn` touch no flag byte: the
  first reads the optional's zero bytes (`Zig.load (Option (Empty))`, always `none`), the second
  is the pointer itself; neither is `Zig.optIsSome`/`Zig.optSetSome`, whose flag byte would be
  the next field's;
* an `optional_payload` of a `?noreturn` value and an `unwrap_errunion_payload` of an
  `E!noreturn` (the 0.14.1 capture, its branch made reachable) are `unreach`, `.illegal`;
* rejected, with the output untouched: a load and a store of `noreturn` through a `*noreturn`
  (Zig rejects `*noreturn` in every version), and an exporter layout of `?noreturn` other than
  the model's size 0 and alignment 1, also inside `Thread`.
"""
import copy
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
EXPORTS = (("air", "noreturn_memory.", ("0.17.1", "0.16.0", "0.15.2", "0.14.1")),
           ("air-capture", "capture.", ("0.17.1", "0.16.0", "0.14.1")))
PREFIX = "noreturn_memory."
MEMORY = ("MEMORY_FAILURE", "INSTRUCTION_FAILURE")


def invoke(binary, *argv):
    return subprocess.run([str(binary), *map(str, argv)], capture_output=True, text=True,
                          timeout=120, check=False)


def translate(binary, air, prefix):
    """The translation of `air` (it must succeed)."""
    with tempfile.TemporaryDirectory(prefix="air2lean-noreturn-memory-") as tmp:
        out = Path(tmp) / "Gen.lean"
        result = invoke(binary, air, "-o", out, "--namespace", "N", "--prefix", prefix)
        assert result.returncode == 0, (air, result.stderr)
        return out.read_text()


def reject(binary, air, codes, marker, prefix=PREFIX):
    """Translating `air` fails with `marker` (a code in `codes`); the output is left untouched."""
    with tempfile.TemporaryDirectory(prefix="air2lean-noreturn-memory-") as tmp:
        out = Path(tmp) / "Gen.lean"
        out.write_text("KEEP\n")
        result = invoke(binary, air, "-o", out, "--namespace", "N", "--prefix", prefix)
        assert result.returncode == 1 and marker in result.stderr, (marker, result.returncode,
                                                                    result.stderr)
        assert out.read_text() == "KEEP\n", "a rejected input replaced the output"
    report = invoke(binary, "--diagnostics-json", air)
    assert report.returncode == 1 and report.stderr == "", report
    found = [d for d in json.loads(report.stdout)["diagnostics"] if marker in d["message"]]
    assert found, (marker, report.stdout)
    for d in found:
        assert d["code"] in codes, d
    return 1


def load(directory, name):
    return json.loads((HERE / directory / f"{name}.json").read_text())


def type_id(document, **match):
    """The id of the first type entry with every `match` item."""
    for index, ty in enumerate(document["types"]):
        if all(ty.get(k) == v for k, v in match.items()):
            return index
    raise AssertionError(f"no type {match} in {document['name']}")


def walk(body):
    for inst in body:
        yield inst
        for key in ("body", "then", "else"):
            if isinstance(inst.get(key), list):
                yield from walk(inst[key])
        for case in inst.get("cases", []):
            yield from walk(case["body"])


def with_file(document, name, prefix):
    """A temporary AIR directory holding `document` as function `name`."""
    tmp = tempfile.TemporaryDirectory(prefix="air2lean-noreturn-memory-air-")
    (Path(tmp.name) / f"{prefix}{name}.json").write_text(json.dumps(document))
    return tmp


def ptr_to(document, child):
    """The id of a new `*child` pointer type (`*?noreturn`'s qualifiers)."""
    opt_ptr = document["types"][document["params"][0]]
    document["types"].append(dict(opt_ptr, child=child))
    return len(document["types"]) - 1


def waiter_ptr(body_of):
    """The 0.17.1 `waiterPtrNull(p: *?noreturn) bool` with the body `body_of(document)`."""
    document = load("air/0.17.1", f"{PREFIX}waiterPtrNull")
    document["body"] = [{"id": 0, "tag": "arg", "ty": document["params"][0], "param": 0},
                        *body_of(document)]
    return document


def ret(document, inst_id, value):
    return {"id": inst_id, "tag": "ret_safe", "ty": type_id(document, k="noreturn"),
            "args": [value]}


def is_non_null(document):
    return [{"id": 1, "tag": "is_non_null_ptr", "ty": document["ret"], "args": [{"inst": 0}]},
            ret(document, 2, {"inst": 1})]


def payload_ptr_set(document):
    never_ptr = ptr_to(document, type_id(document, k="noreturn"))
    return [{"id": 1, "tag": "optional_payload_ptr_set", "ty": never_ptr, "args": [{"inst": 0}]},
            ret(document, 2, {"ty": document["ret"], "val": "true"})]


def payload_of_value(document):
    never = type_id(document, k="noreturn")
    optional = type_id(document, k="optional", child=never)
    return [{"id": 1, "tag": "load", "ty": optional, "args": [{"inst": 0}]},
            {"id": 2, "tag": "optional_payload", "ty": never, "args": [{"inst": 1}]}]


def load_noreturn(document):
    never = type_id(document, k="noreturn")
    never_ptr = ptr_to(document, never)
    return [{"id": 1, "tag": "optional_payload_ptr", "ty": never_ptr, "args": [{"inst": 0}]},
            {"id": 2, "tag": "load", "ty": never, "args": [{"inst": 1}]}]


def store_noreturn(document):
    never = type_id(document, k="noreturn")
    never_ptr = ptr_to(document, never)
    void = document["types"].index({"k": "void", "abi_size": 0, "abi_align": 1})
    return [{"id": 1, "tag": "optional_payload_ptr", "ty": never_ptr, "args": [{"inst": 0}]},
            {"id": 2, "tag": "store_safe", "ty": void,
             "args": [{"inst": 1}, {"ty": never, "undef": True}]},
            ret(document, 3, {"ty": document["ret"], "val": "true"})]


def reachable_capture():
    """The 0.14.1 capture with its `|_|` branch on `is_non_err` instead of `false`."""
    document = load("air-capture/0.14.1", "capture.failedCode")
    branch = next(i for i in walk(document["body"])
                  if i["tag"] == "cond_br" and i["args"][0].get("val") == "false")
    payload = branch["then"][0]
    assert payload["tag"] == "unwrap_errunion_payload", payload
    operand = payload["args"][0]
    flag = max(i["id"] for i in walk(document["body"])) + 1
    branch["args"] = [{"inst": flag}]
    container = next(i for i in walk(document["body"]) if branch in i.get("body", []))
    container["body"].insert(container["body"].index(branch),
                             {"id": flag, "tag": "is_non_err", "ty": type_id(document, k="bool"),
                              "args": [operand]})
    return document


def run_case(binary, document, name, prefix=PREFIX):
    with with_file(document, name, prefix) as air:
        return translate(binary, air, prefix)


def check(binary):
    checks = 0
    for directory, prefix, versions in EXPORTS:
        for version in versions:
            translate(binary, HERE / directory / version, prefix)
            checks += 1
    # No flag byte: the zero bytes of `?noreturn` are read, the payload pointer is the pointer.
    gen = run_case(binary, waiter_ptr(is_non_null), "waiterPtrNull")
    assert "Zig.load (Option (Empty))" in gen and "optIsSome" not in gen, gen
    gen = run_case(binary, waiter_ptr(payload_ptr_set), "waiterPtrNull")
    assert "optSetSome" not in gen, gen
    checks += 2
    # A payload projection of `noreturn` is `unreach`: the body ends there, `.illegal`.
    gen = run_case(binary, waiter_ptr(payload_of_value), "waiterPtrNull")
    assert re.search(r"throw \(\.site \w+ \d+ \.illegal\)", gen) and "optPayload" not in gen, gen
    gen = run_case(binary, reachable_capture(), "failedCode", prefix="capture.")
    assert re.search(r"throw \(\.site \w+ \d+ \.illegal\)", gen) and "unwrapPayload" not in gen, gen
    checks += 2
    # No `noreturn` value in memory.
    marker = "an access of a `noreturn` value in memory"
    for edit in (load_noreturn, store_noreturn):
        with with_file(waiter_ptr(edit), "waiterPtrNull", PREFIX) as air:
            checks += reject(binary, air, MEMORY, marker)
    # The exporter's `?noreturn` layout must be the model's: alone (read by `is_non_null_ptr`),
    # and inside `Thread`, where a byte at 12 would overlap `cancel_protection`.
    for name, document, codes, marker in (
            ("waiterPtrNull", waiter_ptr(is_non_null), MEMORY,
             "size 0 and alignment 1, the compiler 1 and 1"),
            ("threadInit", load("air/0.17.1", f"{PREFIX}threadInit"), ("TYPE_FAILURE",),
             "fields at offsets 12 and 12 overlap")):
        never = type_id(document, k="noreturn")
        document["types"][type_id(document, k="optional", child=never)]["abi_size"] = 1
        with with_file(document, name, PREFIX) as air:
            checks += reject(binary, air, codes, marker)
    return checks


def main():
    if len(sys.argv) != 2:
        print("usage: test_cli.py TRANSLATOR", file=sys.stderr)
        return 2
    print(f"noreturn-memory CLI: {check(Path(sys.argv[1]))} checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
