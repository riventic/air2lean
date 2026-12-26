#!/usr/bin/env python3
"""CLI regressions for `--allocator-model translated`, for a root-built translator.

The retained compiler exports (four versions for pages, two for the other fixtures) are accepted only in
translated mode, and the OS boundary only for a Zig version with a reviewed posix.zig. Every
admission is narrow: mutating one fact of an admitted program into the
neighbouring unsupported case fails closed with a stable message. Never builds or invokes
compilers.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
# The retained exports, one directory per Zig version (alloc-arena points it at its own).
AIR = HERE / "air"
TRANSLATED = ["--allocator-model", "translated"]


def load(program, version="0.16.0"):
    air = AIR / version / program
    return {p.name: json.loads(p.read_text()) for p in sorted(air.glob("*.json"))}


def relabel(documents, version):
    """The same AIR claiming another Zig version (the document's and its profile's)."""
    documents = json.loads(json.dumps(documents))
    for document in documents.values():
        document["zig_version"] = version
        document["profile"]["zig_version"] = version
    return documents


def run(binary, documents, flags, prefix):
    with tempfile.TemporaryDirectory(prefix="air2lean-alloc-translated-") as d:
        air = Path(d) / "air"
        air.mkdir()
        for name, document in documents.items():
            (air / name).write_text(json.dumps(document))
        out = Path(d) / "Gen.lean"
        result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "T",
                                 "--prefix", prefix, *flags],
                                text=True, capture_output=True, check=False, timeout=120)
        diagnostics = subprocess.run([str(binary), "--diagnostics-json", str(air), *flags],
                                     text=True, capture_output=True, check=False, timeout=120)
        return result, json.loads(diagnostics.stdout), out.read_text() if out.exists() else ""


def accept(binary, documents, prefix):
    result, report, written = run(binary, documents, TRANSLATED, prefix)
    assert result.returncode == 0 and written, result.stderr
    assert report["status"] == "checked" and report["diagnostics"] == [], report["diagnostics"][:3]


def reject(binary, documents, marker, prefix, flags=TRANSLATED):
    result, report, _ = run(binary, documents, flags, prefix)
    assert result.returncode == 1, (marker, result.stderr)
    assert marker in result.stderr, (marker, result.stderr)
    assert report["status"] == "rejected"
    assert any(marker in d["message"] for d in report["diagnostics"]), (marker, report["diagnostics"][:5])


def walk(body):
    for inst in body:
        yield inst
        for key in ("body", "then", "else"):
            if isinstance(inst.get(key), list):
                yield from walk(inst[key])
        for case in inst.get("cases", []):
            yield from walk(case.get("body", []))


def find(documents, prefix):
    names = [n for n in documents if n.startswith(prefix)]
    assert len(names) == 1, (prefix, names)
    return documents[names[0]]


def mmap_integer(documents, signed=False):
    """Keep the caller intact and give only mmap's protection constant an integer type."""
    documents = json.loads(json.dumps(documents))
    mapping = find(documents, "heap.PageAllocator.map.json")
    call, = (i for i in walk(mapping["body"])
             if i["tag"] == "call" and i["callee"].get("func") == "posix.mmap")
    prot = call["args"][2]
    assert prot["val"] == "3"
    prot["ty"] = len(mapping["types"])
    mapping["types"].append({"k": "int", "signed": signed, "bits": 32, "abi_size": 4, "abi_align": 4})
    return documents


def main(binary):
    page, fba = load("page-linux"), load("fba-linux")
    accept(binary, page, "page.")
    accept(binary, fba, "fba.")
    accept(binary, load("page-macos"), "page.")
    accept(binary, load("fba-macos"), "fba.")
    accept(binary, load("page-linux", "0.17.1"), "page.")
    accept(binary, load("page-macos", "0.17.1"), "page.")
    accept(binary, load("fba-linux", "0.17.1"), "fba.")
    accept(binary, load("fba-macos", "0.17.1"), "fba.")

    # Synthetic signature controls isolate the prot dialect change from PageAllocator's
    # own implementation changes. Only the reviewed representation is accepted.
    bad_prot = "model callee 'posix.mmap' has an incompatible hint/length/prot/flags signature"
    for program in ("page-linux", "page-macos"):
        for version in ("0.15.2", "0.14.1"):
            packed = relabel(load(program), version)
            reject(binary, packed, bad_prot, "page.")
            reject(binary, mmap_integer(packed, signed=True), bad_prot, "page.")
            accept(binary, load(program, version), "page.")
        for version in ("0.16.0", "0.17.1"):
            reject(binary, mmap_integer(load(program, version)), bad_prot, "page.")

    # Std mode keeps the built-in allocator model: the same AIR is rejected, never silently
    # retranslated.
    for flags in (["--allocator-model", "std"], ["--allocator-model=std"]):
        result, report, _ = run(binary, fba, flags, "fba.")
        assert result.returncode == 1 and report["status"] == "rejected", flags
    result, _, _ = run(binary, page, ["--allocator-model", "std"], "page.")
    assert result.returncode == 1

    # Translated mode is the default: the same translation, and the header names a mode that was
    # given.
    field = '"allocator_model":"translated",'
    result, report, plain = run(binary, page, [], "page.")
    assert result.returncode == 0 and report["status"] != "rejected", result.stderr
    result, _, named = run(binary, page, TRANSLATED, "page.")
    assert result.returncode == 0, result.stderr
    assert field in named and named.replace(field, "", 1) == plain

    # An allocator call without the allocator's code has no model to fall back on.
    open_call = {name: doc for name, doc in fba.items() if not name.startswith("mem.Allocator.")}
    assert len(open_call) < len(fba)
    result, report, _ = run(binary, open_call, [], "fba.")
    assert result.returncode == 1 and report["status"] == "rejected"
    assert "has no AIR file and no model" in result.stderr, result.stderr

    # Flag spelling.
    for flags, marker in ((["--allocator-model", "both"], "invalid --allocator-model"),
                          (TRANSLATED + TRANSLATED, "duplicate --allocator-model")):
        result, _, _ = run(binary, fba, flags, "fba.")
        assert result.returncode == 1 and marker in result.stderr, (flags, result.stderr)
    result, _, _ = run(binary, fba, ["--allocator-model=translated"], "fba.")
    assert result.returncode == 0, result.stderr

    # A translated function cannot reuse a trusted OS model name.
    clash = dict(page)
    clash["posix.mmap.json"] = dict(find(page, "debug.assert"), name="posix.mmap")
    reject(binary, clash, "conflicts with built-in std model 'posix.mmap'", "page.")

    # posix.mmap's result must admit OutOfMemory, the only error the OS model returns.
    mutated = json.loads(json.dumps(page))
    m = find(mutated, "heap.PageAllocator.map.json")
    for inst in walk(m["body"]):
        if inst.get("tag") == "call" and inst["callee"].get("func") == "posix.mmap":
            error_set = m["types"][m["types"][inst["ty"]]["error"]]
            error_set["errors"] = [e for e in error_set["errors"] if e != "OutOfMemory"]
    reject(binary, mutated, "model callee 'posix.mmap' has an incompatible", "page.")

    # The flag structs must be std's own types by module identity: a root module's `os.zig`
    # keeps the bare key `os.linux.MAP...`, so the name alone does not admit it.
    mutated = json.loads(json.dumps(page))
    m = find(mutated, "heap.PageAllocator.map.json")
    for ty in m["types"]:
        if isinstance(ty, dict) and str(ty.get("name", "")).startswith("os.linux.MAP__"):
            ty["module"] = "root"
    reject(binary, mutated, "model callee 'posix.mmap' has an incompatible", "page.")

    # A weak compare-exchange of the pointer hint is a pointer atomic of the thread model
    # (C09, `Zig.cmpxchgWeakPtrC`), as in std mode.
    mutated = json.loads(json.dumps(page))
    m = find(mutated, "heap.PageAllocator.map.json")
    for inst in walk(m["body"]):
        if inst.get("tag") == "cmpxchg_strong":
            inst["tag"] = "cmpxchg_weak"
    accept(binary, mutated, "page.")

    # The integer sentinel: only a nonzero, aligned address is admitted.
    for address, in ((0,), (3,)):
        mutated = json.loads(json.dumps(fba))
        hit = False
        for document in mutated.values():
            for inst in walk(document["body"]):
                for arg in inst.get("args", []):
                    payload = arg.get("payload", {}) if isinstance(arg, dict) else {}
                    pointer = payload.get("ptr") if isinstance(payload, dict) else None
                    if isinstance(pointer, dict) and pointer.get("unsupported") == "int":
                        pointer["off"] = address
                        hit = True
        assert hit
        reject(binary, mutated, "a pointer constant without a global (int)", "fba.")

    # `@returnAddress` must be a usize.
    mutated = json.loads(json.dumps(fba))
    alloc = find(mutated, "mem.Allocator.alloc__anon_")
    alloc["types"].append({"k": "bool", "abi_size": 1, "abi_align": 1})
    for inst in walk(alloc["body"]):
        if inst.get("tag") == "ret_addr":
            inst["ty"] = len(alloc["types"]) - 1
    reject(binary, mutated, "@returnAddress must have type usize", "fba.")
    print("alloc-translated CLI regressions passed")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
