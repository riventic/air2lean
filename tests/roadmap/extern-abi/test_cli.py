#!/usr/bin/env python3
"""The C-ABI conversion at a bound extern call through the CLI and --diagnostics-json
(docs/c-frontend.md §libc boundary): what it converts, and the pairs it leaves rejected.
Usage: test_cli.py <air2lean>."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
AIR = HERE / "air" / "0.17.1"
ORDER = HERE / "air-order" / "0.17.1"
REJECTED = HERE / "air-reject" / "0.17.1"
FNPTR_REJECTED = HERE / "air-fnptr-reject"
FLAGS = ("--allocator-model", "translated", "--assume-weak-exports")

# function of fnptr_reject.zig -> parts of its CALLEE_EXTERN_UNBOUND message
FNPTR_REJECTS = {
    # Two function types that no pointer conversion relates.
    "variadic": ["the source function type 'fn (c_int, ...) callconv(.c) c_int' names a variadic parameter list"],
    "convention": ["the target function type 'fn (c_short) callconv(", ".x86_64_win = ",
                   "names a calling convention other than C's"],
    "noalias_param": ["names a `noalias` parameter"],
    "alignment": ["the target type asserts the function alignment 16 and the source type only 1"],
    "data": ["one is a function pointer and the other a data pointer"],
    # A call through the converted pointer whose values the pointer rules do not cover.
    "width": ["converts the function pointer of its parameter 0", "can reach 'fnptr_reject.wide'",
              "in its parameter 0 type", "is not a pointer"],
    "count": ["can reach 'fnptr_reject.single'", "in its parameter count"],
    "result": ["can reach 'fnptr_reject.nothing'", "in its result type", "is not a pointer"],
    "structs": ["can reach 'fnptr_reject.sum'", "in its parameter 0 type", "is not a pointer"],
    "nested": ["converts the function pointer of the parameter 0 of 'fnptr_reject.nest'",
               "can reach 'fnptr_reject.Definitions.small'", "is not a pointer"],
}


def stage(tmp, source, edits=None):
    """A copy of `source` in `tmp` with its export table: `edits` maps a function name to a
    JSON-editing function."""
    out = Path(tempfile.mkdtemp(dir=tmp))
    for path in source.glob("*.json"):
        data = json.loads(path.read_text())
        if edits and data["name"] in edits:
            edits[data["name"]](data)
        (out / path.name).write_text(json.dumps(data))
    shutil.copyfile(source / "export-table.air2lean", out / "export-table.air2lean")
    return out


def translate(exe, air, tmp, flags=FLAGS):
    out = Path(tmp) / "Out.lean"
    result = subprocess.run([exe, str(air), "-o", str(out), "--namespace", "T", *flags],
                            capture_output=True, text=True, timeout=120)
    return result, out


def rejects(exe, air, needle, tmp, flags=FLAGS):
    result, _ = translate(exe, air, tmp, flags)
    assert result.returncode == 1, (needle, result.returncode, result.stderr)
    assert needle in result.stderr, (needle, result.stderr)


def diagnostics(exe, air):
    result = subprocess.run([exe, "--diagnostics-json", str(air), *FLAGS], capture_output=True,
                            text=True, timeout=120)
    assert result.returncode == 1, result.stdout
    return {(d["code"], d["function"]): d["message"] for d in json.loads(result.stdout)["diagnostics"]}


def calls(data, symbol):
    """The instructions that call the extern `symbol`."""
    pending, found = list(data["body"]), []
    while pending:
        inst = pending.pop()
        if inst.get("callee", {}).get("extern") == symbol:
            found.append(inst)
        pending += inst.get("body", []) + inst.get("then", []) + inst.get("else", [])
        pending += [i for case in inst.get("cases", []) for i in case["body"]]
    assert found, symbol
    return found


def main(exe):
    with tempfile.TemporaryDirectory() as tmp:
        # The translate-c declarations bind to Zig's libc definitions through the conversion:
        # the sentinel and non-null of `[*:0]const c_char` (strcmp, strrchr, memrchr's result),
        # the alignment of `?[*]align(16) u8` (malloc_usable_size).
        result, out = translate(exe, AIR, tmp)
        assert result.returncode == 0, result.stderr
        text = out.read_text()
        for req in ("{ nonNull := true, align := 1, sentinel := some (0 : BitVec 8) }",
                    "Zig.abiPtrOpt ({ nonNull := false, align := 16, sentinel := none }"):
            assert req in text, req
        assert "zigc_c_string_strcmp (← Zig.callM (Zig.abiPtr" in text

        # Zig's libc defines its functions weakly: the binding needs EXT-07.
        rejects(exe, AIR, "extern function 'strcmp' has only the weak definition", tmp,
                flags=("--allocator-model", "translated"))

        # A sentinel the export does not record as a value is not converted.
        def no_sentinel_byte(d):
            for t in d["types"]:
                t.pop("sentinel_byte", None)
        rejects(exe, stage(tmp, AIR, {"c.string.strcmp": no_sentinel_byte}),
                "extern function 'strcmp' differs from its definition 'zigc:c.string.strcmp' in its "
                "parameter 0 type, which the C-ABI conversion does not cover: the target type has a "
                "sentinel without an exported byte value", tmp)

        # A function that calls the definition directly beside the converted extern call: the
        # rename would make the two calls one callee with two signatures.
        def direct_too(d):
            calls(d, "strcmp")[0]["callee"] = {"ty": 10, "func": "c.string.strcmp", "module": "zigc",
                                               "noreturn": False}
        rejects(exe, stage(tmp, AIR, {"abi.cmp_case": direct_too}),
                "which this function also calls without it (CALLEE_AMBIGUOUS)", tmp)

        # A non-pointer difference stays rejected (the conversion is for pointers only).
        def wider_result(d):
            d["types"].append({"k": "int", "signed": False, "bits": 64, "abi_size": 8, "abi_align": 8})
            for inst in calls(d, "strcmp"):
                inst["ty"] = len(d["types"]) - 1
            next(e for e in d["externs"] if e["name"] == "strcmp")["ret"] = len(d["types"]) - 1
        rejects(exe, stage(tmp, AIR, {"abi.cmp_case": wider_result}),
                "in its result type, which the C-ABI conversion does not cover", tmp)

        # A comparator without AIR in the set: libc's calls of it cannot convert to its type.
        without = stage(tmp, ORDER)
        (without / "order.down.json").unlink()
        rejects(exe, without, "from 'fn (?*const anyopaque, ?*const anyopaque) callconv(.c) c_int' to "
                "'fn (*const anyopaque, *const anyopaque) callconv(.c) c_int', and the call of that "
                "type in 'zigc:c.stdlib.qsort__struct_1.wrap' (inst 11) can reach 'order.down': "
                "'order.down' has no AIR in the set", tmp)

        # A comparator type with Zig's own calling convention whose parameter names C's (an edited
        # export: the compiler refuses such a parameter in an extern declaration).
        def zig_convention(d):
            for t in d["types"]:
                if t.get("name", "").endswith("?*const anyopaque) callconv(.c) c_int"):
                    t["name"] = "fn (?*const fn () callconv(.c) void, ?*const anyopaque) c_int"
        rejects(exe, stage(tmp, ORDER, {"order.sort_case": zig_convention}),
                "names a function type without a calling convention", tmp)

        # The function pointers the conversion leaves rejected (fnptr_reject.zig), one per function,
        # on every Zig version: the reasons read the function type's name as each compiler prints it.
        versions = sorted(FNPTR_REJECTED.iterdir())
        assert len(versions) == 4, versions
        for air in versions:
            found = diagnostics(exe, air)
            for name, needles in FNPTR_REJECTS.items():
                message = found[("CALLEE_EXTERN_UNBOUND", f"fnptr_reject.{name}")]
                for needle in needles:
                    assert needle in message, (air.name, name, needle, message)
            unbound = {function for code, function in found if code == "CALLEE_EXTERN_UNBOUND"}
            assert unbound == {f"fnptr_reject.{name}" for name in FNPTR_REJECTS}, (air.name, unbound)

        # The other pairs the conversion leaves rejected (rejected.c): the 4-byte sentinel of
        # wcschr, and a call through a pointer to strcmp: no bound extern call converts it (the
        # indirect call's signature check).
        found = diagnostics(exe, REJECTED)
        wide = found[("CALLEE_EXTERN_UNBOUND", "rejected.has_wide")]
        assert "'wcschr' differs from its definition 'zigc:c.wchar.wcschr'" in wide, wide
        assert "a sentinel without an exported byte value" in wide, wide
        pointer = found[("SIGNATURE_FAILURE", "rejected.via_pointer")]
        assert "callee 'zigc:c.string.strcmp' has an incompatible argument 0 type" in pointer, pointer
    print("extern-abi test_cli: ok")


if __name__ == "__main__":
    main(sys.argv[1])
