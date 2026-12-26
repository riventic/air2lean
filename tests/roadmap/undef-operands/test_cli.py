#!/usr/bin/env python3
"""CLI regressions for `undefined` constant operands, for a root-built translator.

A partly `undefined` constant that a store writes, a function returns or a call passes is explicit undefined
bytes; an `undefined` operand of an instruction that needs its value is rejected with a stable `unsupported_semantics` diagnostic. None is
replaced by a default. Never builds or invokes compilers: the fixtures in air/0.16.0 are
the compiler's export of undef_operands.zig (exports.json). The rejected inputs are that export with
one instruction or type altered in memory: the compiler does not emit them.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
AIR = HERE / "air" / "0.16.0"
GEN = HERE / "UndefOperands" / "Gen.lean"
ARGS = ["--namespace", "UndefOperands", "--prefix", "undef_operands."]
REJECTED = "is outside the subset (`undefined` is never read as a default"


def fixtures():
    return {p.name: json.loads(p.read_text()) for p in sorted(AIR.glob("*.json"))}


def translate(binary, documents, directory):
    air = directory / "air"
    air.mkdir()
    for name, document in documents.items():
        (air / name).write_text(json.dumps(document))
    out = directory / "Gen.lean"
    out.write_text("sentinel\n")
    result = subprocess.run([str(binary), str(air), "-o", str(out), *ARGS], text=True,
                            capture_output=True, check=False, timeout=60)
    return result, out


def accept(binary, documents):
    with tempfile.TemporaryDirectory(prefix="air2lean-undef-operands-") as d:
        result, out = translate(binary, documents, Path(d))
        assert result.returncode == 0, result.stderr
        return out.read_text()


def reject(binary, documents, marker):
    """CLI rejection with `marker`; `--diagnostics-json` reports it as unsupported semantics."""
    with tempfile.TemporaryDirectory(prefix="air2lean-undef-operands-") as d:
        result, out = translate(binary, documents, Path(d))
        assert result.returncode == 1, (marker, result.returncode, result.stderr)
        assert marker in result.stderr and REJECTED in result.stderr, (marker, result.stderr)
        assert out.read_text() == "sentinel\n", "a rejected input replaced the output"
        diagnostics = subprocess.run([str(binary), "--diagnostics-json", str(Path(d) / "air")],
                                     text=True, capture_output=True, check=False, timeout=60)
        assert diagnostics.returncode == 1, diagnostics.stderr
        report = json.loads(diagnostics.stdout)
        hits = [e for e in report["diagnostics"] if marker in e["message"]]
        assert hits, (marker, report)
        assert all(e["code"] == "CONSTANT_FAILURE" and e["category"] == "unsupported_semantics"
                   for e in hits), hits
    return 1


def only(name, edit):
    """One fixture file, `name`, with `edit` applied to it (`edit(document)`)."""
    document = copy.deepcopy(fixtures()[name])
    edit(document)
    return {name: document}


def find_type(document, **keys):
    """The index of the one type of `document` with these keys."""
    found = [i for i, t in enumerate(document["types"]) if all(t.get(k) == v for k, v in keys.items())]
    assert len(found) == 1, (keys, found)
    return found[0]


def u32(document):
    return find_type(document, k="int", bits=32)


def pair_type(document):
    return find_type(document, k="struct", name="undef_operands.Pair")


def pointer(document, child, **changed):
    """A pointer type to `child`, altered from the pointer the first instruction has."""
    return add_type(document, dict(document["types"][document["body"][0]["ty"]], child=child, **changed))


def insert_before_ret(document, instruction):
    """`instruction` as the last instruction before the return, which returns its result."""
    assert document["body"][-1]["tag"] == "ret_safe"
    document["body"].insert(-1, instruction)
    document["body"][-1]["args"] = [{"inst": instruction["id"]}]


def add_type(document, ty):
    document["types"] = document["types"] + [ty]
    return len(document["types"]) - 1


def main():
    binary = Path(sys.argv[1] if len(sys.argv) > 1 else HERE.parents[2] / ".lake/build/bin/air2lean")
    checks = 0

    # Positive: retained translation, byte-identical, with explicit undefined bytes.
    text = accept(binary, fixtures())
    assert text == GEN.read_text(), "fresh translation differs from UndefOperands/Gen.lean"
    pair = ("Zig.storeBytes p0 4 (Zig.writeBytes (Zig.Enc.encode (({ a := (1 : BitVec 32), "
            "b := (0#32) } : Pair) : Pair)) 4 (Array.replicate 4 .undef))")
    assert pair in text, "storePair: field `b` is not undefined bytes"
    assert "(Zig.Enc.encode (({ len := (2 : BitVec 8), buf := (#v[(1 : BitVec 16), (0#16), " \
        "(3 : BitVec 16)] : Vector (BitVec 16) 3) } : Rec) : Rec)) 2 (Array.replicate 2 .undef))" in text
    # The local that receives a partly `undefined` store is a stack block, not a `Locals` value.
    assert "def localB  : Zig.MemM (BitVec 32) := do\n  let s0 ← Zig.allocStack 8 4" in text
    assert "Zig.store (α := Pair)" not in text and " s := ({" not in text
    checks += 1

    store = "undef_operands.storePair.json"
    local = "undef_operands.localB.json"

    # A wholly `undefined` store stays `Zig.storeUndef` (unchanged).
    def whole(d):
        d["body"][2]["args"][1] = dict(ty=pair_type(d), undef=True)
    assert "Zig.storeUndef (Pair) 4 p0" in accept(binary, only(store, whole))
    checks += 1

    # The payload of an optional has its place (global-init/parts.zig has every kind of value).
    def optional(d):
        opt = add_type(d, dict(k="optional", child=u32(d), abi_size=8, abi_align=4))
        ptr = pointer(d, opt)
        d["body"][0]["ty"] = ptr
        d["params"] = [ptr]
        d["body"][2]["args"][1] = dict(ty=opt, some=dict(ty=u32(d), undef=True))
    text = accept(binary, only(store, optional))
    assert "Zig.storeBytes p0 4 (Zig.writeBytes (Zig.Enc.encode ((some (0#32)) : Option (BitVec 32))) " \
        "0 (Array.replicate 4 .undef))" in text, text
    checks += 1

    # A vector lane is bits of the vector's integer.
    def vector(d):
        vec = add_type(d, dict(k="vector", len=2, child=u32(d), abi_size=8, abi_align=8))
        ptr = pointer(d, vec, ptr_align=8)
        d["body"][0]["ty"] = ptr
        d["params"] = [ptr]
        d["body"][2]["args"][1] = dict(ty=vec, elems=[dict(ty=u32(d), val="1"), dict(ty=u32(d), undef=True)])
    assert "(bs.extract 0 8)) 32 (none : Option (BitVec 32))" in accept(binary, only(store, vector))
    checks += 1

    # A struct whose field offsets are unknown gives no place: rejected.
    def unplaced(d):
        for field in d["types"][pair_type(d)]["fields"]:
            del field["offset"]
    checks += reject(binary, only(store, unplaced), "whose place in memory the model does not give")

    # A return of a partly or wholly `undefined` value: its bytes.
    def ret_partial(d):
        d["ret"] = pair_type(d)
        d["body"][-1]["args"] = [dict(ty=pair_type(d), elems=[dict(ty=u32(d), val="1"),
                                                             dict(ty=u32(d), undef=True)])]
    text = accept(binary, only(local, ret_partial))
    assert "def localB  : Zig.MemM (Zig.Bytes (Pair))" in text and "4 (Array.replicate 4 .undef)" in text, text
    checks += 1

    def ret_whole(d):
        d["body"][-1]["args"] = [dict(ty=u32(d), undef=True)]
    text = accept(binary, only(local, ret_whole))
    assert "def localB  : Zig.MemM (Zig.Bytes (BitVec 32))" in text and "0 (Array.replicate 4 .undef)" in text, text
    checks += 1

    # Arithmetic on `undefined`.
    def arith(d):
        loaded = d["body"][-1]["args"][0]
        insert_before_ret(d, dict(id=99, tag="add_wrap", ty=u32(d), args=[loaded, dict(ty=u32(d), undef=True)]))
    checks += reject(binary, only(local, arith), "an `undefined` operand")

    # `aggregate_init` with an `undefined` element: the bytes of the struct.
    def aggregate(d):
        loaded = d["body"][-1]["args"][0]
        d["ret"] = pair_type(d)
        insert_before_ret(d, dict(id=99, tag="aggregate_init", ty=pair_type(d),
                                  args=[loaded, dict(ty=u32(d), undef=True)]))
    text = accept(binary, only(local, aggregate))
    assert "def localB  : Zig.MemM (Zig.Bytes (Pair))" in text and "4 (Array.replicate 4 .undef)" in text, text
    checks += 1

    # A call argument: a partly `undefined` `Pair` passed by value.
    documents = fixtures()
    callee = copy.deepcopy(documents["undef_operands.localA.json"])
    pair = pair_type(callee)
    fn_ty = add_type(callee, dict(k="other", name="fn () u32"))
    callee["body"][-1:-1] = [dict(id=99, tag="call", ty=find_type(callee, k="void"),
                                  callee=dict(ty=fn_ty, func="undef_operands.sink", module="root", noreturn=False),
                                  args=[dict(ty=pair, elems=[dict(ty=u32(callee), val="1"),
                                                             dict(ty=u32(callee), undef=True)])])]
    header = {k: callee[k] for k in ("schema", "zig_version", "target_endian", "unchecked_ib", "profile")}
    # `sink`'s types: the `Pair` of `localA`, `void`, `noreturn`, `u32`.
    pair_of = copy.deepcopy(callee["types"][pair])
    pair_of["fields"] = [dict(name="a", ty=3, offset=0), dict(name="b", ty=3, offset=4)]
    sink = dict(header, name="undef_operands.sink", module="root", params=[0], noalias=[], ret=1,
                body=[dict(id=0, tag="arg", ty=0, param=0),
                      dict(id=1, tag="ret_safe", ty=2, args=[dict(ty=1, val="{}")])],
                types=[pair_of, dict(k="void", abi_size=0, abi_align=1), dict(k="noreturn"),
                       dict(k="int", signed=False, bits=32, abi_size=4, abi_align=4)])
    called = {"undef_operands.localA.json": callee, "undef_operands.sink.json": sink}
    # `sink` leaves its parameter unread, so no value is needed for it; `reader` reads a field: it gets the bytes.
    assert "sink Zig.undefArg" in accept(binary, called)
    reader = copy.deepcopy(sink)
    reader["body"].insert(1, dict(id=2, tag="struct_field_val", ty=3, args=[{"inst": 0}], index=1))
    text = accept(binary, {**called, "undef_operands.sink.json": reader})
    assert "def sink (p0 : Zig.Bytes (Pair))" in text and "Zig.Bytes.get (BitVec 32) p0 4" in text, text
    checks += 2

    # A `memset` item with an `undefined` part.
    def memset(d):
        item = pair_type(d)
        arr = add_type(d, dict(k="array", len=2, child=item, sentinel=False, abi_size=16, abi_align=4))
        ptr = pointer(d, arr)
        d["body"][0]["ty"] = ptr
        d["params"] = [ptr]
        d["body"][2] = dict(id=2, tag="memset_safe", ty=1, args=[{"inst": 0},
                            dict(ty=item, elems=[dict(ty=u32(d), val="1"),
                                                     dict(ty=u32(d), undef=True)])])
    checks += reject(binary, only(store, memset), "a `memset` of a partly `undefined` item")

    # An `undefined` `shuffle` lane.
    def shuffle(d):
        vec = add_type(d, dict(k="vector", len=2, child=u32(d), abi_size=8, abi_align=8))
        d["params"] = [vec]
        d["ret"] = vec
        d["body"] = [dict(id=0, tag="arg", ty=vec, param=0),
                     dict(id=1, tag="shuffle_one", ty=vec, args=[{"inst": 0}],
                          mask=[{"a": 0}, {"u": True}]),
                     dict(id=2, tag="ret_safe", ty=find_type(d, k="noreturn"), args=[{"inst": 1}])]
    checks += reject(binary, only(store, shuffle), "an `undefined` `shuffle` lane")

    print(f"{checks} undefined-operand CLI checks passed")


if __name__ == "__main__":
    main()
