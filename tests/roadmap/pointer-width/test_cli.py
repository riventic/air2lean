#!/usr/bin/env python3
"""T02: exercise a previously built translator on the retained wasm32/x86_64 AIR.

Accepts the real wasm32 exports with the 32-bit model, checks that the layout checker
uses the profile's pointer width (an exporter size of the other width is rejected), that
a 32-bit translation names only width-parameterized runtime terms, and that the
operations which are not width-parameterized are rejected with a reason. Never builds
or runs a compiler.
"""
import copy
import importlib.util
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TARGETS = ("wasm32-freestanding", "wasm32-wasi", "x86_64-linux")
# The AIR directories of pointer_width.zig and reject.zig per exported Zig version
# (exports.json).
POINTER_WIDTH = {"0.16.0": "{target}",
                 **{v: "pointer_width/{target}" for v in ("0.17.1", "0.15.2", "0.14.1")}}
# pointer_width.zig's allocator is an open interface (docs/interfaces.md), as in check.sh.
OPEN_ALLOCATOR = ("--allocator-model", "translated",
                  "--model-registry", str(HERE.parent / "interfaces/registry-alloc.json"))
REJECT = {"0.16.0": "wasm32-reject", "0.17.1": "reject/wasm32-freestanding"}


def load(target, version="0.16.0"):
    return {p.name: json.loads(p.read_text()) for p in sorted((HERE / "air" / version / target).glob("*.json"))}


def run(binary, documents, error=None, prefix="pointer_width.", extra=()):
    with tempfile.TemporaryDirectory(prefix="air2lean-pointer-width-") as directory:
        directory = Path(directory)
        air = directory / "air"
        air.mkdir()
        for name, doc in documents.items():
            # A sidecar (`error-table.air2lean`) is text; an AIR document is JSON.
            (air / name).write_text(doc if isinstance(doc, str) else json.dumps(doc))
        out = directory / "out.lean"
        out.write_text("sentinel\n")
        result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "PW",
                                 "--prefix", prefix, *extra], text=True, capture_output=True, check=False)
        if error is not None:
            assert result.returncode != 0, (error, result.stdout)
            assert error in result.stderr, (error, result.stderr)
            assert out.read_text() == "sentinel\n", "a rejection overwrote the previous output"
            return None
        assert result.returncode == 0, result.stderr
        return out.read_text()


def one(docs, name):
    return {name: copy.deepcopy(docs[name])}


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    checks = 0
    for version, target in [(v, t) for v in POINTER_WIDTH for t in TARGETS]:
        docs = load(POINTER_WIDTH[version].format(target=target), version)
        wasm = target.startswith("wasm32")
        bits = 32 if wasm else 64
        assert all(d["profile"]["pointer_bits"] == bits for d in docs.values()), (version, target)
        text = run(binary, docs, extra=OPEN_ALLOCATOR)
        header = json.loads(text.splitlines()[0].removeprefix("-- air2lean-profile: "))
        assert header["profile"]["zig_version"] == version, (version, target)
        assert header["profile"]["pointer_bits"] == bits
        assert header["profile"]["target_triple"].startswith(target.replace("-linux", "-linux."))
        # The hand-written allocator is not used: the vtable's entries are the environment's.
        assert "Zig.Allocator" not in text and "Zig.extCall (Ext.call" in text, (version, target)
        if wasm:
            assert "open scoped Zig.Wasm32" in text
            # The words of `mem0`'s oracle have 64 bits on every profile.
            text = text.replace("(arbitrary : Array (BitVec 64))", "")
            for term in ("Zig.Slice32", "(Zig.Slice32) → (mem_Alignment) → (BitVec 32) → Zig.ConcM Tgt",
                         "Zig.ptrAddrOf .w32", "Zig.memsetOf", "Zig.memcpyOf", ".elemOf",
                         "Zig.indexOf", "(4 : BitVec 32)"):
                assert term in text, (target, term)
            for term in ("Zig.Slice ", "Zig.Slice)", "BitVec 64", ".elem "):
                assert term not in text, (target, term)
        else:
            for term in ("Zig.Wasm32", "Zig.Slice32", "elemOf", "indexOf",
                         "lenOf", "memsetOf", "memmoveOf", "ptrAddrOf"):
                assert term not in text, (target, term)
            assert "BitVec 64" in text
        checks += 1

        # The model's pointer size comes from the profile, not from the exporter: an
        # exported layout of the other width is rejected.
        other = 8 if wasm else 4
        bad = one(docs, "pointer_width.setFirst.json")
        doc = bad["pointer_width.setFirst.json"]
        for ty in doc["types"]:
            if ty.get("k") == "ptr":
                ty["abi_size"] = 2 * other if ty["size"] == "slice" else other
                ty["abi_align"] = other
            if ty.get("k") == "struct" and ty.get("name") == "pointer_width.View":
                ty["abi_size"] = 3 * other
                ty["abi_align"] = other
                ty["fields"][1]["offset"] = other
        run(binary, bad, error="the memory model gives type")
        checks += 1

        # `pointer_bits` must be the triple's own width.
        bad = one(docs, "pointer_width.succ.json")
        bad["pointer_width.succ.json"]["profile"]["pointer_bits"] = 64 if wasm else 32
        run(binary, bad, error="pointer width")
        checks += 1

    # `@tagName` and `@errorName` (names.zig, every exported version): the name is a slice of the
    # profile's width; a 32-bit translation names no 64-bit slice.
    for version in sorted(p.name for p in (HERE / "air").iterdir() if (p / "names").is_dir()):
        for target in TARGETS:
            wasm = target.startswith("wasm32")
            docs = load(f"names/{target}", version)
            # Zig 0.14.1's `@errorName` needs the compilation's error table (its bound on the codes).
            table = HERE / "air" / version / "names" / target / "error-table.air2lean"
            with_table = {**docs, table.name: table.read_text()} if table.exists() else docs
            text = run(binary, with_table, prefix="names.")
            slice_ty = "Zig.Slice32" if wasm else "Zig.Slice"
            for term in (f"def Color.tagName (e : Color) : Zig.Result {slice_ty} :=",
                         f"def Level.tagName (e : Level) : Zig.Result {slice_ty} :=",
                         f"def errorNameOf (e : Zig.ErrName) : Zig.Result {slice_ty} :="):
                assert term in text, (version, target, term)
            if wasm:
                assert not re.search(r"\bZig\.Slice\b", text), (version, target)
            checks += 1
            # Without the error table, 0.14.1's `@errorName` (which reads out of bounds for a code
            # of 2^15 or more) is rejected, not translated unbounded.
            if version == "0.14.1":
                run(binary, docs, prefix="names.",
                    error="`@errorName` is rejected for Zig 0.14.1: it reads out of bounds")
                checks += 1

    # The C integer types (c_ints.zig, every exported version): `c_long`, `c_ulong` and `isize`
    # take the profile's pointer width, the fixed-width C types keep theirs on every target, and
    # `long double` is `f128` on wasm32 and `f80` on x86_64.
    for version in sorted(p.name for p in (HERE / "air").iterdir() if (p / "c_ints").is_dir()):
        for target in TARGETS:
            wasm = target.startswith("wasm32")
            bits = 32 if wasm else 64
            docs = load(f"c_ints/{target}", version)
            text = run(binary, docs, prefix="c_ints.")
            for term in (f"def longSucc (p0 : BitVec {bits}) : Zig.Result (BitVec {bits})",
                         f"def ulongSucc (p0 : BitVec {bits}) : Zig.Result (BitVec {bits})",
                         f"def isizeSucc (p0 : BitVec {bits}) : Zig.Result (BitVec {bits})",
                         f"def longToInt (p0 : BitVec {bits}) : Zig.Result (BitVec 32)",
                         "def charSucc (p0 : BitVec 8) : Zig.Result (BitVec 8)",
                         "def ushortSucc (p0 : BitVec 16) : Zig.Result (BitVec 16)",
                         "def uintSucc (p0 : BitVec 32) : Zig.Result (BitVec 32)",
                         "def longlongSucc (p0 : BitVec 64) : Zig.Result (BitVec 64)",
                         "  ll : BitVec 64\n",
                         f"Zig.Enc.record {24 if wasm else 32} 8 (fun (v : Mixed)",
                         f"  v : Zig.{'F128' if wasm else 'F80'}\n",
                         "Zig.Enc.record 32 16 (fun (v : Ld) => (v.tag, v.v))",
                         "(Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 8)) "
                         "(Zig.Enc.Parts.last 16 "):
                assert term in text, (version, target, term)
            checks += 1

            # A `long long` loaded with the i386 System V alignment (4) is rejected: the model's
            # 64-bit integers are 8-aligned on every profile, wasm32 included.
            bad = one(docs, "c_ints.mixedLl.json")
            for ty in bad["c_ints.mixedLl.json"]["types"]:
                if ty.get("k") == "int" and ty["bits"] == 64:
                    ty["abi_align"] = 4
            run(binary, bad, error="the memory model gives type", prefix="c_ints.")
            checks += 1

    # `extern` struct and union layouts (layouts.zig, every exported version and target): the
    # compiler's layouts pass the C layout rule, also with explicit field alignments, and a
    # changed type table does not: fields out of declaration order, a size that is not the
    # rounded-up end, an alignment that is no power of two, and a field type whose model layout
    # is not the exporter's although the function never loads that field.
    def named(doc, name):
        return next(t for t in doc["types"] if t.get("name") == name)

    def swap(doc):
        fields = named(doc, "layouts.Plain")["fields"]
        fields[1]["offset"], fields[2]["offset"] = fields[2]["offset"], fields[1]["offset"]

    def grow(name):
        def change(doc):
            entry = named(doc, name)
            entry["abi_size"] += entry["abi_align"]
        return change

    def odd_align(doc):
        named(doc, "layouts.Under")["abi_align"] = 3

    def unloaded_field(doc):
        # `n: c_long` of `Plain`: `plainT` loads only `t`.
        entry = doc["types"][named(doc, "layouts.Plain")["fields"][2]["ty"]]
        entry["abi_align"] //= 2

    not_c = "is not a C layout: "
    layout_cases = [
        ("layouts.plainN.json", swap, "`extern` struct 'layouts.Plain' " + not_c + "a field at offset"),
        ("layouts.plainN.json", grow("layouts.Plain"), "`extern` struct 'layouts.Plain' " + not_c + "its size"),
        ("layouts.underC.json", odd_align, "`extern` struct 'layouts.Under' " + not_c + "its alignment 3"),
        ("layouts.eitherB.json", grow("layouts.Either"), "`extern` union 'layouts.Either' " + not_c + "its size"),
        ("layouts.plainT.json", unloaded_field, ", a field of struct 'layouts.Plain', size"),
    ]
    for version in sorted(p.name for p in (HERE / "air").iterdir() if (p / "layouts").is_dir()):
        for target in TARGETS:
            if not (HERE / "air" / version / "layouts" / target).is_dir():
                continue
            docs = load(f"layouts/{target}", version)
            run(binary, docs, prefix="layouts.")
            checks += 1
            for name, change, error in layout_cases:
                bad = one(docs, name)
                change(bad[name])
                run(binary, bad, error=error, prefix="layouts.")
                checks += 1

    # Real wasm32 exports of operations that stay 64-bit only (`reject.zig`), every version; its
    # integer atomic load is the control that is admitted at 32 bits.
    for version, directory in REJECT.items():
        rejects = load(directory, version)
        for name, error in [
            ("reject.atomicPtrRead.json", "an atomic op on a pointer is outside the 32-bit pointer model"),
            ("reject.asmBarrier.json", "inline assembly is outside the 32-bit pointer model"),
            # `Allocator.dupe` is translated std code at both widths; its export is not here.
            ("reject.copyOf.json", "has no AIR file and no model"),
        ]:
            run(binary, one(rejects, name), error=error, prefix="reject.")
            checks += 1
        control = run(binary, one(rejects, "reject.atomicRead.json"), prefix="reject.")
        assert "Zig.atomicLoadC (n := 32) Zig.AtomicOrder.seqCst 4 p0" in control, control
        checks += 1

    checks += check_threads(binary)

    # atomics.zig at 32 bits: an atomic op wider than wasm32's 32-bit atomics (`Target.atomicBits`;
    # Zig itself rejects one) and a `cmpxchg` on a padded representation (`u24`) are rejected.
    for version in ["0.17.1", "0.14.1"]:
        atomics = load("atomics/wasm32-wasi", version)
        for name, change, error in [
            ("atomics.usizeAdd.json", dict(bits=64, abi_size=8, abi_align=8),
             "64-bit integer representation is outside the wasm32-wasi model"),
            ("atomics.usizeCas.json", dict(bits=24), "a 24-bit integer representation with padding bits"),
        ]:
            changed = one(atomics, name)
            # Every `usize` (`u32`) of the function gets the changed width.
            for ty in changed[name]["types"]:
                if ty.get("k") == "int" and ty.get("bits") == 32 and not ty.get("signed"):
                    ty.update(change)
            run(binary, changed, error=error, prefix="atomics.")
            checks += 1

    # cptrs.zig at 32 bits: `@ptrFromInt` to `?*T` takes the profile's `usize`; the same export
    # with a 64-bit integer (the 64-bit profile's `usize`) is rejected.
    for version in ["0.17.1", "0.14.1"]:
        name = "cptrs.cFromOptional.json"
        changed = one(load("cptrs/wasm32-freestanding", version), name)
        for ty in changed[name]["types"]:
            if ty.get("k") == "int" and ty.get("bits") == 32 and not ty.get("signed"):
                ty.update(bits=64, abi_size=8, abi_align=8)
        run(binary, changed, error="a bitcast between an optional pointer (`?*T`) and another type",
            prefix="cptrs.")
        checks += 1

    # vectors.zig at 32 bits: only the LLVM backend's lane layout is observed (the self-hosted
    # wasm backend keeps lanes at their ABI stride and a `bool` lane in a byte), so a vector in
    # memory under another backend is rejected.
    for version in ["0.17.1", "0.14.1"]:
        vectors = load("vectors/wasm32-wasi", version)
        for name in ["vectors.u9Image.json", "vectors.u24Load.json", "vectors.u8x3Pair.json"]:
            changed = one(vectors, name)
            changed[name]["profile"]["backend"] = "stage2_wasm"
            run(binary, changed, error="a vector in memory on a 32-bit profile needs the LLVM backend",
                prefix="vectors.", extra=["--allow-unqualified-build-mode"])
            checks += 1
    # vectors_f80.zig: `@Vector(2, f80)` in memory on wasm32 is the 64-bit model's bit-packed
    # layout in 0.16.0 and 0.15.2 (admitted); 0.17.1 aligns it to 8 and 0.14.1 a scalar `f80` to 8
    # (both rejected by the layout comparison).
    for version, error in [("0.17.1", "size 32 and alignment 32, the compiler 32 and 8"),
                           ("0.16.0", None), ("0.15.2", None),
                           ("0.14.1", "size 16 and alignment 16, the compiler 16 and 8")]:
        run(binary, load("vectors_f80/wasm32-wasi", version), error=error, prefix="vectors_f80.")
        checks += 1
    checks += check_f80(binary)

    print(f"pointer-width CLI checks passed ({checks})")


def check_threads(binary):
    """A `std.Thread` handle is a pointer-sized value in memory (`handles.zig`): 4 bytes on
    wasm32-wasi, 8 on x86_64. wasm32-freestanding has no threads and an empty handle, and an export
    with a handle of the other width is not the model's: both are rejected by the layout comparison.
    Every call that starts, joins or waits for a thread stays rejected at 32 bits
    (`thread_calls.zig`; premise ORD-06 covers wasm32 without threads only): `spawn` and `join`
    (0.15.2, 0.14.1, CPU feature `atomics`), and `std.Io`'s futexes, groups and futures (0.17.1,
    0.16.0). `std.Thread.Futex` ends in wasm's `memory.atomic.wait32` in inline assembly."""
    calls_model = "is outside the 32-bit pointer model (thread calls, futexes and Io calls are modelled"
    checks = 0
    for version in ("0.17.1", "0.16.0", "0.15.2", "0.14.1"):
        for target, size in [("wasm32-wasi", 4), ("x86_64-linux", 8)]:
            docs = load(f"handles/{target}", version)
            text = run(binary, docs, prefix="handles.")
            assert f"Zig.Enc.record {2 * size} {size} (fun (v : Job)" in text, (version, target)
            assert f"Zig.store (α := Zig.ThreadId) {size} " in text, (version, target)
            assert ("open scoped Zig.Wasm32" in text) == (size == 4), (version, target)
            # The handle of the other width.
            other = one(docs, "handles.nth.json")
            for ty in other["handles.nth.json"]["types"]:
                if ty.get("name") == "Thread":
                    ty.update(abi_size=12 - size, abi_align=12 - size)
            run(binary, other, prefix="handles.",
                error=f"size {size} and alignment {size}, the compiler {12 - size} and {12 - size}")
            checks += 2
        run(binary, load("handles/wasm32-freestanding", version), prefix="handles.",
            error="size 4 and alignment 4, the compiler 0 and 1")
        checks += 1
    for version in ("0.17.1", "0.16.0"):
        docs = load("thread_calls/wasm32-wasi", version)
        work = one(docs, "thread_calls.work.json")
        for name, error in [("wait", calls_model), ("wake", calls_model), ("group", calls_model),
                            ("future", "an Io.Future is outside the 32-bit pointer model")]:
            run(binary, {**one(docs, f"thread_calls.io_calls.{name}.json"), **work}, error=error,
                prefix="thread_calls.")
            checks += 1
    for version, asm in [("0.15.2", "inline assembly is outside the 32-bit pointer model"),
                         ("0.14.1", "0.14.1 inline-assembly AIR uses a layout the exporter does not decode")]:
        docs = load("thread_calls/wasm32-atomics", version)
        work = one(docs, "thread_calls.work.json")
        for name in ("spawnOne", "joinOne"):
            run(binary, {**one(docs, f"thread_calls.thread_calls.{name}.json"), **work},
                error=calls_model, prefix="thread_calls.")
            checks += 1
        futex = {k: v for k, v in docs.items() if k.startswith("Thread.Futex.")}
        for name in ("wait", "wake"):
            run(binary, {**one(docs, f"thread_calls.thread_calls.{name}.json"), **futex}, error=asm,
                prefix="thread_calls.")
            checks += 1
    return checks


F80_OP = "an `f80` operation other than `@bitCast`, `-x` and `@abs`"
F80_LAYOUT = "size 16 and alignment 16, the compiler 16 and 8"


def big_endian_cli():
    """tests/roadmap/big-endian/test_cli.py, for its `f80_op_variants`."""
    path = HERE.parent / "big-endian" / "test_cli.py"
    spec = importlib.util.spec_from_file_location("big_endian_test_cli", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


F80_UNMODELLED = ("wasm32-freestanding", "wasm32-wasi", "x86_64-linux-soft_float")


def check_f80(binary):
    """`f80` where its lowering is not modelled (`Dialect.f80Arith`;
    docs/architecture-audit/2026-12-17-f80-arithmetic-unmodelled-targets.md): wasm32, and x86_64
    with the CPU feature `soft_float` (LLVM calls `__ltxf2`, `__divxf3`). Their arithmetic is
    compiler_rt soft float, which the reference (x87) rules do not state: the real exports of
    `f80_ops.zig`'s `lt`, `div` and `narrow` (`f128` to `f80`) are rejected there at every version
    and translated on x86_64-linux, and `negBits` (sign-bit ops) and `widen` (`f64` to `f80`,
    exact) are translated everywhere; every other float op family made of `negBits`' `-x` is
    rejected. An `f80` in memory on wasm32 (`big-endian/f80.zig`, whose test passes natively under
    Node's WASI at every version) is admitted where the compiler lays it out as the model does
    (16 bytes, alignment 16: Zig 0.16.0 and 0.15.2) and rejected by the layout comparison where it
    aligns it to 8 (0.17.1, 0.14.1)."""
    variants = big_endian_cli().f80_op_variants
    checks = 0
    for version in ("0.17.1", "0.16.0", "0.15.2", "0.14.1"):
        native = load("f80_ops/x86_64-linux", version)
        text = run(binary, native, prefix="f80_ops.")
        assert "Zig.Float.lt" in text and "Zig.Float.div" in text, version
        checks += 1
        for target in F80_UNMODELLED:
            docs = load(f"f80_ops/{target}", version)
            profile = docs["f80_ops.lt.json"]["profile"]
            assert profile["target_triple"].startswith(target.split("-soft_float")[0]), (version, target)
            assert ("soft_float" in profile["features"]) == target.endswith("soft_float"), (version, target)
            of = one(docs, "f80_ops.of.json")  # the callee that builds each `f80` (sign-bit ops only)
            cases = [(one(docs, f"f80_ops.{name}.json"), F80_OP) for name in ("lt", "div", "narrow")]
            cases += [(one(docs, f"f80_ops.{name}.json"), None) for name in ("negBits", "widen")]
            cases += [(bad, F80_OP) for bad in variants(docs, "f80_ops.negBits.json")]
            for doc, error in cases:
                run(binary, {**doc, **of}, error=error, prefix="f80_ops.")
                checks += 1
            if target.startswith("wasm32"):
                error = None if version in ("0.16.0", "0.15.2") else F80_LAYOUT
                run(binary, load(f"f80_memory/{target}", version), error=error, prefix="f80.")
                checks += 1
    return checks


if __name__ == "__main__":
    main()
