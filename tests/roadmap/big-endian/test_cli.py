#!/usr/bin/env python3
"""T03: exercise a previously built translator on the retained s390x/x86_64 AIR.

Accepts the real s390x-linux export as the big-endian model profile `abi64-be-v1` (and only
with the `Zig.BigEndian` instances and `.big` bit-pointer accesses), keeps x86_64 on
`abi64-le-v1` without them, rejects contradictory endian metadata, and rejects every real
s390x export of `reject.zig` with its reason, translates `wide_align.zig` with each target's
alignment caps, and `padded_packed.zig` with the padding of each version's packed types. A
rejection leaves the previous output intact.
Never builds or runs a compiler.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def exported_versions(*sources):
    """Every Zig version `exports.json` exports `sources` for (one set)."""
    entries = json.loads((HERE / "exports.json").read_text())["exports"]
    sets = {tuple(e["versions"]) for e in entries if e["source"] in sources}
    if len(sets) != 1:
        raise SystemExit(f"exports.json: {', '.join(sources)} differ in their versions: {sets}")
    return sets.pop()


VERSIONS = exported_versions("big_endian.zig", "reject.zig")
CAP_VERSIONS = exported_versions("wide_align.zig", "padded_packed.zig")
# `std.Thread.Futex` exists up to 0.15.2 (0.16.0 moved futexes to `std.Io`).
# `heapWord` of concurrency.zig allocates through the hand-written model, as in concurrency.sh.
STD_ALLOCATOR = ("--allocator-model", "std")
FUTEX_VERSIONS = tuple(v for v in exported_versions("concurrency.zig") if v in ("0.15.2", "0.14.1"))


def load(version, target):
    air = HERE / "air" / version / target
    return {p.name: json.loads(p.read_text()) for p in sorted(air.glob("*.json"))}


def run(binary, documents, error=None, prefix="big_endian.", extra=()):
    with tempfile.TemporaryDirectory(prefix="air2lean-big-endian-") as directory:
        directory = Path(directory)
        air = directory / "air"
        air.mkdir()
        for name, doc in documents.items():
            (air / name).write_text(json.dumps(doc))
        out = directory / "out.lean"
        out.write_text("sentinel\n")
        result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "BE",
                                 "--prefix", prefix, *extra],
                                text=True, capture_output=True, check=False)
        if error is not None:
            assert result.returncode != 0, (error, result.stdout)
            assert error in result.stderr, (error, result.stderr)
            assert out.read_text() == "sentinel\n", "a rejection overwrote previous output"
            return None
        assert result.returncode == 0, result.stderr
        return out.read_text()


def one(docs, name):
    return {name: copy.deepcopy(docs[name])}


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    for version in VERSIONS:
        checks = check_version(binary, version)
        print(f"big-endian CLI checks passed on {version} ({checks})")
    for version in CAP_VERSIONS:
        checks = check_caps(binary, version)
        print(f"alignment-cap CLI checks passed on {version} ({checks})")
        checks = check_padded(binary, version)
        print(f"padded packed CLI checks passed on {version} ({checks})")
        checks = check_f80(binary, version)
        print(f"f80 CLI checks passed on {version} ({checks})")
    for version in FUTEX_VERSIONS:
        checks = check_futex(binary, version)
        print(f"futex ABI CLI checks passed on {version} ({checks})")


def check_version(binary, version):
    checks = 0
    big, little = load(version, "s390x-linux"), load(version, "x86_64-linux")
    text = run(binary, big, extra=("--profile", "abi64-be-v1"))
    header = json.loads(text.splitlines()[0].removeprefix("-- air2lean-profile: "))
    assert header["profile"]["name"] == "abi64-be-v1" and header["profile"]["endian"] == "big"
    assert "open scoped Zig.BigEndian" in text
    assert "Zig.loadBitsOf .big" in text and "Zig.storeBitsOf .big" in text
    assert "Zig.loadBits (" not in text and "Zig.storeBits (" not in text
    checks += 1
    text = run(binary, little, extra=("--profile", "abi64-le-v1"))
    assert "Zig.BigEndian" not in text and "Of .big" not in text
    checks += 1
    # The big-endian profile is not the little-endian one.
    run(binary, big, error="differs from input profile", extra=("--profile", "abi64-le-v1"))
    run(binary, little, error="differs from input profile", extra=("--profile", "abi64-be-v1"))
    checks += 2
    # Mixed byte orders in one translation.
    mixed = one(big, "big_endian.u32ToBytes.json")
    mixed.update(one(little, "big_endian.bytesToU32.json"))
    run(binary, mixed, error="mixed AIR profiles")
    checks += 1
    # Endian metadata must be the triple's own byte order, and agree with `target_endian`.
    name = "big_endian.u32ToBytes.json"
    for target_docs, field, value, error in [
        (big, "endian", "little", "big-endian byte order"),
        (little, "endian", "big", "little-endian byte order"),
        (big, "target_triple", "x86_64-linux.5.10...6.19-musl", "little-endian byte order"),
        (big, "target_triple", "powerpc64-linux-musl", "model ABI scope"),
        (big, "endian", "middle", "little/big-endian memory model"),
        (big, "backend", "stage2_c", "outside the big-endian model (stage2_llvm only)"),
        # The exporter names the profile by its byte order; the translator never renames it.
        (big, "name", "abi64-le-v1", "unsupported profile 'abi64-le-v1' (want 'abi64-be-v1')"),
        (little, "name", "abi64-be-v1", "unsupported profile 'abi64-be-v1' (want 'abi64-le-v1')"),
    ]:
        bad = one(target_docs, name)
        bad[name]["profile"][field] = value
        run(binary, bad, error=error)
        checks += 1
    bad = one(big, name)
    bad[name]["target_endian"] = "little"
    run(binary, bad, error="target_endian differs from profile.endian")
    checks += 1
    # A legacy schema cannot carry big-endian metadata.
    bad = one(big, name)
    bad[name]["schema"] = 11
    del bad[name]["profile"]
    run(binary, bad, error="outside the little-endian memory model")
    checks += 1
    # `@tagName`/`@errorName` are admitted on the 64-bit big-endian and the 32-bit little-endian
    # models (T02); no 32-bit big-endian target is qualified, so a profile that declares one is
    # rejected before any name slice is emitted (`BuildProfile.collect`).
    names = load(version, "names/s390x-linux")
    name = "names.colorName.json"
    assert "Color.tagName" in run(binary, one(names, name), prefix="names.")
    for fields, error in [
        ({"pointer_bits": 32}, "differs from the s390x target's 64-bit pointer width"),
        ({"pointer_bits": 32, "target_triple": "mips-linux-musl"}, "model ABI scope"),
        ({"pointer_bits": 32, "target_triple": "powerpc-linux-musl"}, "model ABI scope"),
        ({"pointer_bits": 32, "target_triple": "wasm32-wasi-musl"}, "byte order"),
    ]:
        bad = one(names, name)
        bad[name]["profile"].update(fields)
        run(binary, bad, error=error, prefix="names.")
        checks += 1
    # Packed unions and packed structs with a float field (`packed_bits.zig`): their big-endian
    # ops at `.big`, the little-endian translation unchanged.
    packed_big = load(version, "packed_bits/s390x-linux")
    text = run(binary, packed_big, prefix="packed_bits.")
    for op in ("Zig.PackedU.getOf .big 16", "Zig.PackedU.setOf .big 16", "Zig.PackedU.bitsAt .big 16",
               "Zig.PackedU.maskAt .big 16", "Zig.intBytesOf .big", "Zig.Packed.encodeOf .big"):
        assert op in text, op
    assert "Zig.PackedU.get (" not in text and "Zig.Packed.encodeOf .little" not in text
    text = run(binary, load(version, "packed_bits/x86_64-linux"), prefix="packed_bits.")
    assert "Of .big" not in text and "Zig.PackedU.get (" in text and "Zig.Packed.encodeOf .little" in text
    checks += 2
    # A packed union with a field narrower than the union (Zig 0.14.1 and 0.15.2 allow one) has no
    # big-endian evidence: `packed_bits.U` with its `i16` field made a `u8`.
    name = "packed_bits.unionFromBytes.json"
    bad = one(packed_big, name)
    u8 = next(i for i, t in enumerate(bad[name]["types"]) if t == {
        "k": "int", "signed": False, "bits": 8, "abi_size": 1, "abi_align": 1})
    union = next(t for t in bad[name]["types"] if t.get("name") == "packed_bits.U")
    next(f for f in union["fields"] if f["name"] == "b")["ty"] = u8
    run(binary, bad, error="a `packed union` with a field narrower than the union is outside",
        prefix="packed_bits.")
    checks += 1
    # A vector field of a packed struct (Zig 0.14.1/0.15.2 allow one) has no big-endian model
    # (docs/architecture-audit/big-endian-packed-vector-field.md): `packed_bits.S` with its 16-bit
    # `f16` field made a `@Vector(2, u8)`.
    name = "packed_bits.structBytes.json"
    bad = one(packed_big, name)
    types = bad[name]["types"]
    types.append({"k": "vector", "len": 2, "child": next(i for i, t in enumerate(types) if t == {
        "k": "int", "signed": False, "bits": 8, "abi_size": 1, "abi_align": 1}),
        "abi_size": 2, "abi_align": 2})
    s = next(t for t in types if t.get("name") == "packed_bits.S")
    next(f for f in s["fields"] if f["name"] == "h")["ty"] = len(types) - 1
    run(binary, bad, error="a vector field of a packed struct or union is outside", prefix="packed_bits.")
    checks += 1
    # Vectors in memory (`vector_lanes.zig`): lane accesses at `.big`, lane 0 at the integer's
    # high bits; the little-endian translation unchanged.
    lanes_big = load(version, "vector_lanes/s390x-linux")
    text = run(binary, lanes_big, prefix="vector_lanes.")
    # `hostSize align bitOffset`: the lane pointer's alignment differs between versions (a `u9`
    # lane's is 2 from Zig 0.16 and the vector's 8 before); the host and the bit offset do not.
    minor = int(version.split(".")[1])
    align = 8 if minor < 16 else 2
    for op in (f"Zig.loadLaneOf .big (BitVec 9) 5 {align} 9 ",
               f"Zig.storeLaneOf .big (α := BitVec 9) 5 {align} 18 ",
               "Zig.loadLaneOf .big (Bool) 1 1 1 "):
        assert op in text, op
    assert "Zig.loadLane (" not in text and "Zig.storeLane (" not in text
    text = run(binary, load(version, "vector_lanes/x86_64-linux"), prefix="vector_lanes.")
    assert "Of .big" not in text and f"Zig.loadLane (BitVec 9) 5 {align} 18 " in text
    checks += 2
    # A vector of `f80` lanes stays rejected at big endian (`f80` has a version-dependent
    # big-endian layout): `vector_lanes.u9Lane` with its lane type made `f80`.
    name = "vector_lanes.u9Lane.json"
    bad = one(lanes_big, name)
    u9 = next(i for i, t in enumerate(bad[name]["types"]) if t.get("k") == "int" and t.get("bits") == 9
              and not t.get("signed"))
    bad[name]["types"][u9] = {"k": "float", "bits": 80, "abi_size": 16, "abi_align": 8}
    run(binary, bad, error="a vector of `f80` lanes is outside the qualified big-endian model",
        prefix="vector_lanes.")
    checks += 1
    # Aggregates' bytes (`agg_bytes.zig`): built from the big-endian instances at the exported
    # offsets (the auto struct `A` puts `b` at 0, `c` at 4, `a` at 6), the same layout on x86_64.
    agg = {t: run(binary, load(version, f"agg_bytes/{t}"), prefix="agg_bytes.")
           for t in ("s390x-linux", "x86_64-linux")}
    assert "open scoped Zig.BigEndian" in agg["s390x-linux"] and "Zig.BigEndian" not in agg["x86_64-linux"]
    for text in agg.values():
        assert ("(Zig.Enc.Parts.cons 6 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 0 "
                "(inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 ") in text
    checks += 1
    # Real s390x exports outside the qualified big-endian model (`reject.zig`).
    rejects = load(version, "s390x-reject")
    for name, error in [
        ("reject.atomicU12.json", "an atomic op on a 12-bit integer representation"),
        ("reject.atomicU24.json", "an atomic op on a 24-bit integer representation"),
        ("reject.atomicP24.json", "an atomic op on a 24-bit integer representation"),
        # `f80` in memory is modelled (`f80.zig`); its arithmetic is compiler_rt soft float there.
        ("reject.f80Add.json", "an `f80` operation other than `@bitCast`, `-x` and `@abs`"),
        ("reject.vecByte.json", "a pointer cast between a vector and another pointee type is illegal behaviour"),
        ("reject.vecFromBytes.json", "a pointer cast between a vector and another pointee type is illegal behaviour"),
        ("reject.errorUnionByte.json", "a pointer cast exposing symbolic error storage as numeric or opaque bytes"),
    ]:
        run(binary, one(rejects, name), error=error, prefix="reject.")
        checks += 1
    return checks


def check_caps(binary, version):
    """The target's alignment caps (`wide_align.zig`): s390x's capped encodings at `.big`; mips64
    caps only integers at 0.14.1; x86_64 has none."""
    wide = run(binary, load(version, "wide_align/s390x-linux"), prefix="wide_align.")
    for enc in ("Zig.intEncOf .big 128 (some 8)", "Zig.floatEncOf .big .f128 (some 8)"):
        assert enc in wide, enc
    assert ("Zig.Vec.packedEncOf .big 4 32 id id (some 8)" in wide) == (version == "0.17.1")
    mips = run(binary, load(version, "wide_align/mips64-linux"), prefix="wide_align.")
    assert ("(some 8)" in mips) == (version == "0.14.1") and "Zig.floatEncOf" not in mips
    # A cap is the last argument `(some c)` of an encoding; an optional value is `(some (…))`.
    assert "(some 8)" not in run(binary, load(version, "wide_align/x86_64-linux"), prefix="wide_align.")
    return 3


def check_padded(binary, version):
    """Packed types with padding bytes (`padded_packed.zig`): from Zig 0.17 a big-endian target
    stores them extended, the padding first (`ZigLean/PackedExt.lean`), and reaches a 3-byte
    bit-pointer host through its `u32`; up to 0.16, and at little endian, the value bytes come
    first, and a store leaves the padding undefined."""
    ext = int(version.split(".")[1]) >= 17
    for target in ("s390x-linux", "mips64-linux", "x86_64-linux"):
        text = run(binary, load(version, f"padded_packed/{target}"), prefix="padded_packed.")
        first = ext and target != "x86_64-linux"
        for term in ("(Zig.backingEncExt .big 24).encode", "Zig.Packed.encodeExt .big v",
                     "Zig.PackedU.decodeExt .big 24 4 bs", "Zig.PackedU.getOf .big 32 ",
                     "Zig.loadBitsExt .big 3 (BitVec 16) 4 ", "Zig.storeBitsExt .big 3 (α := BitVec 8) 4 "):
            assert (term in text) == first, (target, term)
        # A union's copy never carries the padding of the bytes it was loaded from.
        union = text.split("instance : Zig.Enc U24 where")[1].split("\n\n")[0]
        assert "encode v := v.bytes" not in union, target
    return 3


FUTEX_ABIS = {
    "s390x-linux": "(abi := { order := .big, errnos := .generic, kernelHigh := false })",
    "mips64-linux": "(abi := { order := .big, errnos := .mips, kernelHigh := true })",
    "x86_64-linux": None,
}


def check_futex(binary, version):
    """`concurrency.zig`'s futex cases (`air/<version>/concurrency/<target>`), std's
    `Thread.Futex.wait` and `timedWait` down to the OS futex WAIT row (OSF-01): every target
    translates them, the big-endian ones with their ABI, the byte order, the errno numbering and
    the faulting high addresses (`Zig.Os.Linux.Abi`; mips64 numbers `ETIMEDOUT` 145, s390x's
    `access_ok` admits a high address), x86_64 at the row's default (`concurrency.sh` runs them
    against the native programs). The
    other OS rows stay little-endian only: the same call to `clock_gettime` (OSK-01) is
    rejected on a big-endian target."""
    row = "os.linux.futex_wait" if version == "0.14.1" else "os.linux.futex_4arg"
    for target, abi in FUTEX_ABIS.items():
        docs = load(version, f"concurrency/{target}")
        out = run(binary, docs, prefix="concurrency.", extra=STD_ALLOCATOR)
        calls = [line for line in out.splitlines() if "Zig.Os.Linux.futex_4arg " in line]
        assert calls, (version, target, "no futex WAIT row")
        for line in calls:
            assert (abi in line) if abi else "(abi :=" not in line, (version, target, line)
        if abi:
            wait = "Thread.Futex.LinuxImpl.wait.json"
            text = json.dumps(docs[wait]).replace(f'"func": "{row}"', '"func": "os.linux.clock_gettime"')
            assert text != json.dumps(docs[wait]), (version, target, "no call to the WAIT row")
            run(binary, {**docs, wait: json.loads(text)}, prefix="concurrency.", extra=STD_ALLOCATOR,
                error=("Thread.Futex.LinuxImpl.wait: 'os.linux.clock_gettime' has no OS model for "
                       "a big-endian target"))
    return len(FUTEX_ABIS) + 2


def check_f80(binary, version):
    """`f80` in memory (`f80.zig`): up to 0.16 a `u80` at the target's order under the integer
    cap (s390x; mips64 at 0.14.1), from 0.17 two words (`[8, 2]`) aligned to 8; x86_64 keeps the
    reference encoding."""
    words = " [8, 2]" if version == "0.17.1" else ""
    s390x = run(binary, load(version, "f80/s390x-linux"), prefix="f80.")
    assert f"Zig.floatEncOf .big .f80 (some 8){words}" in s390x
    mips = run(binary, load(version, "f80/mips64-linux"), prefix="f80.")
    if version in ("0.15.2", "0.16.0"):  # a `u80` aligned to 16: the scoped big-endian instance
        assert "Zig.floatEncOf" not in mips
    else:
        assert f"Zig.floatEncOf .big .f80 (some 8){words}" in mips
    assert "Of .big" not in run(binary, load(version, "f80/x86_64-linux"), prefix="f80.")
    return 3 + check_f80_ops(binary, version)


F80_OP = "an `f80` operation other than `@bitCast`, `-x` and `@abs`"


def check_f80_ops(binary, version):
    """Every `f80` op but `@bitCast`, `-x` and `@abs` (and a widening `@floatCast`) stays rejected
    at big endian (compiler_rt soft float there, `Dialect.f80Arith`)."""
    variants = f80_op_variants(load(version, "f80/s390x-linux"), "f80.negBits.json")
    for bad in variants:
        run(binary, bad, error=F80_OP, prefix="f80.")
    return len(variants)


def f80_op_variants(docs, name):
    """The document `name` of `docs` (an `f80` function with a `neg`: `f80.negBits`) with its
    `neg` made each other float op family, with the `f80` as operand or result: one document
    each, for a target whose `f80` arithmetic is not modelled to reject (also
    `tests/roadmap/pointer-width/test_cli.py`, wasm32)."""
    neg = next(i for i in docs[name]["body"] if i["tag"] == "neg")
    f80, x = neg["ty"], neg["args"][0]
    param = docs[name]["body"][0]
    assert param["tag"] == "arg"
    variants = [(tag, [x], f80) for tag in ("sqrt", "floor", "ceil", "round", "trunc_float", "sin",
                                            "exp", "log2")]
    variants += [(tag, [x, x], f80) for tag in ("add", "sub", "mul", "div_float", "rem", "mod",
                                                "min", "max")]
    variants += [("mul_add", [x, x, x], f80), ("int_from_float", [x], param["ty"]),
                 ("float_from_int", [{"inst": param["id"]}], f80), ("cmp_lt", [x, x], "bool"),
                 ("cmp_eq", [x, x], "bool"), ("fptrunc", [x], "f64")]
    documents = []
    for tag, args, ty in variants:
        bad = one(docs, name)
        types = bad[name]["types"]
        if ty in ("bool", "f64"):
            types.append({"k": "bool", "abi_size": 1, "abi_align": 1} if ty == "bool" else
                         {"k": "float", "bits": 64, "abi_size": 8, "abi_align": 8})
            ty = len(types) - 1
        inst = next(i for i in bad[name]["body"] if i["tag"] == "neg")
        inst.update(tag=tag, args=args, ty=ty)
        documents.append(bad)
    return documents


if __name__ == "__main__":
    main()
