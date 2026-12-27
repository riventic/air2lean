#!/usr/bin/env python3
"""T03 mutants: byte order in the retained 0.17.1 s390x translations and the 0.15.2 futex rows, and
the heap word's cleanup and bytes.

`generate OUT` copies the Lake library BigEndian to `OUT/<name>/BigEndian` with one mutation
applied and prints `<name> <module>`: the module of theorems or guards that must fail on it.
Each mutant is well-typed Lean. Those of `heapWord` over any allocator drop its cleanup or read
another byte; the others change only a layout (a byte order, an offset, an alignment cap, a
padding encoding):

* `BigEndian/V0_17_1/S390x/Gen.lean` (`big_endian.zig`): a bit-pointer access with the
  little-endian order, or the big-endian instances not opened (every memory encoding
  little-endian under the s390x profile). `BigEndian.V0_17_1.Proofs` (`fieldFromBytes_orders`,
  `setFieldBytes_orders`, `externToBytes_orders`) fails on it;
* `BigEndian/PackedBits/V0_17_1/S390x/Gen.lean` (`packed_bits.zig`): a packed union read, or its
  bits, at the little-endian order, or a packed struct with a float field encoded at it.
  `BigEndian.PackedBits.V0_17_1.Proofs` (`union_s390x`, `struct_s390x`, `nested_s390x`) fails;
* `BigEndian/PaddedPacked/V0_17_1/S390x/Gen.lean` (`padded_packed.zig`): a `u24`-backed struct
  stored value bytes first (Zig 0.16's layout), an `i24`-backed one with zero padding, a union's
  copy with the padding of its source, a union loaded whatever its padding is, or a bit-pointer's
  3-byte host read at the value's address. `BigEndian.PaddedPacked.V0_17_1.Proofs`
  (`structs_s390x`, `copies_s390x`, `fields_s390x`) fails;
* `BigEndian/VectorLanes/V0_17_1/S390x/Gen.lean` (`vector_lanes.zig`): a lane load or store
  through a lane pointer at the little-endian order, or a lane at its little-endian bit offset
  (lane `i` at `i * w`). `BigEndian.VectorLanes.V0_17_1.Proofs` (`lanes_s390x`) fails;
* `BigEndian/WideAlign/V0_17_1/S390x/Gen.lean` (`wide_align.zig`): a `u136`'s alignment cap
  dropped (32 bytes, not 24) in an array store or a load, or a capped `u128` stored at the
  little-endian order. `BigEndian.WideAlign.V0_17_1.Proofs` (`caps_s390x`) fails;
* `BigEndian/AggBytes/V0_17_1/S390x/Gen.lean` (`agg_bytes.zig`): an optional stored, an auto
  struct's field stored, or a tagged union's payload decoded, at the little-endian order; the
  struct's encoding (`Enc A`) with two field offsets swapped; or the union's `u1` tag stored with
  undefined padding bits (Zig 0.16's encoding). `BigEndian.AggBytes.V0_17_1.Proofs`
  (`bytes_s390x`, `flags_s390x`, `whole_s390x`, `tags`) fails;
* `BigEndian/F80/V0_17_1/S390x/Gen.lean` (`f80.zig`): an `f80` stored as one `u80` (Zig 0.16's
  layout) or loaded with its two words swapped, an `f80` struct field encoded at the
  little-endian order, an optional `f80`'s alignment cap dropped (stride 32, not 24), or a NaN
  constant written as one `u80` in a global or by `@memset`.
  `BigEndian.F80.V0_17_1.Proofs` (`f80_s390x`, `nan_s390x`) fails;
* `BigEndian/Names/V0_17_1/S390x/Gen.lean` (`names.zig`): a slice of an `allowzero` pointer stored
  with a little-endian length. `BigEndian.Names.V0_17_1.Proofs` (`storedNullableLenByte_s390x`) fails;
* `BigEndian/Conc/V0_15_2/{S390x,Mips64}/Gen.lean` (`concurrency.zig`): the OS futex WAIT row
  (OSF-01) given the little-endian ABI on s390x, so the kernel's compare reads the word and the
  `timespec` at the wrong byte order, or the generic errno numbering on mips64 (`ETIMEDOUT` 110,
  not 145). `BigEndian.Conc.V0_15_2.S390x.Futex` / `…Mips64.Futex` (the `#guard`s on
  `futexNoSleep` and `futexTimedOut`) fails;
* `BigEndian/HeapWord/V0_17_1/X64/Gen.lean` (`heap_word.zig` over any allocator): the word is not
  given back, or another of its bytes is read. `BigEndian.HeapWord.V0_17_1.Proofs`
  (`heapWord_spec`) fails;
* `BigEndian/HeapWordRun/V0_17_1/S390x/Gen.lean` (`heap_word_run.zig`): the atomic store at the
  little-endian order. `BigEndian.HeapWordRun.V0_17_1.Diff` (its `#guard`s) fails;
* `BigEndian/ErrCasts/V0_15_2/S390x/Gen.lean` (`err_casts.zig`): the code of an optional error in a
  `@bitCast` at the little-endian order. `BigEndian.ErrCasts.V0_15_2.Proofs` (`casts_s390x`) fails.

check.sh builds each copy with `scripts/fixtures.py mutant NAME --src OUT/NAME --fails MODULE`:
the translation builds and the module fails on it. Only then it reports the kill (`kill NAME`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from mutation_kill_log import killed as log_kill  # noqa: E402
LIBRARY = "BigEndian"
GEN = "BigEndian/V0_17_1/S390x/Gen.lean"
PACKED = "BigEndian/PackedBits/V0_17_1/S390x/Gen.lean"
LANES = "BigEndian/VectorLanes/V0_17_1/S390x/Gen.lean"
WIDE = "BigEndian/WideAlign/V0_17_1/S390x/Gen.lean"
AGG = "BigEndian/AggBytes/V0_17_1/S390x/Gen.lean"
F80 = "BigEndian/F80/V0_17_1/S390x/Gen.lean"
FUTEX_S390X = "BigEndian/Conc/V0_15_2/S390x/Gen.lean"
FUTEX_MIPS = "BigEndian/Conc/V0_15_2/Mips64/Gen.lean"
PADDED = "BigEndian/PaddedPacked/V0_17_1/S390x/Gen.lean"
NAMES = "BigEndian/Names/V0_17_1/S390x/Gen.lean"
HEAP = "BigEndian/HeapWord/V0_17_1/X64/Gen.lean"
HEAP_RUN = "BigEndian/HeapWordRun/V0_17_1/S390x/Gen.lean"
ERRORS = "BigEndian/ErrCasts/V0_15_2/S390x/Gen.lean"
PROOFS = {GEN: "BigEndian.V0_17_1.Proofs", PACKED: "BigEndian.PackedBits.V0_17_1.Proofs",
          PADDED: "BigEndian.PaddedPacked.V0_17_1.Proofs",
          LANES: "BigEndian.VectorLanes.V0_17_1.Proofs", WIDE: "BigEndian.WideAlign.V0_17_1.Proofs",
          AGG: "BigEndian.AggBytes.V0_17_1.Proofs", F80: "BigEndian.F80.V0_17_1.Proofs",
          NAMES: "BigEndian.Names.V0_17_1.Proofs",
          FUTEX_S390X: "BigEndian.Conc.V0_15_2.S390x.Futex",
          FUTEX_MIPS: "BigEndian.Conc.V0_15_2.Mips64.Futex",
          HEAP: "BigEndian.HeapWord.V0_17_1.Proofs",
          HEAP_RUN: "BigEndian.HeapWordRun.V0_17_1.Diff",
          ERRORS: "BigEndian.ErrCasts.V0_15_2.Proofs"}

# name -> (file, old, new): each `old` occurs exactly once in the retained translation `file`.
MUTANTS = {
    "bitptr-load-little-order": (GEN, "Zig.loadBitsOf .big (BitVec 12) 4 4 4 i16",
                                 "Zig.loadBitsOf .little (BitVec 12) 4 4 4 i16"),
    "bitptr-store-little-order": (GEN, "Zig.storeBitsOf .big (α := BitVec 12) 4 4 4 i5 p1",
                                  "Zig.storeBitsOf .little (α := BitVec 12) 4 4 4 i5 p1"),
    "big-endian-instances-dropped": (GEN, "\nopen scoped Zig.BigEndian\n", "\n"),
    "packed-union-get-little-order": (
        PACKED, "def U.get_a (u : U) : Zig.Result (BitVec 16) := Zig.PackedU.getOf .big 16",
        "def U.get_a (u : U) : Zig.Result (BitVec 16) := Zig.PackedU.getOf .little 16"),
    "packed-union-bits-little-order": (
        PACKED, "toBits u := Zig.PackedU.bitsAt .big 16", "toBits u := Zig.PackedU.bitsAt .little 16"),
    "packed-float-struct-little-order": (
        PACKED, "instance : Zig.Enc S where\n  size := 4\n  align := 4\n  encode v := Zig.Packed.encodeOf .big v",
        "instance : Zig.Enc S where\n  size := 4\n  align := 4\n  encode v := Zig.Packed.encodeOf .little v"),
    "padded-struct-value-first": (
        PADDED, "instance : Zig.Enc P24 where\n  size := 4\n  align := 4\n  encode v := (Zig.backingEncExt .big 24).encode",
        "instance : Zig.Enc P24 where\n  size := 4\n  align := 4\n  encode v := (Zig.intEncOf .big 24).encode"),
    "padded-signed-struct-zero-extended": (
        PADDED, "instance : Zig.Enc I24 where\n  size := 4\n  align := 4\n  encode v := (Zig.backingEncExt .big 24).encode",
        "instance : Zig.Enc I24 where\n  size := 4\n  align := 4\n  encode v := (Zig.intEncExt .big false 24).encode"),
    "padded-union-copy-keeps-padding": (
        PADDED, "  encode v := Zig.Packed.encodeExt .big v\n  decode bs := do pure ⟨",
        "  encode v := v.bytes.toArray\n  decode bs := do pure ⟨"),
    "padded-union-load-ignores-padding": (
        PADDED, "decode bs := do pure ⟨← Zig.PackedU.decodeExt .big 24 4 bs⟩",
        "decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩"),
    "padded-bitptr-host-value-bytes": (
        PADDED, "Zig.loadBitsExt .big 3 (BitVec 16) 4 4 8 i4", "Zig.loadBitsOf .big (BitVec 16) 3 4 8 i4"),
    "vector-lane-load-little-order": (
        LANES, "Zig.loadLaneOf .big (BitVec 9) 5 2 9 i3", "Zig.loadLaneOf .little (BitVec 9) 5 2 9 i3"),
    "vector-lane-store-little-order": (
        LANES, "Zig.storeLaneOf .big (α := BitVec 9) 5 2 18 i4 p1",
        "Zig.storeLaneOf .little (α := BitVec 9) 5 2 18 i4 p1"),
    "vector-lane-bit-little-offset": (
        LANES, "Zig.loadLaneOf .big (BitVec 12) 5 2 24 i3", "Zig.loadLaneOf .big (BitVec 12) 5 2 0 i3"),
    "agg-optional-little-order": (
        AGG, "Zig.store (α := Option (BitVec 32)) 4 i3 v4",
        "(letI : Zig.Enc (Option (BitVec 32)) := Zig.Enc.optionWith (Zig.intEncOf .little 32); "
        "Zig.store (α := Option (BitVec 32)) 4 i3 v4)"),
    "agg-struct-field-little-order": (
        AGG, "    let _i9 ← Zig.store (α := BitVec 32) 4 i8 p1\n    let i10 ← Zig.callM (Zig.ptrProject i5 (·.add 4))\n"
        "    let _i11 ← Zig.store (α := BitVec 16) 2 i10 p2\n    let i12 ← pure (i5)\n    match",
        "    (letI : Zig.Enc (BitVec 32) := Zig.intEncOf .little 32; Zig.store (α := BitVec 32) 4 i8 p1)\n"
        "    let i10 ← Zig.callM (Zig.ptrProject i5 (·.add 4))\n"
        "    let _i11 ← Zig.store (α := BitVec 16) 2 i10 p2\n    let i12 ← pure (i5)\n    match"),
    "agg-union-payload-little-order": (
        AGG, "| .a => do pure (.a (← @Zig.Enc.decodeAt _ d₀ bs 0))",
        "| .a => do pure (.a (← @Zig.Enc.decodeAt _ (Zig.intEncOf .little 32) bs 0))"),
    "agg-struct-offsets-swapped": (
        AGG, "(Zig.Enc.Parts.cons 6 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 0 "
        "(inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 ",
        "(Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 0 "
        "(inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 6 "),
    "agg-tag-padding-undefined": (
        AGG, "encode v := (Zig.intEncExt .big false 1).encode v.toBits",
        "encode v := (Zig.intEncOf .big 1).encode v.toBits"),
    "u136-array-cap-dropped": (
        WIDE, "Zig.Enc.vectorWith 3 (Zig.intEncExt .big false 136 (some 8))",
        "Zig.Enc.vectorWith 3 (Zig.intEncExt .big false 136)"),
    "u136-load-cap-dropped": (
        WIDE, "Zig.intEncExt .big false 136 (some 8); Zig.load (BitVec 136) 8",
        "Zig.intEncExt .big false 136; Zig.load (BitVec 136) 8"),
    "capped-u128-little-order": (
        WIDE, "Zig.intEncOf .big 128 (some 8); Zig.store (α := BitVec 128) 8 i1 p0)",
        "Zig.intEncOf .little 128 (some 8); Zig.store (α := BitVec 128) 8 i1 p0)"),
    "f80-store-u80-order": (
        F80, "[8, 2]; Zig.store (α := Zig.F80) 8 i1 p0)", "[]; Zig.store (α := Zig.F80) 8 i1 p0)"),
    "f80-load-words-swapped": (
        F80, "[8, 2]; Zig.load (Zig.F80) 8 i1)", "[2, 8]; Zig.load (Zig.F80) 8 i1)"),
    "f80-struct-field-little-order": (
        F80, "(Zig.Enc.Parts.last 0 (Zig.floatEncOf .big .f80 (some 8) [8, 2]))",
        "(Zig.Enc.Parts.last 0 (Zig.floatEncOf .little .f80 (some 8) [8, 2]))"),
    "f80-optional-cap-dropped": (
        F80, "Zig.Enc.vectorWith 2 (Zig.Enc.optionWith (Zig.floatEncOf .big .f80 (some 8) [8, 2]))",
        "Zig.Enc.vectorWith 2 (Zig.Enc.optionWith (Zig.floatEncOf .big .f80 none [8, 2]))"),
    "f80-nan-global-one-integer": (
        F80, "[8, 2]; ((Zig.wordsEncOf .big 80 (some 8) [8, 2])", "[8, 2]; ((Zig.wordsEncOf .big 80 (some 8) [])"),
    "f80-nan-memset-one-integer": (
        F80, "letI : Zig.Enc (BitVec 80) := Zig.wordsEncOf .big 80 (some 8) [8, 2]; Zig.memset",
        "letI : Zig.Enc (BitVec 80) := Zig.wordsEncOf .big 80 (some 8) []; Zig.memset"),
    "nullable-slice-little-order": (NAMES, "Zig.nullableSliceEncAt .big", "Zig.nullableSliceEncAt .little"),
    "futex-wait-little-order": (
        FUTEX_S390X, "(abi := { order := .big, errnos := .generic, kernelHigh := false })",
        "(abi := { order := .little, errnos := .generic, kernelHigh := false })"),
    "futex-mips-generic-errno": (
        FUTEX_MIPS, "(abi := { order := .big, errnos := .mips, kernelHigh := true })",
        "(abi := { order := .big, errnos := .generic, kernelHigh := true })"),
    "heap-word-not-freed": (
        HEAP, "      let _i16 ← Zig.callC (mem_Allocator_destroy__anon_7fa4accb9a56 p0 v3)\n", ""),
    "heap-word-other-byte": (HEAP, "(i9.elem 1 (3 : BitVec 64))", "(i9.elem 1 (2 : BitVec 64))"),
    "heap-word-store-little-order": (HEAP_RUN, "Zig.atomicStoreCOf .big", "Zig.atomicStoreCOf .little"),
    "error-code-little-order": (
        ERRORS, "(o := .big)); Zig.reprCast (Vector (Option (Zig.ErrName)) 2)",
        "(o := .little)); Zig.reprCast (Vector (Option (Zig.ErrName)) 2)"),
}


def mutate(source, name):
    _, old, new = MUTANTS[name]
    if source.count(old) != 1:
        raise SystemExit(f"{name}: mutation anchor not found exactly once: {old!r}")
    return source.replace(old, new)


def generate(out):
    for name, (gen, _, _) in MUTANTS.items():
        target = Path(out) / name
        shutil.copytree(HERE / LIBRARY, target / LIBRARY)
        (target / gen).write_text(mutate((HERE / gen).read_text(encoding="utf-8"), name),
                                  encoding="utf-8")
        print(name, PROOFS[gen])


def kill(name):
    if name not in MUTANTS:
        raise SystemExit(f"unknown mutant {name}")
    log_kill("tests/roadmap/big-endian/mutations.py", name, "tests/roadmap/big-endian/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        for name, (gen, _, _) in MUTANTS.items():
            source = (HERE / gen).read_text(encoding="utf-8")
            assert mutate(source, name) != source, name
        print(f"big-endian mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "generate":
        generate(argv[2])
    elif len(argv) == 3 and argv[1] == "kill":
        kill(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | generate OUT | kill NAME")


if __name__ == "__main__":
    main(sys.argv)
