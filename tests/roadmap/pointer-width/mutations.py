#!/usr/bin/env python3
"""T02 mutants of the retained pointer-width translations (`PointerWidth/{Wasm32,X64}/Gen.lean`
and `PointerWidth/CInts/V0_17_1/{Wasm32,X64}/Gen.lean`).

`run WORK` takes the directory `check.sh` built the clean `PointerWidth/**/Gen.olean` files in
(LEAN_PATH must reach the Lake libraries), builds one mutated Gen.lean per mutant below it and
elaborates the translation's proofs (`PointerWidth/Proofs.lean` or
`PointerWidth/CInts/V0_17_1/Proofs.lean`) against it. Each mutant is well-typed Lean that changes
one width-dependent fact of one translation (the in-memory layout of a pointer, a slice or an
extern struct of C integers, the overflow of an addition, a C integer conversion, a bounds check
or an allocation size); it is killed only when the
proofs fail in exactly the theorems that state the fact (`broken`), never by an import or a type
error. Only then it reports the kill (`kill`). A mutant of an atomics or a vectors translation
(`LINE_MUTANTS`, `PointerWidth/{Atomics,Vectors,CPtrs}/V0_17_1/{Wasm32,X64}/Gen.lean`, which have no
theorem)
is killed when its `Lines.lean` runs and exactly the lines of its cases differ from the native
observation. `--self-test` checks every anchor.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import build_gen, edit, reject, run as run_lean  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402


# name -> (namespace, edits, theorems of Proofs.lean that must fail). Each `old` occurs exactly once.
MUTANTS = {
    # A pointer stored with the 64-bit layout: the slice moves from offset 4 to 8, the view grows.
    "wasm32-view-uses-64-bit-pointer-layout": ("Wasm32", [
        ("Zig.Enc.record 12 4 (fun (v : View)", "Zig.Enc.record 16 4 (fun (v : View)"),
        ("(Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (Zig.Slice32)))",
         "(Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Slice32)))"),
    ], ["view_layout", "restLen_w32"]),
    # The 32-bit layout on the 64-bit target: the slice at offset 4, inside the 8-byte pointer.
    "x64-view-uses-32-bit-pointer-layout": ("X64", [
        ("(Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Slice)))",
         "(Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (Zig.Slice)))"),
    ], ["restLen_x64"]),
    # `usize` addition wraps instead of reporting overflow.
    "wasm32-usize-add-wraps": ("Wasm32", [
        ("let i1 ← Zig.add false p0 (1 : BitVec 32)", "let i1 ← pure (Zig.addWrap p0 (1 : BitVec 32))"),
    ], ["succ_w32", "succ_boundary"]),
    # The byte-count overflow flag is read the wrong way round.
    "x64-byte-count-overflow-flag-inverted": ("X64", [
        ("let i4 ← pure (i3 != (0 : BitVec 1))", "let i4 ← pure (i3 == (0 : BitVec 1))"),
    ], ["byteCount_x64", "byteCount_boundary"]),
    # `index == len` passes the bounds check.
    "wasm32-bounds-check-allows-length": ("Wasm32", [
        ("let i3 ← pure (Zig.lt false p1 i2)", "let i3 ← pure (Zig.le false p1 i2)"),
    ], ["at_w32"]),
    # The allocation is requested with one-byte items: the 32-bit size check never fires at 2^30.
    "wasm32-alloc-item-size-one": ("Wasm32", [
        ("Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 32) p1)",
         "Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 32) p1)"),
    ], ["zeros_overflow_w32", "zeros_overflow_returns_w32"]),
    # c_ints.zig (`PointerWidth/CInts/V0_17_1/Proofs.lean`).
    # `c_long` incremented as unsigned: the signed 32-bit overflow point moves.
    "wasm32-c-long-add-unsigned": ("CInts/V0_17_1/Wasm32", [
        ("def longSucc (p0 : BitVec 32) : Zig.Result (BitVec 32) := do\n  let e ← ((do\n"
         "    let i1 ← Zig.add true p0 (1 : BitVec 32)",
         "def longSucc (p0 : BitVec 32) : Zig.Result (BitVec 32) := do\n  let e ← ((do\n"
         "    let i1 ← Zig.add false p0 (1 : BitVec 32)"),
    ], ["longSucc_w32", "succ_boundary"]),
    # `c_long` → `c_int` truncates without the range check.
    "x64-c-long-narrowing-unchecked": ("CInts/V0_17_1/X64", [
        ("let i1 ← Zig.intCast true true 32 p0", "let i1 ← pure (Zig.trunc 32 p0)"),
    ], ["longToInt_x64", "longToInt_boundary"]),
    # `c_int` → `c_long` zero-extends instead of sign-extending.
    "x64-c-int-widening-zero-extends": ("CInts/V0_17_1/X64", [
        ("Zig.intCast true true 64 p0 (safe := false)", "Zig.intCast false true 64 p0 (safe := false)"),
    ], ["intToLong_x64", "intToLong_boundary"]),
    # `long long` with the i386 System V offset 4 in `{ char, long long, … }`.
    "wasm32-long-long-at-offset-4": ("CInts/V0_17_1/Wasm32", [
        ("(Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 64))",
         "(Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (BitVec 64))"),
    ], ["mixed_w32"]),
    # `unsigned long` stored at the LP64 offset in the ILP32 struct.
    "wasm32-c-ulong-at-lp64-offset": ("CInts/V0_17_1/Wasm32", [
        ("Zig.Enc.record 24 8 (fun (v : Mixed)", "Zig.Enc.record 28 8 (fun (v : Mixed)"),
        ("(Zig.Enc.Parts.last 20 (inferInstance : Zig.Enc (BitVec 32)))",
         "(Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (BitVec 32)))"),
    ], ["layout_sizes", "mixed_w32", "setMixedUs_w32"]),
    # handles.zig (`PointerWidth/Handles/V0_17_1/Proofs.lean`): a `std.Thread` handle with the 64-bit
    # layout in the wasm32 struct (the word after it moves to offset 8), and an array of handles
    # read at the 64-bit stride.
    "wasm32-thread-handle-eight-bytes": ("Handles/V0_17_1/Wasi", [
        ("Zig.Enc.record 8 4 (fun (v : Job)", "Zig.Enc.record 12 4 (fun (v : Job)"),
        ("(Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.ThreadId)) (Zig.Enc.Parts.last 4 ",
         "(Zig.Enc.Parts.cons 0 (Zig.threadEnc .w64) (Zig.Enc.Parts.last 8 "),
    ], ["sizes_wasi", "put_wasi"]),
    "wasm32-thread-handle-stride-8": ("Handles/V0_17_1/Wasi", [
        ("Zig.load (Zig.ThreadId) 4 (p0.elemOf 4 p1)", "Zig.load (Zig.ThreadId) 4 (p0.elemOf 8 p1)"),
    ], ["swap_wasi"]),
    # The Zig 0.14.1 exports (the instantiated proofs of `PointerWidth/V0_14_1`,
    # `CInts/V0_14_1`, `Names/V0_14_1`): the `usize` increment wraps; `c_long` is incremented as
    # unsigned; 0.14.1's `@errorName` (from the compilation's error table) is one byte too long.
    "wasm32-0141-usize-add-wraps": ("V0_14_1/Wasm32", [
        ("let i1 ← Zig.add false p0 (1 : BitVec 32)", "let i1 ← pure (Zig.addWrap p0 (1 : BitVec 32))"),
    ], ["succ_w32", "succ_boundary"]),
    "wasm32-0141-c-long-add-unsigned": ("CInts/V0_14_1/Wasm32", [
        ("def longSucc (p0 : BitVec 32) : Zig.Result (BitVec 32) := do\n  let e ← ((do\n"
         "    let i1 ← Zig.add true p0 (1 : BitVec 32)",
         "def longSucc (p0 : BitVec 32) : Zig.Result (BitVec 32) := do\n  let e ← ((do\n"
         "    let i1 ← Zig.add false p0 (1 : BitVec 32)"),
    ], ["longSucc_w32", "succ_boundary"]),
    "wasm32-0141-error-name-length-plus-one": ("Names/V0_14_1/Wasm32", [
        ("BitVec.ofNat 32 e.utf8ByteSize⟩", "BitVec.ofNat 32 (e.utf8ByteSize + 1)⟩"),
    ], ["faultName_w32"]),
}


# atomics.zig (`PointerWidth/Atomics/<version>/<target>/Lines.lean`, no theorem): name ->
# (namespace, edits, observation, the cases whose lines must change). Killed only when the
# mutated translation builds, its lines run, and exactly those lines differ from the native
# observation.
LINE_MUTANTS = {
    # The `usize` word stored with eight bytes on wasm32 (its global has four).
    "wasm32-atomic-usize-store-eight-bytes": ("Atomics/V0_17_1/Wasm32", [
        ("    let _i1 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 4 (⟨some 8, 0⟩ : Zig.Ptr) p0\n"
         "    let i2 ← Zig.load (BitVec 8) 1 (⟨some 8, 0⟩ : Zig.Ptr)",
         "    let _i1 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 4 (⟨some 8, 0⟩ : Zig.Ptr) (p0.setWidth 64)\n"
         "    let i2 ← Zig.load (BitVec 8) 1 (⟨some 8, 0⟩ : Zig.Ptr)"),
    ], "atomics-wasm32.txt", ["usizeBytes"]),
    # A 32-bit RMW on the 64-bit `usize` word: the add wraps at 2^32 on x86_64.
    "x64-atomic-usize-rmw-32-bit": ("Atomics/V0_17_1/X64", [
        ("    let _i3 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr) p1\n",
         "    let _i3 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr) (p1.setWidth 32)\n"),
    ], "atomics-x86_64-linux.txt", ["usizeAdd", "usizeAddTop"]),
    # aarch64-linux's unsigned `c_char` widened to `c_int` with sign extension.
    "a64-c-char-widened-signed": ("CChar/V0_17_1/A64", [
        ("    let i2 ← Zig.intCast false true 32 i1 (safe := false)\n    pure (.ret i2)) : Zig.M fromByteLocals",
         "    let i2 ← Zig.intCast true true 32 i1 (safe := false)\n    pure (.ret i2)) : Zig.M fromByteLocals"),
    ], "c_char-aarch64-linux.txt", ["fromByteHigh"]),
    # aarch64-linux's unsigned `c_char` shifted right arithmetically.
    "a64-c-char-shift-arithmetic": ("CChar/V0_17_1/A64", [
        ("Zig.shr false i1 (1 : BitVec 3)", "Zig.shr true i1 (1 : BitVec 3)"),
    ], "c_char-aarch64-linux.txt", ["shr"]),
    # aarch64-linux's unsigned `c_char`s compared as signed bytes.
    "a64-c-char-compare-signed": ("CChar/V0_17_1/A64", [
        ("Zig.lt false i4 i5", "Zig.lt true i4 i5"),
    ], "c_char-aarch64-linux.txt", ["lessHigh"]),
    # C pointer arithmetic with a 1-byte stride for `u16` items: the offset pointer is `n` bytes
    # past the base, and its item read is misaligned (n = 3) or another item (n = 4).
    "wasm32-c-pointer-u16-stride-1": ("CPtrs/V0_17_1/Wasm32", [
        ("(Zig.ptrProject i12 (·.elemSigned 2 p0))", "(Zig.ptrProject i12 (·.elemSigned 1 p0))"),
    ], "cptrs-wasm32.txt", ["cAddDiff", "cAddDiffEnd"]),
    # `@intFromPtr` of a null `?*T` at 32 bits gives 1, not 0.
    "wasm32-optional-null-address-one": ("CPtrs/V0_17_1/Wasm32", [
        ("Zig.optPtrAddrOf .w32 v2", "(v2).elim (pure 1) (Zig.ptrAddrOf .w32)"),
    ], "cptrs-wasm32.txt", ["optAddrNull"]),
    # A C pointer to address zero converted to `?[*]T` as `some`, not `null`.
    "wasm32-c-null-to-optional-some": ("CPtrs/V0_17_1/Wasm32", [
        ("Zig.callM (Zig.ptrToOptional i1)", "pure (some i1)"),
    ], "cptrs-wasm32.txt", ["cToOptionalNull"]),
    # A stored C pointer with the 64-bit dictionary on wasm32: the second item of `[2][*c]u16`
    # (offset 4 of the array's 8 bytes) is written with eight bytes, past the array's end.
    "wasm32-c-pointer-stored-eight-bytes": ("CPtrs/V0_17_1/Wasm32", [
        ("(letI : Zig.Enc (Zig.Ptr) := (Zig.nullablePtrEncOf .w32); Zig.store (α := Zig.Ptr) 4 i14 i16)",
         "(letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.store (α := Zig.Ptr) 4 i14 i16)"),
    ], "cptrs-wasm32.txt", ["cArrayDeref", "cArrayDerefZero"]),
    # A stored C pointer read without the null dictionary: zeroed bytes are no pointer
    # (`.illegal`), not `null`.
    "wasm32-c-pointer-zero-bytes-not-null": ("CPtrs/V0_17_1/Wasm32", [
        ("(letI : Zig.Enc (Zig.Ptr) := (Zig.nullablePtrEncOf .w32); Zig.load (Zig.Ptr) 4 i0)",
         "(letI : Zig.Enc (Zig.Ptr) := Zig.ptrEnc .w32; Zig.load (Zig.Ptr) 4 i0)"),
    ], "cptrs-wasm32.txt", ["cZeroedIsNull"]),
    # A `usize` vector lane at the 64-bit stride on wasm32: lane 1 lands on lane 2's bits.
    "wasm32-vector-usize-lane-stride-64": ("Vectors/V0_17_1/Wasm32", [
        ("Zig.storeLane (α := BitVec 32) 12 4 32 i5 p1", "Zig.storeLane (α := BitVec 32) 12 4 64 i5 p1"),
    ], "vectors-wasm32.txt", ["usizeLanes", "usizeLanesTop"]),
    # The vector after a `usize` field at the 32-bit offset 4 on x86_64 (its store, the
    # `@offsetOf` constant and the byte view's start).
    "x64-vector-after-usize-at-offset-4": ("Vectors/V0_17_1/X64", [
        ("Zig.ptrProject i2 (·.add 8)", "Zig.ptrProject i2 (·.add 4)"),
        ("i15 (·.elem 1 (8 : BitVec 64))", "i15 (·.elem 1 (4 : BitVec 64))"),
        ("(34359738368 : BitVec 64)", "(17179869184 : BitVec 64)"),
    ], "vectors-x86_64-linux.txt", ["afterUsize"]),
}


def proofs(namespace):
    """The proofs of a translation: `PointerWidth/Proofs.lean`, or the `Proofs.lean` next to a
    nested translation (`CInts/V0_17_1/Wasm32` → `PointerWidth/CInts/V0_17_1/Proofs.lean`)."""
    return HERE / "PointerWidth" / namespace.rpartition("/")[0] / "Proofs.lean"


def build(name, work):
    namespace, edits = (MUTANTS.get(name) or LINE_MUTANTS[name])[:2]
    gen = f"PointerWidth/{namespace}/Gen.lean"
    target = Path(work) / "mutants" / name
    # Lean resolves a module by the first search-path entry that holds its root directory, so the
    # copy holds the other translations' oleans too.
    shutil.copytree(Path(work) / "PointerWidth", target / "PointerWidth")
    build_gen(name, target, gen, edit((HERE / gen).read_text(encoding="utf-8"), edits, name), work)
    return target


def changed_lines(name, target, work):
    """Run the mutant's `Lines.lean`; the cases whose lines differ from the observation."""
    namespace, _, observation, _ = LINE_MUTANTS[name]
    rc, out = run_lean(["-R", HERE, "--run", HERE / "PointerWidth" / namespace / "Lines.lean"], target, work)
    if rc != 0:
        sys.stderr.write(out[-4000:])
        raise SystemExit(f"{name}: the mutant's lines do not run")
    expected = (HERE / "observed" / observation).read_text(encoding="utf-8").splitlines()
    got = out.splitlines()
    if [g.partition(":")[0] for g in got] != [e.partition(":")[0] for e in expected]:
        raise SystemExit(f"{name}: the mutant's lines are not the cases of {observation}")
    return sorted(e.partition(":")[0] for e, g in zip(expected, got) if e != g)


def run(work):
    for name in [*MUTANTS, *LINE_MUTANTS]:
        target = build(name, work)
        if name in MUTANTS:
            source = proofs(MUTANTS[name][0])
            rc, out = run_lean(["-R", HERE, source], target, work)
            reject(name, rc, out, source, MUTANTS[name][2])
        else:
            changed, cases = changed_lines(name, target, work), sorted(LINE_MUTANTS[name][3])
            if changed != cases:
                raise SystemExit(f"{name}: survived: changed lines {changed}, expected {cases}")
            print(f"kill {name}: lines {', '.join(changed)} differ from the observation")
        log_kill("tests/roadmap/pointer-width/mutations.py", name, "tests/roadmap/pointer-width/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        for name, (namespace, edits, *_) in [*MUTANTS.items(), *LINE_MUTANTS.items()]:
            source = (HERE / f"PointerWidth/{namespace}/Gen.lean").read_text(encoding="utf-8")
            assert edit(source, edits, name) != source, name
        print(f"pointer-width mutant self-test: {len(MUTANTS) + len(LINE_MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "run":
        run(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
