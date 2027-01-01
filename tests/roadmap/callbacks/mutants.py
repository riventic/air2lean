#!/usr/bin/env python3
"""Semantic mutants of the retained E02 translations (`Callbacks/Gen.lean`, `Callbacks/Async.lean`, `Callbacks/Observers.lean`),
of A01's `asm-effects/AsmEnv/Gen.lean` and of M04's `interfaces/Interfaces/{Sentinel,Wide,Grow,Raw,Kinds}.lean`.

`generate ROOT OUT` writes, per mutant of the fixture ROOT (`callbacks`, `asm-env`, `sentinel`), a mutated
copy of its module under `OUT/<name>/<Module path>` and prints `name:<Module path>:<Proofs path>`.
Each mutant is well-typed Lean that changes one semantic point. `classify NAME STATUS LOG PROOFS`
requires that Lean rejected the unchanged proofs, with every located error inside the targeted
theorems and at least one in each. `--self-test` checks every anchor.
"""
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROADMAP = Path(__file__).resolve().parents[1]

# fixture -> name -> (module path, proofs path, [(scope, old, new)], must fail, may fail)
MUTANTS = {
    "callbacks": {
        # The registry model's arm dropped: a pointer to `ext_visit` no longer runs its contract.
        "model_arm_dropped": ("Callbacks/Gen.lean", "Callbacks/Proofs.lean",
            [("def evaluate", "if p0 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (air2lean_model_0 p1 p2) else ", "")],
            {"evaluate_eq"}, {"evaluate_spec"}),
        # An unknown function pointer given an empty effect instead of `.illegal`.
        "unknown_admitted": ("Callbacks/Gen.lean", "Callbacks/Proofs.lean",
            [("def evaluate", "else throw .illegal)", "else pure true)")],
            {"evaluate_eq"}, {"evaluate_spec"}),
        # A callback that writes another block than its context's (P09: the contract's frame).
        "callback_writes_other_block": ("Callbacks/Gen.lean", "Callbacks/Proofs.lean",
            [("def sumVisit", "Zig.store (α := BitVec 32) 4 p0", "Zig.store (α := BitVec 32) 4 ⟨some 0, 0⟩")],
            {"sumVisit_eq"}, {"sumVisit_holds"}),
        # The observer loop goes on after an answer that asks to stop: the library's invariant of a loop
        # of contracted calls says that no answer so far did (P09).
        "observer_ignores_answer": ("Callbacks/Observers.lean", "Callbacks/ObserverProofs.lean",
            [("def firstRefused.loop", "(!i", "(false && i")],
            {"firstRefused_calls"}, {"firstRefused_spec"}),
        # The loop writes a block of its own before the call (P09).
        "observer_writes": ("Callbacks/Observers.lean", "Callbacks/ObserverProofs.lean",
            [("def reloaded.loop", "  Zig.callM Zig.tick\n",
              "  Zig.callM Zig.tick\n  Zig.callM (Zig.store (α := BitVec 32) 4 p2 (0 : BitVec 32))\n")],
            {"reloaded_calls"}, {"reloaded_spec"}),
        # The asynchronous call without its footprint claim (EXT-04).
        "claim_dropped": ("Callbacks/Async.lean", "Callbacks/AsyncProofs.lean",
            [("def air2lean_model_0 ", "Zig.External.claim p0 .write *> ", "")],
            {"model_claims"}, {"worker_spec", "worker_eq"}),
        # The asynchronous call without its stop: no other thread runs before the callback.
        "model_stop_dropped": ("Callbacks/Async.lean", "Callbacks/AsyncProofs.lean",
            [("def worker", "Zig.callSharedC (air2lean_model_0 p1 p2)", "Zig.callMC (air2lean_model_0 p1 p2)")],
            {"worker_eq"}, {"worker_spec"}),
    },
    "asm-env": {
        # rdtsc as one repeatable value: the counter read replaced by a constant.
        "env_read_constant": ("AsmEnv/Gen.lean", "AsmEnv/Proofs.lean",
            [("def ticks", "Zig.callM (Zig.Asm.envWord 64 >>= fun e0 => pure (e0))", "pure (0 : BitVec 64)")],
            {"elapsed_eq"}, {"elapsed_counter", "elapsed_not_repeatable"}),
        # The region write of `rep stosb` dropped.
        "region_write_dropped": ("AsmEnv/Gen.lean", "AsmEnv/Proofs.lean",
            [("def fill ", "    let _i7 ← Zig.callM (Zig.Asm.writeRegion a7o0 ((a7o1).toNat) a7.2.2)\n", "")],
            {"fill_eq"}, {"fill_frame", "fill_zero"}),
        # The overlap guard of `rep movsb` dropped.
        "region_guard_dropped": ("AsmEnv/Gen.lean", "AsmEnv/Proofs.lean",
            [("def copy ", "    let _i9 ← Zig.Asm.guard [(a9o0, (a9o2).toNat), (a9o1, (a9o2).toNat)]\n", "")],
            {"copy_eq"}, {"copy_frame", "copy_overlap"}),
        # A02 phase 5: the string block's operand size changed (`rep stosw` for `rep stosb`): the
        # footprint check still holds, the stored bytes do not.
        "stos_width_changed": ("AsmEnv/Gen.lean", "AsmEnv/Proofs.lean",
            [("def airIsaFx_1238397235_block ", "  w := .w8\n", "  w := .w16\n")],
            {"fill_block"}, set()),
        # `rep movsq` for `rep movsb`: eight bytes per element, so not the bytes read.
        "movs_width_changed": ("AsmEnv/Gen.lean", "AsmEnv/Proofs.lean",
            [("def airIsaFx_3078613810_block ", "  w := .w8\n", "  w := .w64\n")],
            {"copy_block"}, set()),
    },
    # M04: the translated `std.mem.Allocator.allocSentinel` path (real std code, 0.17.1) under
    # `SentinelSpec`'s every-allocator contract proofs.
    "sentinel": {
        # `allocWithOptionsRetAddr` asks for `n` bytes instead of `n + 1`: no room for the sentinel.
        "sentinel-alloc-omits-extra-byte": ("Interfaces/Sentinel.lean", "Interfaces/SentinelSpec.lean",
            [("def mem_Allocator_allocWithOptionsRetAddr__", "    let i3 ← Zig.add false p1 (1 : BitVec 64)\n",
              "    let i3 ← pure p1\n")],
            {"make_spec"}, set()),
        # The sentinel is stored at item 0 instead of after the `n` items.
        "sentinel-stored-at-item-0": ("Interfaces/Sentinel.lean", "Interfaces/SentinelSpec.lean",
            [("def mem_Allocator_allocWithOptionsRetAddr__", "Zig.ptrProject v15.ptr (·.elem 1 p1))",
              "Zig.ptrProject v15.ptr (·.elem 1 0))")],
            {"make_spec"}, set()),
        # The same path for item types wider than a byte (`Interfaces/Wide.lean`: one copy of the
        # wrappers per item type) under `WideSpec`, where bytes and items differ.
        # `allocWithSizeAndAlignment` of `u32` asks for one byte per item instead of four.
        "wide-alloc-bytes-are-item-count": ("Interfaces/Wide.lean", "Interfaces/WideSpec.lean",
            [("def mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810",
              "math_mul__anon_44faaf286c79 (4 : BitVec 64) p1", "math_mul__anon_44faaf286c79 (1 : BitVec 64) p1")],
            {"make32_spec"}, {"realloc32_spec"}),
        # `allocBytesAligned` of `u32` asks the allocator for alignment 1 instead of 4.
        "wide-alloc-alignment-is-one": ("Interfaces/Wide.lean", "Interfaces/WideSpec.lean",
            [("def mem_Allocator_allocBytesAligned__anon_c9141768de1a",
              "mem_Alignment.«4» p2", "mem_Alignment.«1» p2")],
            {"make32_spec"}, {"realloc32_spec"}),
        # The `u32` sentinel is stored at byte `n` instead of item `n` (byte `4 * n`).
        "wide-sentinel-at-byte-n": ("Interfaces/Wide.lean", "Interfaces/WideSpec.lean",
            [("def mem_Allocator_allocWithOptionsRetAddr__anon_e27387733d94",
              "Zig.ptrProject v16.ptr (·.elem 4 p1))", "Zig.ptrProject v16.ptr (·.elem 1 p1))")],
            {"make32_spec"}, set()),
        # `free` of a `[:0]u64` gives back `len + 1` bytes instead of `(len + 1) * 8`.
        "wide-free-bytes-are-item-count": ("Interfaces/Wide.lean", "Interfaces/WideSpec.lean",
            [("def mem_Allocator_free__anon_dddca57af15b",
              "let i5 ← Zig.mul false i4 (8 : BitVec 64) (safe := false)", "let i5 ← pure i4")],
            {"release64_spec"}, set()),
        # `reallocAdvanced` of `u16` asks for one byte per item instead of two.
        "wide-realloc-bytes-are-item-count": ("Interfaces/Wide.lean", "Interfaces/WideSpec.lean",
            [("def mem_Allocator_reallocAdvanced__anon_37f73f8446a2",
              "math_mul__anon_44faaf286c79 (2 : BitVec 64) p2", "math_mul__anon_44faaf286c79 (1 : BitVec 64) p2")],
            {"realloc16_spec"}, set()),
        # Growth of the sentinel slice itself (`Interfaces/Grow.lean`) under `GrowSpec`:
        # `mem.absorbSentinel` of a `[:0]u8` returns `len` items instead of `len + 1`, so `realloc`,
        # `remap`, `resize` and `free` hand the allocator one byte less than the grant (what the std
        # of Zig 0.15.2 and 0.14.1 does).
        "grow-absorb-omits-sentinel": ("Interfaces/Grow.lean", "Interfaces/GrowSpec.lean",
            [("def mem_absorbSentinel__anon_2445b0d558b2",
              "    let i7 ← Zig.add false i6 (1 : BitVec 64)\n", "    let i7 ← pure i6\n")],
            {"free8_spec", "realloc8_spec", "move8_grant", "fit8_grant"}, set()),
        # The failure path of the `u8` `realloc` (`Interfaces/Sentinel.lean`): when the new
        # allocation fails, the old buffer is made undefined before `error.OutOfMemory` returns
        # (std: "memory shouldn't be modified on realloc failure").
        "sentinel-realloc-failure-clobbers-old": ("Interfaces/Sentinel.lean", "Interfaces/SentinelSpec.lean",
            [("def mem_Allocator_reallocAdvanced__anon_0df1ef68623e",
              "                  pure (.ret (.error \"OutOfMemory\" : Except Zig.ErrName (Zig.Slice)))))\n",
              "                  Zig.callMC (Zig.memset (α := BitVec 8) 1 i34.ptr i34.len none)\n"
              "                  pure (.ret (.error \"OutOfMemory\" : Except Zig.ErrName (Zig.Slice)))))\n")],
            {"realloc_spec"}, set()),
        # The `u8` `realloc` path: a moved buffer is not copied (`@memcpy` dropped).
        "sentinel-realloc-move-omits-copy": ("Interfaces/Sentinel.lean", "Interfaces/SentinelSpec.lean",
            [("def mem_Allocator_reallocAdvanced__anon_0df1ef68623e",
              "                    let _i116 ← Zig.callMC (Zig.memcpy 1 1 1 i83.ptr i104 i83.len i95.len)\n", "")],
            {"realloc_spec"}, set()),
        # The raw entry points (`Interfaces/Raw.lean`) under `RawSpec`: `rawFree` is called at
        # alignment 1 for a grant at alignment 4, outside the contract's precondition.
        "raw-free-alignment-is-one": ("Interfaces/Raw.lean", "Interfaces/RawSpec.lean",
            [("def give ", "p1 mem_Alignment.«4» i2", "p1 mem_Alignment.«1» i2")],
            {"give_spec"}, set()),
        # Sentinel buffers of other item kinds (`Interfaces/Kinds.lean`) under `KindsSpec`, one
        # mutant per kind, each breaking what distinguishes the kind.
        # `[:0xff]u8`: `allocSentinel` stores and checks the sentinel `0` instead of `0xff`.
        "kinds-ff-sentinel-is-zero": ("Interfaces/Kinds.lean", "Interfaces/KindsSpec.lean",
            [("def mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1",
              "1 i26 (255 : BitVec 8)", "1 i26 (0 : BitVec 8)"),
             ("def mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1",
              "pure ((255 : BitVec 8) == i40)", "pure ((0 : BitVec 8) == i40)")],
            {"makeFf_spec"}, set()),
        # `[:null]?*u8`: `allocSentinel` stores and checks a non-null sentinel (the buffer's own
        # address) instead of `null`.
        "kinds-opt-sentinel-is-non-null": ("Interfaces/Kinds.lean", "Interfaces/KindsSpec.lean",
            [("def mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137e",
              "8 i27 none", "8 i27 (some v16.ptr)"),
             ("def mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137e",
              "Zig.optPtrEqAddr none i41", "Zig.optPtrEqAddr (some v16.ptr) i41")],
            {"makeOpt_spec"}, set()),
        # `[:0]f32`: `allocSentinel` stores `-0.0` instead of `+0.0`; the program's own float
        # comparison with `0` still passes, only the sentinel's bytes differ.
        "kinds-flt-sentinel-is-negative-zero": ("Interfaces/Kinds.lean", "Interfaces/KindsSpec.lean",
            [("def mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6e",
              "4 i27 (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32)",
              "4 i27 (Zig.Float.ofBits (2147483648 : BitVec 32) : Zig.F32)")],
            {"makeFlt_spec"}, set()),
        # `[:0]align(16) u16`: `allocWithOptions` asks for, and checks, the natural alignment 2
        # instead of 16 (the code of a `[:0]u16`).
        "kinds-over-alignment-is-natural": ("Interfaces/Kinds.lean", "Interfaces/KindsSpec.lean",
            [("def mem_Allocator_allocBytesAligned__anon_332dbb1df1a8", "mem_Alignment.«16» p2", "mem_Alignment.«2» p2"),
             ("def mem_Allocator_allocBytesAligned__anon_332dbb1df1a8", "(15 : BitVec 64)", "(1 : BitVec 64)"),
             ("def mem_Allocator_allocBytesAligned__anon_332dbb1df1a8", "Zig.checkAlign 16 v9", "Zig.checkAlign 2 v9")],
            {"makeOver_spec"}, set()),
        # `dupeSentinel`: the copy omits the sentinel item: its store is dropped, and so is the
        # safety check's load of it (as in an unchecked build), so the walk reaches the result;
        # the copy of an empty slice then holds no sentinel either.
        "kinds-copy-omits-sentinel": ("Interfaces/Kinds.lean", "Interfaces/KindsSpec.lean",
            [("def mem_Allocator_dupeSentinel__anon_294b7c9823bd",
              "              let _i51 ← Zig.store (α := BitVec 8) 1 i50 (0 : BitVec 8)\n", ""),
             ("def mem_Allocator_dupeSentinel__anon_294b7c9823bd",
              "Zig.callMC (Zig.checkSentinelIndex i64.len i55 >>= fun _ => Zig.load (BitVec 8) 1 (i64.ptr.elem 1 i55))",
              "pure (0 : BitVec 8)")],
            {"copy_spec", "copy_empty_spec"}, set()),
        # The integer-like items of the same program (`Interfaces/Kinds.lean`) under
        # `KindsIntSpec`, one mutant per obligation that distinguishes them from the unsigned items
        # with sentinel `0`. `[:-1]i8`: `allocSentinel` stores and checks `0` instead of `-1`.
        "kindsint-s8-sentinel-is-zero": ("Interfaces/Kinds.lean", "Interfaces/KindsIntSpec.lean",
            [("def mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ec",
              "1 i27 (-(1 : BitVec 8))", "1 i27 (0 : BitVec 8)"),
             ("def mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ec",
              "pure ((-(1 : BitVec 8)) == i41)", "pure ((0 : BitVec 8) == i41)")],
            {"makeS8_spec"}, set()),
        # The 16-byte items (`[:0]u128`, `[:-1]i128`): `allocBytesAligned` asks for, and checks,
        # alignment 8 instead of 16 (what `@alignOf(u128)` was on x86_64 before LLVM 18). The
        # function is shared by both 16-byte items and their `realloc`s, so their walks fail too.
        "kindsint-u128-alignment-is-eight": ("Interfaces/Kinds.lean", "Interfaces/KindsIntSpec.lean",
            [("def mem_Allocator_allocBytesAligned__anon_332dbb1df1a8", "mem_Alignment.«16» p2", "mem_Alignment.«8» p2"),
             ("def mem_Allocator_allocBytesAligned__anon_332dbb1df1a8", "(15 : BitVec 64)", "(7 : BitVec 64)"),
             ("def mem_Allocator_allocBytesAligned__anon_332dbb1df1a8", "Zig.checkAlign 16 v9", "Zig.checkAlign 8 v9")],
            {"makeU128_spec", "makeS128_spec"},
            {"reallocU128_spec", "reallocS128_spec", "appendU128_grant", "appendS128_grant",
             "resizeU128_grant", "resizeS128_grant"}),
        # `[:.end]E` (an exhaustive `enum(u8)`): `allocSentinel` stores and checks the tag `.a`
        # (byte 0) instead of `.end` (byte 2).
        "kindsint-enum-sentinel-is-a": ("Interfaces/Kinds.lean", "Interfaces/KindsIntSpec.lean",
            [("def mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17b",
              "1 i27 E.«end»", "1 i27 E.a"),
             ("def mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17b",
              "pure (E.«end» == i41)", "pure (E.a == i41)")],
            {"makeEnum_spec"}, set()),
    },
}
ROOTS = {"callbacks": ROADMAP / "callbacks", "asm-env": ROADMAP / "asm-effects", "sentinel": ROADMAP / "interfaces"}
# The CI check that runs each fixture's mutants (the kill it reports: scripts/mutation_kill_log.py).
CHECKS = {"callbacks": "tests/roadmap/callbacks/check.sh", "asm-env": "tests/roadmap/asm-effects/check.sh",
          "sentinel": "tests/roadmap/interfaces/check.sh"}
sys.path.insert(0, str(ROADMAP.parents[1] / "scripts"))
from mutation_kill_log import killed as log_kill  # noqa: E402


def mutate(source, edits):
    for scope, old, new in edits:
        start = source.index(scope)
        at = source.index(old, start)
        source = source[:at] + new + source[at + len(old):]
    return source


def generate(root, out):
    for name, (module, proofs, edits, _, _) in MUTANTS[root].items():
        source = (ROOTS[root] / module).read_text(encoding="utf-8")
        target = Path(out) / name / module
        target.parent.mkdir(parents=True)
        target.write_text(mutate(source, edits), encoding="utf-8")
        print(f"{name}:{module}:{proofs}")


def theorem_at(lines, number):
    for line in reversed(lines[:number]):
        found = re.match(r"(?:private )?theorem (\S+)", line)
        if found:
            return found.group(1)
    return None


def classify(name, status, log, proofs):
    root = next(r for r, t in MUTANTS.items() if name in t)
    _, _, _, required, allowed = MUTANTS[root][name]
    if status != "1":
        raise SystemExit(f"{name}: Lean exit {status}, want 1 (the proofs must reject the mutant)")
    lines = Path(proofs).read_text(encoding="utf-8").splitlines()
    text = Path(log).read_text(encoding="utf-8", errors="replace")
    # A timeout can point at the preceding doc comment and leave downstream
    # callers without a declaration. Neither error witnesses a semantic change.
    for line in text.splitlines():
        if re.search(r": error: .*?(?:timeout|unknown constant|maximum recursion depth|stack overflow)", line, re.I):
            raise SystemExit(f"{name}: inconclusive proof failure: {line}")
    stem = Path(proofs).name
    failed = {theorem_at(lines, int(m.group(1)))
              for m in re.finditer(rf"{re.escape(stem)}:(\d+):\d+: error", text)}
    if not failed:
        raise SystemExit(f"{name}: no located proof error:\n{text[-2000:]}")
    if not required <= failed or not failed <= required | allowed:
        raise SystemExit(f"{name}: failing theorems {sorted(map(str, failed))}, want {sorted(required)} "
                         f"(allowed {sorted(allowed)})")
    print(f"{name}: rejected by {sorted(failed)}")
    log_kill("tests/roadmap/callbacks/mutants.py", name, CHECKS[root])


def self_test():
    count = 0
    for root, table in MUTANTS.items():
        for name, (module, proofs, edits, required, allowed) in table.items():
            source = (ROOTS[root] / module).read_text(encoding="utf-8")
            assert mutate(source, edits) != source, name
            text = (ROOTS[root] / proofs).read_text(encoding="utf-8")
            for theorem in required | allowed:
                assert re.search(rf"^theorem {theorem}\b", text, re.M), (name, theorem)
            count += 1
    print(f"E02/A01/M04 mutant self-test: {count}")


def main(argv):
    if argv[1:] == ["--self-test"]:
        self_test()
    elif len(argv) == 4 and argv[1] == "generate":
        generate(argv[2], argv[3])
    elif len(argv) == 6 and argv[1] == "classify":
        classify(*argv[2:])
    else:
        raise SystemExit("usage: mutants.py --self-test | generate ROOT OUT | classify NAME STATUS LOG PROOFS")


if __name__ == "__main__":
    main(sys.argv)
