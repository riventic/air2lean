# Soundness finding: a non-nullable pointer decoded from integer bytes (MM-11)

Class: SOUNDNESS (the model gives a definite value where native code gives another). Status:
open; the fix changes the core memory encoding `Enc Ptr` (`ZigLean/Mem/Enc.lean`), so it is
reported, not implemented, by the lane that found it (`claude/l07-bitcasts`, L07 Phase 1).
Severity: reachable from real compiler output of every supported version in a safe build.

## Finding

MM-11 ([memory-model.md](memory-model.md#mm-11-pointer-bytes-vs-integer-bytes)) made integer
bytes read as a pointer give "the pointer to that address without a block": `Enc Ptr`'s decode
of eight `.int` bytes is `⟨none, n⟩` for every `n`. That pointer is a value: `@intFromPtr` gives
`n` (`ptrAddr` of a blockless pointer is its offset), `==` compares `n`; only an access through
it is `.illegal`.

A Zig pointer type without `allowzero` (`*T`, `[*]T`, a slice's pointer) cannot hold address 0,
and a pointer with a pointee alignment `A` cannot hold an address that is not a multiple of `A`.
Making one is illegal behaviour: `@ptrFromInt` checks both (`castToNull`,
`incorrectAlignment`), and the model's `@ptrFromInt` says `.illegal` for both
(`Zig.checkAddr align nonNull`, [generated-code.md](../generated-code.md)). The LLVM backend
relies on both: a `*T` parameter is `nonnull` and `align A`, so LLVM folds `@intFromPtr(p) == 0`
to `false` and `@intFromPtr(p) & (A - 1)` to `0`. Loading such a pointer from integer bytes
skips both checks in the model, which then gives a definite value where the native program
gives another.

## Counterexample (null)

```zig
noinline fn isZero(p: *u8) bool {
    return @intFromPtr(p) == 0;
}
pub export fn probe(x: *const usize) bool {
    const pp: *const *u8 = @ptrCast(x);
    return isZero(pp.*);
}
```

Translation (patched Zig 0.16.0, `-OReleaseSafe`, `--profile abi64-le-v1`; 0.17.1's export
gives the same body):

```lean
def isZero (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  ... let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
      let i3 ← pure (i1 == (0 : BitVec 64)) ...
def probe (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  ... let i2 ← Zig.load (Zig.Ptr) 8 i1
      let i3 ← Zig.callM (isZero i2) ...
```

Kernel-checked on that translation, with `x = 0` in block 0:

```lean
def cxMem : Zig.Mem := Zig.Mem.ofGlobals .fresh [(Array.replicate 8 (.int 0), 8, .global)]
def cxOutcome : Option (Except Zig.Error Bool) :=
  (((NN.probe ⟨some 0, 0⟩).run cxMem).run).map fun r => r.map (·.1)
theorem cx_probe_true : cxOutcome = some (.ok true) := by decide +kernel
```

Native, stock compilers, aarch64-macos (`-target aarch64-macos.15.0`), `main` calls `probe(&x)`
with `var x: usize = 0`:

| Version | Debug | ReleaseSafe | ReleaseFast |
| --- | --- | --- | --- |
| 0.14.1 | `true` | `false` | `false` |
| 0.15.2 | `true` | `false` | `false` |
| 0.16.0 | `true` | `false` | `false` |
| 0.17.1 | `true` | `false` | `false` |

So a proof of `probe(&0) = true` on the ReleaseSafe translation is accepted and false natively.
The program has illegal behaviour (a `*u8` with address 0); the model must say `.illegal` there,
not a value.

## Counterexample (alignment)

```zig
noinline fn low(p: *u32) usize {
    return @intFromPtr(p) & 3;
}
pub export fn probeAlign(x: *const usize) usize {
    const pp: *const *u32 = @ptrCast(x);
    return low(pp.*);
}
```

With `x = 0x1001` the model gives `1` (`⟨none, 0x1001⟩`, its address `& 3`); stock 0.16.0 gives
`1` in Debug and `0` in ReleaseSafe on aarch64-macos (the model's value was read from the
definitions, the translation has the same shape as `probe`'s).

## Reachability

- Any program that reads a pointer from memory whose bytes were written as integers: a type pun
  through `@ptrCast` (above), a pointer field of an `extern` union written through another field,
  a byte copy (`@memcpy` from `[8]u8`) into a pointer, a pointer read from an `mmap`ed or
  `read` buffer. Every version, every build mode; the native results differ in the optimizing
  modes.
- Not affected: `@ptrFromInt` (checked, `.illegal`), C/allowzero pointers (`Zig.nullablePtrEnc`,
  address 0 is a value), `?*T` (`Enc (Option Ptr)`: eight zero bytes are `none`), a pointer that
  round-trips through its own bytes (`ptrFrag`).
- A representation `@bitCast` with a pointer in it is rejected today (`reprBitSize`), so L07's
  casts do not reach it; a future pointer-bearing cast must use the corrected decode.

## Proposed fix (maintainer decision: core memory encoding)

One rule for every non-nullable pointer read from integer bytes, the same as `@ptrFromInt`'s:
address 0 or an address that is not a multiple of the pointee's alignment is `.illegal`; any
other address goes through `ptrFromAddr` (the TODO MM-11 left in `ZigLean/Mem/Enc.lean`), so a
`liveBlock` policy recovers the provenance as `@ptrFromInt` does. The alignment is a property of
the pointer type, not of `Zig.Ptr`, so the translator binds the storage dictionary of each
non-nullable pointer type with its alignment (as it binds `Zig.nullablePtrEnc` for C/allowzero
pointers, `emitStorageEnc`), and the default `Enc Ptr` decode of integer bytes keeps only the
null rule (alignment 1). Regression: the two programs above, kernel-checked to `.illegal`, and
`tests/roadmap/memory-hardening/Bytes.lean`'s guards, whose nonzero aligned address is unchanged.

## Status: fixed (address rule), provenance recovery not adopted

The coordinator split the proposal. The address rule needs no maintainer decision (it only turns
a definite wrong value into `.illegal`) and is fixed on `claude/ptr-decode`; resolving a nonzero
aligned address through `ptrFromAddr` would make accesses legal that are `.illegal` today, an
extension of MM-11's exposure rule, and is not part of the fix.

- One rule, `Zig.addrIllegal align nonNull n` (`ZigLean/Mem/Enc.lean`): `Zig.checkAddr`
  (`@ptrFromInt`) and `Zig.ptrOfIntBytes` (integer bytes read as a pointer) both use it.
- The default `Enc Ptr`, `Enc (Option Ptr)`, `Enc Slice` and the 32-bit `Zig.ptrEnc .w32` are the
  storage of a pointer type of alignment 1 and carry the null rule. The alignment is the pointer
  type's, so the translator binds, for each pointer, `?*T` or `?[]T` type of a larger alignment,
  its storage dictionary (`ptrStorageEnc` in `Air2Lean/Emit.lean`, the path of
  `Zig.nullablePtrEnc`): `Zig.ptrEncAligned A`, `optPtrEncAligned`, `sliceEncAligned`,
  `optSliceEncAligned`, `nullablePtrEncAligned`, `nullableSliceEncAligned`, `Zig.ptrEnc .w32 A`
  etc. The load site alone does not know enough: a pointer inside a struct, array, union, error
  union or optional decodes through its aggregate's dictionary, which `emitEnc` builds per field
  from the same function. Atomic pointer ops (`atomicLoadPtrC`, `…Unordered…`, store, xchg,
  cmpxchg) bind it too. C/allowzero pointers keep address 0 as a value and `?*T` as `none`; their
  misaligned addresses are `.illegal`, as `@ptrFromInt` already says for them. A pointer read
  back from its own bytes is unchanged: every dictionary is lawful (`ptrEncAligned_lawful`, …,
  `ptrEnc_roundtrip_align`).
- Regression `tests/roadmap/pointer-bytes`: both counterexamples kernel-checked to `.illegal`
  (`Kernel.lean`) on the ReleaseSafe x86_64-linux translations of 0.17.1, 0.16.0, 0.15.2 and
  0.14.1, with the nonzero aligned address unchanged; model runs of the family (`*u8`, `*u32`,
  `[*]u64`, `[*:0]u16`, a slice's pointer, a function pointer, a struct field, an array item,
  `?*u32`, an `extern union` field, `@memcpy` from bytes, `@atomicLoad`, `*allowzero u32`,
  `[*c]u32`, a stored and loaded pointer) on those four versions and on wasm32 (0.17.1, 0.16.0);
  native controls (Debug `true`/`1`, ReleaseSafe and ReleaseFast `false`/`0`) with stock 0.15.2,
  0.16.0, 0.17.1 on aarch64-macos and 0.14.1–0.17.1 on x86_64-linux; two designated mutants
  (`decode-skips-null-rule`, `decode-skips-alignment-rule`).
- Not covered: the AIR interpreter `Air2Lean/Sem.lean` reads a plain pointer with the default
  `Enc Ptr` (`encVia (inferInstance : Zig.Enc Zig.Ptr)`, `loadAs`), so it has the null rule but
  not the alignment rule: `probeAlign` at `0x1001` is `1` there and `.illegal` in the generated
  code. Reported to the owners of `Sem.lean`, not changed here.
