# Soundness: `@fieldParentPtr` to a union, `@memmove` and `@memcpy` of unequal lengths

Class: SOUNDNESS (the model gives a value for an input with illegal behaviour, against the rule of
[illegal-behavior.md](../illegal-behavior.md): "The model never returns a value for an input with
IB"). Found by lane v01-small2 (2026-12-17) while reviewing PR #1089 (`Sem` arms for the same
operations); confirmed, fixed (1, 2) and extended by a sibling sweep (3, open) by lane
sound-parent-memmove. Witnesses: `tests/roadmap/architecture-audit/parent-memmove/check.sh`
(kernel-checked, `decide +kernel`, on the 0.17.1 translations of the probes below; the emission
before the fix is the translation with the new check removed, the fixture's mutants).

| # | Finding | Versions | Status |
| --- | --- | --- | --- |
| 1 | `@fieldParentPtr` to an `auto` union (bare or tagged): no parent check | 0.14.1, 0.15.2, 0.16.0, 0.17.1 | **fixed** |
| 1b | `@fieldParentPtr` to a tuple | every version | **not a finding**: a tuple in memory is rejected by the checker |
| 2 | `@memmove` of two slices of unequal length (runtime safety off): no count check | 0.15.2, 0.16.0, 0.17.1 (0.14.1 has no `@memmove`) | **fixed** |
| 3 | `@memcpy`/`@memmove` with one comptime-known length (runtime safety off): the AIR holds no other length | every version (`@memmove` from 0.15.2) | **open**, fix proposed below |

None of them reaches a committed translation or proof: no committed AIR has a `field_parent_ptr`
to a union or tuple (the committed ones are `auto` structs in `examples/layout`, `extern` structs
in `null-pointers`, packed structs in the rejected probes), and the only committed `memmove`
(`examples/slices` `copyWithin`, every version from 0.15.2) is safe AIR whose
`copyLenMismatch` check comes first. `Proofs/Slices/Sep.lean`'s `copyWithin_spec` still holds; its
generated code now carries `Zig.checkCopyLen`, which the `fsym` rule `checkCopyLen_of` discharges
from that check.

## 1. `@fieldParentPtr` to an `auto` union (a tuple: rejected)

Zig (langref `@fieldParentPtr`, every supported version; 0.14.1 says "struct", Sema accepts a
union there too): if the field pointer does not point to that field of an instance of the result
type, and the result type has an ill-defined layout, the behaviour is unchecked illegal
behaviour. Sema (`zirFieldParentPtr`, 0.14.1 to 0.17.1) accepts a pointer to a struct or a union of
any layout and to a tuple (field `"1"`), and emits `field_parent_ptr` with no check of its own (only
an `@alignCast`'s). An ill-defined layout is an `auto` struct, an `auto` union (bare: with its
hidden safety tag in a safe build; tagged) and a tuple; an `extern` struct or union and a packed
union have a defined one, and a packed struct is rejected by the checker
(`CheckCtx.checkPackedLayout`).

Before the fix, `Emit.lean`'s `field_parent_ptr` arm emitted `Zig.checkParent` for `auto`
structs only. Counterexample (`tests/roadmap/illegal-behavior/parents.zig`, a lone `u64`):

```zig
pub const U = union { a: u32, b: u64 };
pub fn bareParent(p: *u64) *U { return @fieldParentPtr("b", p); }
```

`bareParent(&y)` with `y` a lone `u64` is illegal behaviour (16-byte `U`, no `U` around `y`); the
model returned `p` (`audit_bareParent_lone` with `auditFixed := false`: `some (.ok ())`). The same
for `union(enum)` (`audit_taggedParent_lone`). Native (stock 0.17.1, x86_64-linux, Debug and
ReleaseSafe, `copyparent_native.zig`): every call returns a pointer, no safety check fires.

A tuple parent (`struct { u32, u64 }`, `tupleparent.zig`) does not reach the emitter: the
checker rejects a tuple in memory outside a Zig ≤0.16 representation `@bitCast`
(`Check.modelLayout`, "a tuple in memory"), and `tests/roadmap/illegal-behavior/check.sh` keeps
that rejection as a negative test. Not a finding.

Fix: one predicate, `parentUnchecked` (`Air2Lean/Air/Op.lean`: `auto` struct, `auto` union,
tuple, so a later tuple layout is covered too), decides the check in the emitter and in
`Sem.parentCheck?`. The model is now `.illegal` (`auditFixed := true`), and still the pointer
inside a block that holds the parent (`ParentCases.lean`, every version). `Sem` stays stuck on
union parents (`Func.fieldOffset?` has struct offsets only), so it does not contradict the model.

## 2. `@memmove` of two slices of unequal length

Zig (langref `@memmove`, 0.15.2 to 0.17.1): "if two lengths are provided, they must be equal".
Sema (`zirMemcpy`) compares them only with runtime safety (`copyLenMismatch`); with it off
(`@setRuntimeSafety(false)`) the AIR is `memmove(d, slice_ptr(s))`, and the mismatch is unchecked
illegal behaviour. Row 25 had fixed this for `@memcpy` (`Zig.memcpy` takes the source's count),
not for `@memmove`.

Counterexample (`movelen.zig`): `moveSlices(d, s)` with `d = p[2..4]`, `s = p[0..1]` of a 4-byte
block: the model copied two bytes (`audit_moveSlices_unequal`, `auditFixed := false`). Native:
returns (the `moveSlices` row), while the same call with safety on panics "source and destination
arguments have non-equal lengths".

Fix: when the source's count is another term than the destination's, the emitter writes
`Zig.checkCopyLen n m` before `Zig.memmove` (`ZigLean/Mem/Basic.lean`, any `usize` width; `.illegal`
on unequal counts), and `Sem`'s copy arm does the same. With safety on Sema's check panics first.
A 32-bit translation that needs the check is refused (`width64Names`, as `Zig.memcpy`).

## 3. One comptime-known length: the AIR loses the other (open)

When exactly one of the two lengths is comptime-known, Sema (`zirMemcpy`, every version) casts the
other operand to an array pointer of that length (`upgradeToArrayPtr`:
`ptr_cast(slice_ptr(s))` to `*[N]T`). With runtime safety off no comparison is emitted, so both AIR
operands have the count `N`, and the operand's runtime length appears nowhere the copy can use.
`copyToArray(d: *[2]u8, s: []const u8)` with `s.len = 1` (and `copyFromArray`, `moveToArray`,
`moveFromArray`) is illegal behaviour; the model copies two bytes
(`audit_copyToArray_unequal_open`, `audit_moveToArray_unequal_open`, …). Native: returns.

Tracing the array pointer back to the slice is not a fix: `s[0..2]` of a longer `s` gives the same
AIR (`slice_ptr`, a cast to `*[2]T`) and is legal, so the model would be `.illegal` on common legal
code. The AIR must carry the fact. Proposed fix (the mechanism of row 27, the unchecked `for`
length): the patched Sema emits the same comparison with safety off as `if (!ok) unreachable`
(`air2leanUncheckedIb`) and lists `copy_len` in `unchecked_ib`; the checker rejects a function with
a `memcpy` or `memmove` in an export without that fact. It changes `zig-patch/<version>/hook.patch`
for all four versions, so every patched compiler and every fixture export is re-pinned: a separate
PR, sequenced by the coordinator after batch AE.
