# Soundness: `@fieldParentPtr` to a union, `@memmove` and `@memcpy` of unequal lengths

Class: SOUNDNESS (the model gives a value for an input with illegal behaviour, against the rule of
[illegal-behavior.md](../illegal-behavior.md): "The model never returns a value for an input with
IB"). Found by lane v01-small2 (2026-12-17) while reviewing PR #1089 (`Sem` arms for the same
operations); confirmed, fixed (1, 2) and extended by a sibling sweep (3, rejected until the exporter records the length) by lane
sound-parent-memmove. Witnesses: `tests/roadmap/architecture-audit/parent-memmove/check.sh`
(kernel-checked, `decide +kernel`, on the 0.17.1 translations of the probes below; the emission
before the fix is the translation with the new check removed, the fixture's mutants).

| # | Finding | Versions | Status |
| --- | --- | --- | --- |
| 1 | `@fieldParentPtr` to an `auto` union (bare or tagged): no parent check | 0.14.1, 0.15.2, 0.16.0, 0.17.1 | **fixed** |
| 1b | `@fieldParentPtr` to a tuple | every version | **not a finding**: a tuple in memory is rejected by the checker |
| 2 | `@memmove` of two slices of unequal length (runtime safety off): no count check | 0.15.2, 0.16.0, 0.17.1 (0.14.1 has no `@memmove`) | **fixed** |
| 3 | `@memcpy`/`@memmove` with one comptime-known length (runtime safety off): the AIR holds no other length | every version (`@memmove` from 0.15.2) | **rejected** (interim, fail closed); precise fix proposed below |
| 4 | Slicing with a comptime-known length (runtime safety off): no end, sentinel or null check reaches the AIR | every version | **fixed** (lane sound-copylen, §4) |

**Fixed by** lane sound-copylen (2026-12-17, the precise fix of section 3): the patched Sema of
every version emits the copy length comparison with safety off as `if (!ok) unreachable`
(`unchecked_ib` `copy_len`), `Check.checkUncheckedIbFacts` rejects a copy in an export without
it, and `checkCopyLenFact` is deleted; the four probes are positive cases of `copylen.zig` and
`movelen.zig` (unequal lengths `.illegal`, equal ones and the legal `s[0..2]` copy).

None of them reaches a committed translation or proof: no committed AIR has a `field_parent_ptr`
to a union or tuple (the committed ones are `auto` structs in `examples/layout`, `extern` structs
in `null-pointers`, packed structs in the rejected probes), and the only committed `memmove`
(`examples/slices` `copyWithin`, every version from 0.15.2) is safe AIR whose
`copyLenMismatch` check comes first. `Proofs/Slices/Sep.lean`'s `copyWithin_spec` still holds; its
generated code now carries `Zig.checkCopyLen`, which the `fsym` rule `checkCopyLen_of` discharges
from that check. No statement of an existing theorem changed. Candidate 3's shape occurs in no
committed export without Sema's check (section 3).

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

Update, same day (batch AF): tuples in memory are modelled at every version (#1146), so a tuple
parent now reaches the emitter. `parentUnchecked` already covers it: the translation of
`tupleparent.zig` ends in `Zig.checkParent 16 8`, and `TupleCases.lean` (run by `check.sh` in
place of the negative test) requires `.illegal` around a lone field and a value inside a block
that holds the tuple.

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

## 3. One comptime-known length: the AIR loses the other (rejected, interim)

When exactly one of the two lengths is comptime-known, Sema (`zirMemcpy`, every version) casts the
other operand to an array pointer of that length (`upgradeToArrayPtr`:
`ptr_cast(slice_ptr(s))` to `*[N]T`). With runtime safety off no comparison is emitted, so both AIR
operands have the count `N`, and the operand's runtime length appears nowhere the copy can use.
`copyToArray(d: *[2]u8, s: []const u8)` with `s.len = 1` (and `copyFromArray`, `moveToArray`,
`moveFromArray`; `tests/roadmap/illegal-behavior/arraylen.zig`) is illegal behaviour; before this
PR the model copied two bytes (both AIR operands `*[2]u8`). Native (`copyparent_native.zig`,
`copyToArray`/`moveToArray` rows): returns.

Interim fix, fail closed (`Check.checkCopyLenFact`, ledger `copy-len-fact`): a copy operand that is
`slice_ptr(s)` cast to `*[N]T` needs Sema's safety check of `s.len == N` (`copyLenMismatch`,
`memcpyLenMismatch` in 0.14.1; `Inst.safetyCheck?`) earlier in the copy's own body, else the
function is rejected. With safety on the check is there and the model panics on unequal lengths
(`copyToArraySafe`, every version; `audit_copyToArraySafe_unequal`); with it off the four probes
are rejected (negative test in `illegal-behavior/check.sh`). This also rejects the legal
`s[0..N]` with safety off, which gives the same AIR: a conservative over-approximation. A scan of
every committed AIR export (2026-12-17) found the shape only in `pointer_width.copy4` (four
versions, three targets), each with Sema's check: the rule rejects no committed function.

Tracing the array pointer back to the slice is not a precise fix: `s[0..2]` of a longer `s` gives
the same AIR and is legal. The AIR must carry the fact. Precise fix (the mechanism of row 27, the
unchecked `for` length): the patched Sema emits the same comparison with safety off as
`if (!ok) unreachable` (`air2leanUncheckedIb`) and lists `copy_len` in `unchecked_ib`; the checker
then rejects a `memcpy` or `memmove` in an export without that fact, and the interim rule is
deleted. It changes `zig-patch/<version>/hook.patch` for all four versions, so every patched
compiler and every fixture export is re-pinned: a separate PR, sequenced by the coordinator.

## 4. Slicing with a comptime-known length: no end, sentinel or null check (fixed)

Found by lane sound-copylen (2026-12-17) while fixing 3: `s[0..2]` there is the same AIR as the
upgraded copy operand. Zig (langref, Slices; every supported version): slicing past the operand's
length, with a sentinel that is not there, or of a null C pointer is illegal behaviour. When the
result length is comptime-known, Sema (`analyzeSlice`, every version) makes the slicing a pointer
cast to `*[N]T` (`ptr_cast`/`bitcast` of `ptr_add(slice_ptr(s), a)`), with no `slice`
instruction, and adds the end check (`outOfBounds`), the sentinel check (`sentinelMismatch`) and
a C pointer's null check (`unwrapNull`) only with runtime safety on. With it off the AIR holds
none of them, and the model's slice-end check (`Zig.checkSliceEnd`, row 5) sits on the `slice`
instruction only. Counterexample (`tests/roadmap/illegal-behavior/slicelen.zig`):

```zig
pub fn readPrefix(s: []const u8) u8 {
    @setRuntimeSafety(false);
    const a: *const [2]u8 = s[0..2];
    return a[1];
}
```

`readPrefix(s)` with `s.len = 1`, inside a 4-byte block, is illegal behaviour. The 0.17.1 AIR
(patched compiler before this fix) is `slice_ptr, ptr_add 0, ptr_cast *const [2]u8,
ptr_elem_ptr 1, load`; the model reads the block's second byte and returns it
(`tests/roadmap/architecture-audit/parent-memmove/SliceWitness.lean`, `auditFixed := false`: the
translation with the new check removed). Native (stock, any
mode with the function's safety off): returns the byte. The same holds for `s[a..][0..N]`, for an
array operand at a runtime start (`a[i..][0..2]`), for `p[0..N :s]` (sentinel) and `c[0..N]` of a
`[*c]T` (null). Reach: every fixture or golden with a comptime-length slicing in a function with
runtime safety off; the safe builds (`-OReleaseSafe` and Debug without `@setRuntimeSafety(false)`)
carry Sema's own checks.

Fix (the mechanism of 3): the patched Sema emits the three checks with safety off as
`if (!ok) unreachable` and lists `slice_end`, `slice_sentinel` and `slice_nonnull` in
`unchecked_ib`; `Check.checkUncheckedIbFacts` rejects a pointer cast to an array pointer in an
export without them. `slicelen.zig` (every version) and its cases: past the end, a wrong sentinel
and a null C pointer are `.illegal`, legal slicings read the item; one mutant per fact
(`slice-{end,sentinel,nonnull}-fact-unchecked`) drops that check and fails the cases.

## Sibling sweep

The checks of the same kind (an unchecked-IB fact the model must check itself), each for every
member of its family:

| Family | Member | Status |
| --- | --- | --- |
| parent check (`Zig.checkParent`) | `auto` struct | checked (before) |
| | `auto` union, bare or tagged | was missing: fixed (1) |
| | tuple | rejected by the checker (1b) |
| | `extern` struct or union, packed union | defined layout: arithmetic, no check needed |
| | packed struct | rejected by the checker |
| copy count | `@memcpy`, two runtime lengths | checked (`Zig.memcpy`, row 25) |
| | `@memmove`, two runtime lengths | was missing: fixed (2) |
| | `@memcpy`/`@memmove`, one comptime-known length | was missing: rejected (3) |
| | many-item destination or source | one length only: nothing to compare |
| | `@memset` | one operand: nothing to compare |
| copy overlap | `@memcpy` | checked (`Zig.memcpy`) |
| | `@memmove` | overlap allowed |
| item index (`checkIndex`) | slice, array pointer, vector pointer | checked |
| | many-item and C pointers | no length in the type: none |
| slice end | `slice_ptr` or cast base | checked |
| | comptime-known length (cast to `*[N]T`) | was missing: fixed (4, `slice_end`) |
| sentinel | 8-bit sentinel | checked; other sentinels rejected |
| | comptime-known length (cast to `*[N:s]T`) | was missing: fixed (4, `slice_sentinel`) |
| null of a sliced C pointer | comptime-known length | was missing: fixed (4, `slice_nonnull`) |
| alignment (`checkAlign`) | every pointer cast | checked (2026-11-26) |
| null (`ptrNonnull`) | ordinary pointer from a C/allowzero one | checked |

`Sem` (the interpreter) passes a `slice_ptr` source with no count (`sn = none`), so its copy arm
checks no count where the emitter does: `Sem` is more permissive than the model there, an
interpreter gap and not a soundness gap of the model.
