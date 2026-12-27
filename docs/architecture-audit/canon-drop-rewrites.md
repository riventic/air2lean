# Canon's dropping rewrites against `Sem`: four boundaries

Class: SOUNDNESS of the certificate chain (V02), found while proving the preservation theorems
of the Canon rewrites that drop instructions (`Air2Lean/SemDrop.lean`). Status: finding 3 fixed
(the rewrite's condition); findings 2 and 4 are proved up to `≼`, and a rewrite bound up to `≼`
is reported on the `ub-refined-Canon` line (decision of 2026-12-17, option C; each finding has a
"State" paragraph); finding 1 is a limit of the statement, documented. Severity: latent (see "Reachability").

All four are kernel-checked in `tests/roadmap/air-semantics/CanonDrop.lean`, for every program
and call oracle (1 to 3 for every start memory, 4 on one memory). They are statements about the
formal AIR semantics `Sem` (`Air2Lean/Sem.lean`). None is a native miscompilation: the
translator's output for the canonical function is what the compiler's code does.

## 1. `dropDeadAllocPlaceholders`: no equality (the function before was stuck; closed 2026-12-26)

```
%0 = bitcast(*u8, @as(usize, 0))     ; Sema's placeholder of a comptime-resolved local
ret void
```

`Sem` had no value for an integer as a pointer operand, so `execFunc` of this function was stuck and
only a refinement that says nothing on the paths that run a placeholder held.

Closed (V02, 2026-12-26): the placeholder is an `undefined` pointer (`Sem.placeholder`,
`Zig.Ptr.isUndef`), so this function returns (`CanonDrop.placeholder_before`), and the drop is an
instance of `Drop.execFunc_drop_ub` with a function before that has a behaviour
(`CanonDrop.placeholder_ub`).

## 2. `dropDeadRuntimeLanePtrs`: not a refinement (the function before is `.illegal`)

```
%0 = arg(*@Vector(4, bool), 0)
%1 = arg(usize, 1)
%2 = ptr_elem_ptr(%0, %1)            ; runtime lane pointer, never read
ret void
```

With `%1 = 9`, `Sem` is `.illegal` at `%2`: `Sem.itemBase` checks the index against the vector's
count where the pointer is formed (`Sem.checkCount`), before it looks at the lane pointer's own
type. Without `%2` the function returns (`CanonDrop.lanePtr_not_refined`). A
proof about the canonical function therefore does not show that the function before the rewrite
is free of illegal behaviour in `Sem`.

What `Sem` does at `%2` for an index inside the count depends on that type's `host_size`, not
on its `vector_index` (correction, 2026-12-04; an earlier version of this note said that the
lane pointer type is outside the fragment, without the condition):

* as the compiler exports it (`host_size` is the vector length), the type is a bit-pointer, no
  `Func.plainPtr`, and `%2` is stuck (`CanonDrop.lanePtr_in_range`);
* a type entry marked `vector_index: "runtime"` with `host_size` 0 is a `Func.plainPtr` with a
  pointee layout, and `%2` has a value: the function returns
  (`CanonDrop.lanePtrPlain_ty`, `CanonDrop.lanePtrPlain_in_range`). `Func.plainPtr` reads
  `host_size`, `volatile` and `allowzero`, and not `Layout.isLanePtr`. No committed export has
  this shape (the 12 runtime lane pointer types under `tests/` all have a `host_size` of 2 to 5,
  their vector's length), and `Check.lean` rejects a lane pointer that is read, so this is a gap
  of `Sem`'s fragment test and not of a translation: `Sem` gave such a pointer the value of a
  byte pointer to item `i`.
  Closed (V01 vectors, 2026-12-14) where that value is wrong: `Sem.checkCount` is stuck after
  the bounds check for a vector whose lanes have no byte of their own (`Sem.byteLanes`: `bool`
  lanes, and integer or float lanes the LLVM backend packs into bits), so `%2` is now stuck for
  this function too (`CanonDrop.lanePtrPlain_noBytes`, `CanonDrop.lanePtrPlain_in_range`). For
  byte-sized or strided lanes item `i` is at byte `i * @sizeOf(T)` and the byte pointer is that
  lane's address. A function with a lane pointer type stays outside conformance
  (`Sem.kindReason`, "pointers to a lane of a vector").

Changed (V02, 2026-12-26): `Sem` gives a pointer to a lane the vector's address, with the index checked
(`Sem.lanePtrAt`), and `Func.plainPtr` excludes every `Layout.isLanePtr`. So `%2` has a value for an
index inside the count, whatever its `host_size` is (`CanonDrop.lanePtr_in_range`,
`CanonDrop.lanePtr_noPlain`); the points above describe `Sem` before that. An access through a pointer to
a comptime-known lane is one to that lane's place (V01, 2026-12-27; `Sem.place?`); one through a pointer to
a runtime lane is stuck, since its type does not name the lane.

A theorem about this rewrite must therefore not rest on the dropped instruction being stuck
after its check. The one below does not.

Options:

* state this rewrite as a refinement that also admits `.illegal` before (the usual
  undefined-behaviour refinement). It needs its own loop lemma (`.illegal` is not the bottom of
  `Zig.Result`'s order), and a theorem about the canonical function then says nothing about
  illegal behaviour of the function before;
* make the index check of an item pointer lazy in `Sem`, with the pointer poison of
  docs/research/V01-V02.md stage 1 (`Zig.ptrProject` total, illegal on use). An unread pointer
  then has no behaviour to lose, and the drop is an equality.

State: the first option is proved. `Drop.execFunc_drop_ub` (`Air2Lean/SemDrop.lean`) says
`execFunc f ≼ execFunc (R f)` for every function and every drop of pointer formations (an item
pointer, a field pointer, pointer arithmetic) that nothing after them names. Such a step is
silent in `Sem` whatever its result type is (`Sem.evalMem_silent`: stuck, illegal, or a value
with the memory unchanged), so the theorem covers both cases above. The native binding
`CanonCertificate.dropBound .ub` checks the obligation and fails closed (a later reader, a
reader in a nested body, an unread instruction that is no formation); on the function above the
obligation holds and the theorem is instantiated in the kernel (`CanonDrop.lanePtr_ub`). Decision (2026-12-17, option C): a
rewrite bound only up to `≼` leaves `trusted-Canon` for the `ub-refined-Canon` line, which every
claim of no illegal behaviour treats as trusted
([docs/air-semantics.md](../air-semantics.md#the-refinement-that-admits-illegal-behaviour-before)).
For this rewrite that takes the `host_size` 0 form only: as Zig exports the lane pointer (a
bit-pointer, no `Func.plainPtr`), `Sem` leaves its formation stuck inside the count, so the
function before is outside the fragment on every run that reaches it, `≼` is vacuous there, and
the binding does not count (`CanonCertificate.ubDropBound`; `CanonLines.lean`). The rewrite stays
trusted for it.

## 3. `itemReads`: a fold away from the pointer moves the index check (fixed)

```
%0 = arg(*[4]u8, 0)
%1 = arg(usize, 1)
%2 = arg(bool, 2)
%3 = ptr_elem_ptr(%0, %1)
cond_br(%2) { %5 = load(%3); ret %5 } else { ret 0 }
```

`Raw.itemReads` used to fold `%3` and its only reader `%5` into `%5 = ptr_elem_val(%0, %1)` at
the load. With `%1 = 9` and `%2 = false`, `Sem` is `.illegal` at `%3` before that fold and
returns `0` after it (`CanonDrop.itemReads_not_preserved`). The `ptr_elem_ptr`/`load` and
`slice_elem_ptr`/`load` patterns accepted a `load` anywhere after the pointer; only the
`load`/`array_elem_val` pattern required the second instruction directly after the first
(`nextNonDebug`).

By the same argument (not kernel-checked) the gap existed without a branch: a call between `%3`
and `%5` that panics or does not return ran before the check after the fold, and after it
before.

Fix: the two patterns now require `next[x.id]? == some u.id` too, so the check stays where it
was. `CanonDrop.lean`'s `main` checks that the rewrite leaves the function above alone. No
committed generated module changed: `scripts/gen-integrity.py check` passes for all 262 cases
with the condition in place, without a change to a golden or a `Gen.lean`.

## 4. `itemReads` on an adjacent pair: still no equality (the base may be out of its block)

```
%0 = arg(*[4]u8, 0)
%1 = arg(usize, 1)
%2 = ptr_elem_ptr(%0, %1)
%3 = load(%2)
ret %3
```

`Raw.itemReads` folds this to `%3 = ptr_elem_val(%0, %1)` (`main` checks it). Before the fold,
`%2` is `Zig.ptrProject`: illegal behaviour unless the base and the result are both inside the
base's block (`getelementptr inbounds`, MM-3). After it, `Sem` loads from the item's address
and forms no pointer from the base. With `%0` one byte before a live block and `%1 = 1`, the
function before the fold is `.illegal` and the function after it returns byte 0 of the block
(`CanonDrop.itemReads_adjacent_not_preserved`). So `itemReads` has no equality theorem over
today's `Sem`. A claim of no illegal behaviour still trusts the rewrite even where the
certificate reports it on `ub-refined-Canon`.

Two more differences are expected by reading the two arms of `Sem.evalMem`, and are not
kernel-checked: the load before the fold uses the alignment of the item pointer's type, the
load after it the smaller of the base pointer's alignment and the item's ABI alignment
(`Sem.itemLayout`); and a `ptr_elem_ptr` of a slice operand has a meaning in `Sem`, while a
`ptr_elem_val` of one is stuck.

Options: the refinement that admits `.illegal` before (as for 2); the lazy pointer check of
stage 1, with which the out-of-block base is illegal only when used, here by the load on both
sides; or a meaning of `ptr_elem_val` in `Sem` that forms the item pointer first
(`Zig.ptrProject`, then the load), which is a change of what SEM-06 trusts and of the generated
code it must agree with.

State: the first option is stated and its step is proved. `Sem.itemRead_ptr_ub` and
`Sem.itemRead_slice_ub` (`Air2Lean/SemItem.lean`) say, for every function, environment and
memory, that the pair before the fold is stuck, `.illegal`, or the item read after it (`≼`,
`Air2Lean/SemUb.lean`); the run above is the `.illegal` case. Both differences that the
paragraph before expects are the theorems' hypotheses, so they are now exact:

* the item pointer's alignment must be `min a al`, with `a` the base pointer's alignment and
  `al` the loaded type's ABI alignment (what `Sem.itemLayout` loads with after the fold);
* the base must be a pointer for `ptr_elem_val` and a slice for `slice_elem_val`
  (`f.plainSlice t = false` / `= true`).

The body simulation carries the step through a function: `Drop.execFunc_drop_ub`
(`Air2Lean/SemDrop.lean`) says `execFunc f ≼ execFunc (R f)` for every function and every fold
that meets the decidable obligation `Drop.dropOk .ub`, and the native binding
`CanonCertificate.dropBound .ub` checks that obligation, the theorems' hypotheses included, and
fails closed. For the function above and its slice form the obligation holds and the theorem is
instantiated in the kernel (`CanonDrop.adj_ub`, `CanonDrop.slice_ub`), and so it is for the
`allowzero` item pointer of a C pointer (`CanonDrop.cptr_ub`). Debug instructions between the
pointer and its `load` go first, on both sides (`Drop.execFunc_noDebug`,
`CanonDrop.spaced_ub`). Not covered, and rejected by the binding: the `load`/`array_elem_val`
pattern.

The details and what is still open (that shape) are in
[docs/air-semantics.md](../air-semantics.md#generic-drop-theorems-and-native-binding). Where the
binding holds, `itemReads` leaves `trusted-Canon` for the `ub-refined-Canon` line (decision of
2026-12-17, option C), which every claim of no illegal behaviour treats as trusted.

## Reachability

1 and 2: the compiler generates no code for either dropped instruction (Liveness marks it
unused), and both shapes come only from Sema. For 2, Sema's `vector_store_elem` after the lane
pointer has the same index, so a native run with an index past the count is illegal behaviour
anyway (checked in safe modes).

3: in safe modes Sema puts the bounds check before `ptr_elem_ptr`, so the panic comes first in
both functions. In `ReleaseFast` the function before the rewrite forms an out-of-bounds item
pointer that it may never read: illegal behaviour in the model, poison that is never used in
LLVM. A proof of the canonical function does not show its absence.

4: `Zig.ptrProject` never returns a pointer outside its block, so such a base reaches the pair
only as an argument or a loaded value. The generated code for
`ptr_elem_val` is what the canonical function means; the difference is only that the function
before the fold has more illegal behaviour in `Sem` than the canonical one.
