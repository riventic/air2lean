# Reads and writes that the translator narrows, drops, merges or moves

Class: SOUNDNESS of a trusted Canon rewrite (V02). Found by lane V02 (PR #1410) while proving the
relation of `itemReads` for concurrent functions. Status: findings 1 and 2 fixed.

## 1. A whole-array load became the read of one item (fixed)

Zig 0.14.1 and 0.15.2 lower some `p.*[i]` as a `load` of the whole array, then `array_elem_val`.
`Raw.itemReads` folded that pair into one `ptr_elem_val`, whatever `p` was.

```
%0 = arg(*[4]u8)
%1 = load(%0)                  // reads items 0 to 3
%2 = array_elem_val(%1, 0)
ret(%2)
```

Another thread writes item 1 without synchronisation. The AIR reads item 1, so this is a data race and
`Sem` is `.illegal`. After the fold the function reads item 0 only and returns. The items that are not
read also leave the race record, so a later write by the other thread was not a race either. Proofs over
the generated code depend on this rewrite, and no certificate claims it (`trusted-Canon`).
Kernel-checked: `whole_race` in
[`CanonItemReads.lean`](../../tests/roadmap/air-semantics/CanonItemReads.lean); PR #1410 has the later
race and the concurrent function.

**Fix.** The pair is folded only if the loaded address is a whole object in a local that no other thread
can reach (`Raw.localPlaces`):

* The local is an `alloc` whose address does not escape (`Raw.unsharedAllocs`). Every address formed
  from it (field and item pointers, pointer arithmetic, casts) is followed. An address may be the pointer
  of a plain load or store, the base of another address, or named by a debug instruction. Every other
  use is an escape, also of a tag the predicate does not know.
* The base is the `alloc`, or a field or item pointer into such an object, and the loaded type is its
  pointee. A cast or pointer arithmetic can point past the object: a `load` of `[8]u8` through a cast of
  a `*[4]u8` is out of bounds, and the read of its item 0 is not. A bit-pointer is no item address, and
  a volatile load is a device effect of every item.

Every other whole-array load stays, and the model reads the whole array.

**What the remaining fold changes.** The load is in bounds, aligned and in no data race, so it can fail
only where an item has no value. The model decodes every item of a loaded array: an item that is
undefined, or has a byte of a pointer where its type has none, ends the run (`.unspecified` or
`.illegal`). After the fold only the item that is read is decoded. Native code has no illegal behaviour
there (loading an array with an undefined item is not a use of the item), so the fold drops a stop that
only the model has (`local_undef`).

**The item may be read later than the array.** Before `array_elem_val`, Zig 0.14.1 and 0.15.2 check
the index: the `load` of the array, then a comparison and a branch, then the item (`w[i - 16]` in
SHA-2's `round`, `layout.wordByte`). `Raw.itemReads` folds that pair too, since 2026-12-25, if:

* the two instructions are in one body, and the `array_elem_val` is the only reader of the `load`;
* the loaded address is a whole object in an unshared local, as above;
* each instruction between them is `Raw.readPassable`: debug information, a safety check, an operation
  that changes no memory (`sinkPassTags`, `valueTags`), a plain read that is not volatile, or a block or
  branch of only such instructions. These are allow-lists. A store, a call, an atomic operation,
  assembly, a `memset` or `memcpy`, a loop, an `alloc` and a tag that the predicate does not know stop
  the fold.

The item is read at the place of the `array_elem_val`, not of the `load`: only there is the index known,
and only there has its check passed. An item read at the place of the `load` would be out of bounds for
an index that the check rejects with a panic. The later place is sound because nothing between the two
changes a byte of a block (`evalMem_keeps`, kernel-checked for the operations of the allow-lists), the
local lives until the function returns, and no other thread has its address. What the fold drops is still
only the stop at an item without a value, now also on a path where the check fails: the function before
stopped at the `load`, and the function after panics, as the native code does (`checked_undef`,
`check_fails`). If the item that is read has no value, the function after stops at the item. With a store
or a call between the two, the item read would see the new bytes (`write_between`, `call_between`).

**What the unfolded load costs.** Through a pointer the model now stops at such an item too, where native
code does not: `var buf: [64]u8 = undefined; const n = fill(&buf); return buf[0];` on 0.14.1 and 0.15.2
needs all 64 items defined. This is an over-approximation (it never accepts more). Zig 0.16.0 and later
emit an item pointer and a `load`, and are not affected.

## 2. An item read forgot the item pointer's own alignment (fixed)

```
%0 = arg(*align(4) [4]u8)
%1 = ptr_elem_ptr(%0, 0)       // *align(4) u8
%2 = load(%1)                  // aligned to 4
ret(%2)
```

`Raw.itemReads` folded `%1` and `%2` into `ptr_elem_val(%0, 0)`, which loads at the smaller of the base's
alignment and the item type's, here 1. At an address that is not aligned to 4 the function before is
`.illegal` and the one after returns (`aligned_item`, kernel-checked). Such an address reaches the pair
only as a parameter or a loaded pointer, because every cast in the function checks the alignment. A
theorem about the generated function could therefore miss that its caller must pass an aligned pointer.
In the tracked AIR four functions have such a pair: `layout.lowByte`, `big_endian.unionHalf`,
`vectors.boolFlip` and `spoof.mapped`, on 0.16.0 or 0.17.1.

**Fix.** An item pointer is folded only if its alignment is the one the item read loads with
(`itemPtrAligned`, `Air2Lean/Air/Op.lean`). The certificate had this condition already
(`Drop.foldOk`), and both now use the one definition. It asks for equality: at a smaller alignment of
the item pointer the item read would check more than the AIR. The condition is on three folds:

* `itemReads`, `ptr_elem_ptr` then `load`;
* `itemReads`, `slice_elem_ptr` then `load`;
* `forwardReadOnlyCopies`, a `slice_elem_ptr` chain. This rewrite runs first and folds most slice
  reads, so a condition in `itemReads` alone would miss them. A field pointer in the chain has an
  alignment that follows from its item pointer's. Since 2026-12-27 this rewrite folds no slice item.

Such a pair stays an item pointer and a `load`, with the item pointer's alignment.

## Every rewrite that touches a read or write

"Lost" is what the function after the step no longer does. The race record, bounds, alignment and
decoding are the four things a narrower read can lose.

| Step | What it does | Lost | Sound because, or counterexample |
|---|---|---|---|
| `itemReads`, whole array | `load` of an array, then `array_elem_val`, is one item read, at the place of the `array_elem_val` | race record, bounds, alignment and decoding of the other items | only for a whole object in a local that no other thread can reach, and only past instructions that change no memory: finding 1 |
| `itemReads`, item pointer | `ptr_elem_ptr` or `slice_elem_ptr`, then `load`, is one item read | nothing of the read: same bytes, same alignment (finding 2). The item pointer's own check that the base is inside its block | known ([canon-drop-rewrites.md](canon-drop-rewrites.md), 4). The index check stays, in place |
| `forwardReadOnlyCopies`, the copy | drops the `alloc`, its one store and the loads of a read-only copy | a write and reads of a block that only this function has | every use of the address is a load, a constant projection or debug information, so no other thread has it. The value is an SSA value. A stricter cast is refused ([canon-copy-cast](2026-12-24-canon-copy-cast.md)) |
| `forwardReadOnlyCopies`, `slice_elem_ptr` chain (until 2026-12-27; now kept as the AIR has it) | `&s[i]`, field pointers, `load` is `slice_elem_val`, then `struct_field_val` | nothing: it reads the whole item where the AIR reads a field | widening. The model can stop at a race or an undefined byte in another field where the AIR does not: an over-approximation. The chain is adjacent, so no write or call is passed. The item pointer's alignment is the item read's (finding 2) |
| `dropTrueChecks` | drops a comparison and its check | no memory access: a pointer comparison reads block addresses, which are not in the race record | both comparisons read one memory ([canon-true-checks.md](canon-true-checks.md)) |
| `sinkPastChecks` | moves a pointer formation past safety checks | no access moves: a formation reads and writes nothing, and a `load` is no formation | a formation that is `.illegal` comes after a check that panics ([canon-sink-rewrite.md](canon-sink-rewrite.md)) |
| `dropDeadAllocPlaceholders`, `dropDeadRuntimeLanePtrs` | drop pointer formations that nothing reads | no access. The lane pointer's index check | known ([canon-drop-rewrites.md](canon-drop-rewrites.md), 1 and 2) |
| `errTraces` | makes the error trace a parameter and a constant local, `save_err_return_trace_index` a field `load` | nothing: it adds the load that native code does | the load is through the trace's pointer, in place |
| `laneElemPtrs`, `versionTags`, `boolOps`, `argRanks`, `renumber` | rename and renumber | nothing | no access changes |
| `Emit`: `Locals` places | loads and stores of an `alloc` that is no memory block are field reads and writes | the race record of the local | `usesEscapingAllocs`: no use passes the address on |
| `Emit`: byte locals (`computeRawInsts`) | a whole copy of a byte local keeps its bytes; a field of it decodes only the field; a load that nothing reads is dropped | decoding of the other fields | a byte local is no memory block, and the size is static. An undefined field that is not used is legal natively |
| `Emit`: a memory `load` that nothing reads | `Zig.loadDiscardBytes` | decoding only | it keeps the whole range's bounds, alignment and race record; a bit-pointer reads its host |
| `Emit`: a dead store of `undefined` (`deadUndefStores`) | a filler value in a `Locals` field | nothing that a read can see | the next use writes the whole local |
| `Emit`: `[]const T` of a function without memory | the caller reads every item before the call | nothing: it reads more, and earlier | the callee has no sync operation, so no other thread's step lies between; a later write still meets the recorded reads |
| `Emit`: the sentinel of a slicing (`sentinelCheckedSlices`) | no read of its own where Sema's check reads the sentinel | nothing | Sema's check reads that item in the same place |
| `Emit`: optional and error union pointers | read the flag byte or the error code only | nothing | the AIR operation tests only that part |

The Canon steps are in `Air2Lean/Air/Canon.lean`; the `Emit` steps are in `Air2Lean/Emit.lean` and
`Air2Lean/Memory.lean`. This table is a reading of the code, not a proof. What is kernel-checked is
named in the row or in the linked report.

## Tests

`CanonRewrites.lean` has a raw function on each side of every condition (`itemReads.local*`,
`itemReads.other.*`, `itemReads.escape.*`, `itemReads.cast.base`, `itemReads.bit.pointer`,
`itemReads.volatile`, `itemReads.past.*`, `itemReads.barriers`, `itemReads.device.read.between`,
`itemReads.second.use`, `itemReads.item.in.*`), and
`mutations.py` a mutant that removes each condition (`item-read-*`). For finding 2 the rows are
`*.item.align` and `*.stricter.align`, and the mutants `item-read-ptr-stricter-align`,
`item-read-slice-stricter-align` and `copy-slice-stricter-align`.
