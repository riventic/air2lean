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

**Fix (2026-12-27).** The rewrite does not fold this pair: a whole-array load and its item stay as the AIR has
them. From 2026-12-24 it still folded the pair in a local whose address does not escape, where no other thread
can race. That fold had no certificate relation either. The function before the fold decodes every item, so it
stops (`.unspecified`) at an item that is undefined although nothing uses it, and the folded one returns
(`local_undef`, kernel-checked); and the two race records differ. None of `=`, `⊑` and `≼` admits that.

**What the unfolded load needs.** Loading an array with an undefined item is not a use of the item, so native
code returns where the decoded load stops: SHA-2's `round` reads `w[i - 16]` from a load of `w`, whose later
words are still undefined. The translation therefore carries such a load as its bytes and decodes the item
where it is read (`itemLoads`, `Air2Lean/UndefFlow.lean`), if every use of the load is an item read and the
address is a place in a local of which a byte may still be undefined. The load keeps the bounds, alignment
and race record of the whole array (`Zig.loadCopy`). `fsym` walks both forms
(`ZigLean/Sep/Mem/ArrVec.lean`, `ZigLean/Sep/Mem/ItemCopy.lean`).

**What still stops where native code does not** (never the other way round):

* `Sem` decodes every load whole, so a function that reads an item of a partly undefined array has no
  certificate (`observe.arrayItem`, `observe.itemOfItem` and their callers on 0.14.1 and 0.15.2).
* A load through a parameter or a loaded pointer is decoded: the function does not see which items the caller
  left undefined.
* A vector has no parts in `UndefFlow`, so the load of a vector with an undefined lane is decoded.

Zig 0.16.0 and later emit an item pointer and a `load`, and are not affected.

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
| `itemReads`, whole array (until 2026-12-27; now kept as the AIR has it) | `load` of an array, then `array_elem_val`, was one item read | race record, bounds, alignment and decoding of the other items | no certificate relation holds: finding 1 |
| `Emit`: a load of a partly undefined local of which only items are read (`UndefFlow`) | the load keeps the array's bytes, and an item is decoded where it is read | decoding of the items that nothing reads | it keeps the whole range's bounds, alignment and race record. An undefined item that is not used is legal natively |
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

For finding 1 `CanonRewrites.lean` has the rows `itemReads.whole.*` (a local, a local with the index's check
between, a parameter), and `mutations.py` the mutant `item-read-folds-whole-array`, which folds such a pair.
`tests/roadmap/undef-values` and `undef-operands` have the reads of a partly undefined array. For finding 2 the rows are
`*.item.align` and `*.stricter.align`, and the mutants `item-read-ptr-stricter-align`,
`item-read-slice-stricter-align` and `copy-slice-stricter-align`.
