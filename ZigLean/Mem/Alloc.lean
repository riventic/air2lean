import ZigLean.Mem.Enc

/-!
# Heap blocks and the allocation failure decision

The steps of the C heap (`ZigLean/Os/Malloc.lean`, OSM-02) and the environment's decision whether
an allocation fails, which `malloc` and the OS page mappings (`ZigLean/Os/Mmap.lean`, OSM-01)
share. `std.mem.Allocator` has no model: its functions and every allocator behind its vtable are
translated Zig code, whose contract is `FAllocSpec` (`docs/allocator-model.md`).

* Each allocation gets a new heap block (a new block id; its address is the placement's,
  `Mem.place`, possibly a freed block's address, `docs/address-placement.md`). Allocation
  number `Mem.failAt` (from 0), every
  index in `Mem.allocPolicy.failures`, requests above `Mem.allocPolicy.maxBytes`, requests the
  oracle `Mem.allocPolicy.fails` rejects and requests beyond `Mem.allocPolicy.budget` fail.
  The default has no failures and no fixed cap; the differential harness selects its 1 MiB
  cap explicitly (`AllocPolicy.harness`). Policies are explicit environment parameters; they
  do not guarantee native allocation success.
* A free of a pointer that is not the start of a live heap block, or with a length other than
  the length of the block, throws `.illegal` (a double free, a use after free).

`rawAlloc` and `rawFree` below are heap steps, not Zig's vtable calls
`std.mem.Allocator.rawAlloc` and `rawFree`.

The heap's state (`nextAddr`, `allocs`, the policy) has no race footprint: in concurrent code
(`Zig.Sched.run`) the C heap and the page mapping, which shares that state, are assumed thread-safe
(premise ALC-10, `docs/premises.md`).
Which call comes first still changes the results (addresses, failures), so a concurrent
function runs each call through `ConcM.shared` (`Zig.callSharedC`): a stop, then the step.
-/

namespace Zig

/-- The bytes a block holds as an allocation: a heap block's bytes, an OS mapping's live bytes
(from `lo` on, `BlockKind.mapped`). Stack frames and globals are no allocation of an allocator,
so a budget does not count them. -/
def Block.heldBytes (blk : Block) : Nat :=
  match blk.kind with
  | .heap => blk.bytes.size
  | .mapped lo => blk.bytes.size - lo
  | .stack | .global | .constGlobal | .errno _ => 0

/-- The bytes of the live allocations: heap blocks (libc's `malloc`) and OS mappings
(`Block.heldBytes`), so a budget bounds the sum of both (M03). -/
def Mem.liveAllocBytes (m : Mem) : Nat :=
  m.blocks.foldl (fun acc blk => if blk.live then acc + blk.heldBytes else acc) 0

/-- The general decision for a request of `n` bytes at attempt `m.allocs`: the oracle fails
it, or the live allocations would exceed the budget. They are only summed under a budget. -/
def Mem.oracleDenies (m : Mem) (n : Nat) : Bool :=
  m.allocPolicy.fails m.allocs n ||
    match m.allocPolicy.budget with
    | none => false
    | some b => decide (b < m.liveAllocBytes + n)

/-- `rawAlloc` of `n > 0` bytes: allocation number `Mem.allocs`. `none`: the allocation fails,
by the failure policy or because the address space has no room for it (`Mem.roomFor`). -/
def rawAlloc (n align : Nat) : MemM (Option Ptr) := do
  let m ← get
  set { m with allocs := m.allocs + 1 }
  if m.failAt = some m.allocs ∨ m.allocPolicy.maxBytes < n ∨ m.allocs ∈ m.allocPolicy.failures then return none
  if m.oracleDenies n then return none
  -- No room in the address space (O-H): out of memory.
  if m.roomFor n align = false then return none
  some <$> alloc .heap n align

/-- `rawFree` of `n` bytes at `p`: `p` is the start of a live heap block of `n` bytes. -/
def rawFree (p : Ptr) (n : Nat) : MemM Unit := do
  let (_, blk, o) ← (← get).access p n 1
  if blk.kind = .heap ∧ o = 0 ∧ blk.bytes.size = n then free p else throw .illegal

/-- A free that counts as a plain write of the whole block (`ZigLean/Os/Malloc.lean`'s `free`): it
validates the heap block, records the write in the race check, then frees it. The dead bytes need
no replacement array. -/
def poisonFree (p : Ptr) (n : Nat) : MemM Unit := do
  let (b, blk, o) ← (← get).access p n 1
  if blk.kind = .heap ∧ o = 0 ∧ blk.bytes.size = n then
    recordAccess b o n .write
    rawFree p n
  else throw .illegal

end Zig
