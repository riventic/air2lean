import ZigLean.Mem

/-! Why a register local is not a memory block related by a memory extension
(docs/air-semantics.md §Locals).

The placement proposes an address by block id (SEM-07) and its fallback `Mem.top` lies past
every block. An extra block (a promoted local kept in memory) shifts the id of every later
block, so the address a later `alloc` gets, and so a value, can differ from the same memory.
The second part, why the blocks of a function are allocated at its entry (`Sem.allocSlots`), as the
generated code does: a block allocated at its `alloc` and one allocated at function entry differ
where something with an effect runs in between, even a store to an earlier local
(docs/air-semantics.md §Locals, "allocation point").
Run from the repository root: `lake env lean tests/roadmap/air-semantics/PlacementCounterexample.lean`.
-/

open Zig

/-- One global block (id 0, 4 bytes at 8192); the placement puts block 1 high and block 2 low. -/
def m0 : Mem :=
  { blocks := #[{ bytes := Array.replicate 4 .undef, align := 4, kind := .global, live := true, addr := 8192 }],
    place := { propose := fun b => if b = 1 then some 65536 else if b = 2 then some 16 else none } }

/-- A local kept as a block before the escaping local `q`. -/
def withExtraBlock : MemM Bool := do
  let _x ← allocStack 4 4
  let q ← allocStack 4 4
  ptrLt q ⟨some 0, 0⟩

/-- The local promoted: only `q` is a block. -/
def promoted : MemM Bool := do
  let q ← allocStack 4 4
  ptrLt q ⟨some 0, 0⟩

theorem withExtraBlock_lt : (withExtraBlock.run' m0).run = some (.ok true) := by decide +kernel

theorem promoted_lt : (promoted.run' m0).run = some (.ok false) := by decide +kernel

/-- No block yet, room for one 4-byte local on the stack, and a recorded write of a thread that still
runs to the block id that the first local will get. No run reaches this record: it names a block before
its allocation. -/
def m1 : Mem :=
  { threads := #[{ spawner := 0, joined := true }, { spawner := 0, joined := false }]
    clocks := #[#[1, 0], #[0, 1]]
    footprint := #[{ tid := 1, clock := #[0, 1], block := 0, off := 0, len := 4, kind := .write }]
    stacks := #[{ budget := some 8, base := 4096 }] }

/-- A block at each `alloc`: a local, its store, the next local. -/
def atAlloc : MemM Unit := do
  let x ← allocStack 4 4
  store 4 x (0 : BitVec 32)
  let _y ← allocStack 4 4

/-- The order of the semantics and of the generated code: every local at entry. -/
def atEntry : MemM Unit := do
  let x ← allocStack 4 4
  let _y ← allocStack 4 4
  store 4 x (0 : BitVec 32)

theorem atAlloc_err : (atAlloc.run' m1).run = some (.error .illegal) := by decide +kernel

theorem atEntry_err : (atEntry.run' m1).run = some (.error .stackOverflow) := by decide +kernel

/-- The same for a function that returns before its second local, from a memory that a run does reach:
with a block at each `alloc` it has a result, with blocks at entry it overflows the stack. -/
def m2 : Mem := { stacks := #[{ budget := some 8, base := 4096 }] }

def earlyAtAlloc (b : Bool) : MemM Unit := do
  let _x ← allocStack 4 4
  if b then return
  let _y ← allocStack 4 4

def earlyAtEntry (b : Bool) : MemM Unit := do
  let _x ← allocStack 4 4
  let _y ← allocStack 4 4
  if b then return

theorem earlyAtAlloc_ok : ((earlyAtAlloc true).run' m2).run = some (.ok ()) := by decide +kernel

theorem earlyAtEntry_err : ((earlyAtEntry true).run' m2).run = some (.error .stackOverflow) := by
  decide +kernel

/-- A callee with a local of its own, before the second local: the callee's block takes the id, and with it
the address, that the second local has with blocks at entry. So the values differ, not only the overflows,
in a run where every block fits. -/
def callee : MemM Unit := do
  let c ← allocStack 4 4
  free c

def callBetween : MemM Bool := do
  let _x ← allocStack 4 4
  callee
  let y ← allocStack 4 4
  ptrLt y ⟨some 0, 0⟩

def callAfter : MemM Bool := do
  let _x ← allocStack 4 4
  let y ← allocStack 4 4
  callee
  ptrLt y ⟨some 0, 0⟩

theorem callBetween_lt : (callBetween.run' m0).run = some (.ok false) := by decide +kernel

theorem callAfter_lt : (callAfter.run' m0).run = some (.ok true) := by decide +kernel
