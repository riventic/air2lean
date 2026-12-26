import AllocSlots.Gen
import ZigLean.Sep.Core.Conc
import ZigLean.Sep.Core.Witness

/-!
# Wrong clients of the pool

Each run starts in the program's start memory with a `Pool` over the whole buffer (`setup`) and is computed by the
kernel. `right` is the control: a slot that went back is the next one to be handed out, and two grants are two slots.

* `twice`: a block given back twice. The pool cannot see it: the slot links to itself, and the next two requests get
  the same slot (from the entries: std's wrapper overwrites the link with undefined bytes in between). The contract excludes it, since a grant is given back only once.
* `foreign`, `fresh`: a block that is not the pool's, and a slot that it never handed out. Its `free` asserts that the
  block is one of its slots, so both panic in a safe build.
* `useAfterFree`: a write through a block that went back. It overwrites the link, so the request that follows it is
  `.illegal`.
* `refused`: requests that no slot fits, by size and by alignment, are refused and change nothing.
-/

namespace AllocSlots.Neg

open Zig AllocSlots.Gen

attribute [local instance] Ext.closed

/-- The buffer: global 5. -/
abbrev bufp : Ptr := ⟨some 5, 0⟩

/-- A `Pool` over the four slots: its allocator and its address. -/
def setup : ConcM Tgt (mem_Allocator × Ptr) := ConcM.liftMem do
  let s ← allocStack 32 8
  store (α := Pool) 8 s (← Pool_init ⟨bufp, 4⟩)
  pure (← Pool_allocator s, s)

/-- `n` bytes from `a`. -/
def take (a : mem_Allocator) (n : BitVec 64) : ConcM Tgt Slice := do
  match ← mem_Allocator_alloc__anon_a8254a5f2b74 a n with
  | .error _ => throw .panic
  | .ok p => pure p

/-- `a.free(s)`. -/
def give (a : mem_Allocator) (s : Slice) : ConcM Tgt Unit := mem_Allocator_free__anon_1e60e7ef40f5 a s

/-- Two grants, the first given back, and two more: the offsets of all four. -/
def right : ConcM Tgt (List Int) := do
  let (a, _) ← setup
  let p ← take a 4
  let q ← take a 16
  give a p
  let r ← take a 9
  let s ← take a 1
  return [p.ptr.off, q.ptr.off, r.ptr.off, s.ptr.off]

/-- A block given back twice, and the next two grants. -/
def twice : ConcM Tgt (Option Ptr × Option Ptr) := do
  let (a, s) ← setup
  let p ← take a 8
  give a p
  give a p
  return (← ConcM.liftMem (Pool_alloc s 8 ⟨0⟩ 0), ← ConcM.liftMem (Pool_alloc s 8 ⟨0⟩ 0))

/-- Eight bytes of the stack, given to the pool. -/
def foreign : ConcM Tgt Unit := do
  let (a, _) ← setup
  let _ ← take a 8
  give a ⟨← ConcM.liftMem (allocStack 8 8), 8⟩

/-- The second slot, given to the pool when only the first one was handed out. -/
def fresh : ConcM Tgt Unit := do
  let (a, _) ← setup
  let _ ← take a 8
  give a ⟨bufp.add 16, 8⟩

/-- A byte written through a block that went back, and the next request. -/
def useAfterFree : ConcM Tgt Unit := do
  let (a, _) ← setup
  let p ← take a 8
  let _ ← take a 8
  give a p
  ConcM.liftMem (store (α := BitVec 8) 1 p.ptr 7)
  let _ ← take a 8

/-- Seventeen bytes, and one byte at the alignment 16: whether they are refused, and the pool's count then. -/
def refused : ConcM Tgt (Bool × Bool × BitVec 64) := do
  let (a, s) ← setup
  let big ← mem_Allocator_alloc__anon_a8254a5f2b74 a 17
  let wide ← ConcM.liftMem (Pool_alloc s 1 ⟨4⟩ 0)
  return (!isNonErr big, wide.isNone, ← ConcM.liftMem (load (BitVec 64) 8 (s.add 16)))

def run {α : Type} (c : ConcM Tgt α) : Option (Except Error (α × Mem)) :=
  ((Sched.soloRun 100 c).run (mem0 .fresh #[])).run

/-- The run returns `v`. -/
def returns {α : Type} [BEq α] (v : α) : Option (Except Error (α × Mem)) → Bool
  | some (.ok (r, _)) => r == v
  | _ => false

/-- The run stops with the error `e`. -/
def stops {α : Type} (e : Error) : Option (Except Error (α × Mem)) → Bool
  | some (.error e') => e' == e
  | _ => false

theorem right_run : returns [0, 16, 0, 32] (run right) = true := by
  unfold run right setup take give
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

theorem twice_run : returns (some bufp, some bufp) (run twice) = true := by
  unfold run twice setup take give
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

theorem foreign_run : stops .unreachable (run foreign) = true := by
  unfold run foreign setup take give
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

theorem fresh_run : stops .unreachable (run fresh) = true := by
  unfold run fresh setup take give
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

theorem useAfterFree_run : stops .illegal (run useAfterFree) = true := by
  unfold run useAfterFree setup take give
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

theorem refused_run : returns (true, true, 0) (run refused) = true := by
  unfold run refused setup
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

end AllocSlots.Neg
