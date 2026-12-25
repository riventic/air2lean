import AllocBudget.Gen
import ZigLean.Sep.Core.Conc
import ZigLean.Sep.Core.Witness

/-!
# Wrong clients of the two allocators

Each run starts in the program's start memory with the two structs set up as `budget_client` sets them up
(`setup`), and is computed by the kernel. `right` is the control: the same calls with the block given back to
its allocator. `refused` is the control of a request that the child refuses: the charge is taken off again.

* `toBudget`: a block of the `FixedBufferAllocator` given to the `Budget` over it. The `Budget` never counted it, so
  counting it off overflows, which panics in a safe build.
* `toChild`: a block of the `Budget` given to its child. The child takes it (the bytes are its own), but the
  `Budget` still counts it: the budget is never whole again.
* `useAfterFree`: a read of a block that the `Budget` took back.
-/

namespace AllocBudget.Neg

open Zig AllocBudget.Gen

attribute [local instance] Ext.closed

/-- The two allocators and the `Budget`'s address, for a limit. -/
def setup (limit : BitVec 64) : ConcM Tgt (mem_Allocator × mem_Allocator × Ptr) := ConcM.liftMem do
  let s ← allocStack 24 8
  let b ← allocStack 32 8
  store (α := heap_FixedBufferAllocator) 8 s (← heap_FixedBufferAllocator_init ⟨⟨some 4, 0⟩, 32⟩)
  let child ← heap_FixedBufferAllocator_allocator s
  store (α := Budget) 8 b (← Budget_init child limit)
  pure (← Budget_allocator b, child, b)

/-- Four bytes from `a`, given back to `a'`; then the `Budget`'s count. -/
def swap (from_ to : mem_Allocator × mem_Allocator × Ptr → mem_Allocator) : ConcM Tgt (Option (BitVec 64)) := do
  let s ← setup 8
  match ← mem_Allocator_alloc__anon_a8254a5f2b74 (from_ s) 4 with
  | .error _ => pure none
  | .ok p =>
    mem_Allocator_free__anon_1e60e7ef40f5 (to s) p
    some <$> ConcM.liftMem (load (BitVec 64) 8 (s.2.2.add 24))

def right := swap (·.1) (·.1)
def toBudget := swap (·.2.1) (·.1)
def toChild := swap (·.1) (·.2.1)

/-- Four bytes from the `Budget`, given back and read. -/
def useAfterFree : ConcM Tgt Unit := do
  let s ← setup 8
  match ← mem_Allocator_alloc__anon_a8254a5f2b74 s.1 4 with
  | .error _ => pure ()
  | .ok p =>
    ConcM.liftMem (store (α := BitVec 8) 1 p.ptr 7)
    mem_Allocator_free__anon_1e60e7ef40f5 s.1 p
    let _ ← ConcM.liftMem (load (BitVec 8) 1 p.ptr)

/-- `n` bytes from a `Budget` with the limit `limit` over the 32 bytes: whether they are refused, and its count. -/
def refused (n limit : BitVec 64) : ConcM Tgt (Bool × BitVec 64) := do
  let s ← setup limit
  let r ← mem_Allocator_alloc__anon_a8254a5f2b74 s.1 n
  return (!isNonErr r, ← ConcM.liftMem (load (BitVec 64) 8 (s.2.2.add 24)))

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

theorem right_run : returns (some 0) (run right) = true := by
  unfold run right swap
  iterate 3 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem toBudget_run : stops .overflow (run toBudget) = true := by
  unfold run toBudget swap
  iterate 3 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem toChild_run : returns (some 4) (run toChild) = true := by
  unfold run toChild swap
  iterate 3 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem useAfterFree_run : stops .unspecified (run useAfterFree) = true := by
  unfold run useAfterFree
  iterate 3 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem refused_run : returns (true, 0) (run (refused 40 64)) = true := by
  unfold run refused
  iterate 3 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end AllocBudget.Neg
