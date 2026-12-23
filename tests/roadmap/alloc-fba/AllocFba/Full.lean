import AllocFba.Impl
import AllocFba.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# The translated `FixedBufferAllocator` satisfies the full-state `FAllocSpec`

The statements for the translated `std.heap.FixedBufferAllocator` (`Gen.lean`) over its generated
invariant `heap_FixedBufferAllocator.inv ctx N γ e` (`Inv.lean`: the struct at `ctx`, the buffer
region `N`, epoch `e` of the reset ledger `γ`; the library's bump family, `ZigLean/Sep/Inv/Bump.lean`).
Every triple is proved by a bare `fsym` walk of the generated code: the family's ghost updates are registered
(`@[fsym_upd]`), so no proof names a lemma. Stronger statements are in `Threads.lean` (each entry
while other threads run, `alloc` exactly) and the program-start witness in `Admission.lean`.
-/

namespace AllocFba.FBA

open Zig Zig.FAssn Gen

/-- The invariant of the allocator struct at `ctx` over the buffer `N` (generated). -/
abbrev finv := heap_FixedBufferAllocator.inv

/-- The accepted requests: the end of a padded grant is a `usize` (else a safe build panics). -/
theorem fits (ctx : Ptr) (N : BumpBuf) (γ e n k : Nat) :
    (finv ctx N γ e).fits n k = (N.cap + 2 ^ k + n ≤ 2 ^ 64) := rfl

set_option maxHeartbeats 1000000 in
/-- **The four entries satisfy the allocator specification**, in the total logic, for every
allocator struct, every buffer and every epoch. -/
theorem fallocSpec (ctx : Ptr) (N : BumpBuf) (γ e : Nat) :
    FAllocSpec FLogic.total impl ctx (finv ctx N γ e) where
  alloc len k ra φ hl hk hfit := by fsym
  resize s k n ra A S K q q' φ tl hk hn hfit hpos hq _ := by fsym
  remap s k n ra φ bs hk hn hfit hlen hpos := by fsym
  free s k ra φ bs _ hlen hpos := by fsym

/-- **`reset`**: the whole epoch token (no grant is out) buys the next epoch, whose buffer is free
again, and its whole token. -/
theorem freset_spec (ctx : Ptr) (N : BumpBuf) (γ e : Nat) :
    FTotalTriple ((finv ctx N γ e).own ⋆ epTok γ e Frac.one) (heap_FixedBufferAllocator_reset ctx)
      (fun _ => (finv ctx N γ (e + 1)).own ⋆ epTok γ (e + 1) Frac.one) := by fsym

/-- The struct and the buffer are visible at a client; the ledger and its epoch are fresh. -/
def fallocSpec.creationParameters : FAllocCreationParameters := ⟨[0, 1], [2, 3]⟩

/-- **Creation**: `allocator` of an initialized struct (`end_index = 0`) and its free buffer
(`bumpInit`) establishes the invariant with a positive fee and an accepted request. -/
theorem fallocSpec.creation (ctx : Ptr) (N : BumpBuf) :
    FTotalTriple (bumpInit (heap_FixedBufferAllocator.hdr ctx N 0) N)
      (heap_FixedBufferAllocator_allocator ctx)
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => (finv ctx N γ e).creationPost) := by fsym

end AllocFba.FBA
