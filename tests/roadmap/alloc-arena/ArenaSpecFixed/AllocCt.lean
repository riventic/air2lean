import ArenaSpecFixed.Alloc

/-!
# `ArenaSpecFixed`: `alloc`

The entry: its guard returns `null` for a request that the size arithmetic cannot take, and its loop keeps the state that
`alloc` starts from (`loop31.inv`, generated from the statement `AllocStmt`).
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- `alloc`'s loop: it ends with `alloc`'s result. -/
theorem loop31_run (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
    (γ e : Nat) (ctx : Ptr) (len : BitVec 64) (k : Nat) (hl : 0 < len.toNat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64)
    (hfit : CI.FitsUpTo (need len.toNat k) 3) (φ : Frac) (s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (heap_ArenaAllocator_alloc.loop31.inv len ⟨BitVec.ofNat 6 k⟩ ctx CI γ e k φ s s)
      ((Zig.loop (heap_ArenaAllocator_alloc.loop31 len ⟨BitVec.ofNat 6 k⟩ ctx) heap_ArenaAllocator_alloc.again31).run s)
      (heap_ArenaAllocator_alloc.loop31.post len ⟨BitVec.ofNat 6 k⟩ ctx CI γ e k φ s) :=
  CTriple.loop (heap_ArenaAllocator_alloc.loop31.inv len ⟨BitVec.ofNat 6 k⟩ ctx CI γ e k φ s) _
    (fun s' => (loop31_ct CI h γ e ctx len k hl hk hc hfit φ s s').post fun ⟨x, _⟩ _ h => by
      cases x <;> first | exact h | exact h.1.elim) s

/-- **`alloc`**: its guard, then its loop by the generated invariant. -/
theorem alloc_ct : AllocCt tables fun ctx len k ra => heap_ArenaAllocator_alloc ctx len ⟨BitVec.ofNat 6 k⟩ ra := by
  intro CI h γ e ctx len k ra φ hl hk hfit
  unfold heap_ArenaAllocator_alloc
  fsym [loop31_run CI h γ e ctx len k hl hk]

end AllocArena.ArenaSpecFixed
