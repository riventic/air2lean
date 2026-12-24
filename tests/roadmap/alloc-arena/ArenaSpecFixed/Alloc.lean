import ArenaSpecFixed.Retain

/-!
# `ArenaSpecFixed`: `alloc`'s walk
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- The largest node that `alloc` of `len` bytes at alignment `2 ^ k` asks the child for. -/
def need (len k : Nat) : Nat := min (2 ^ 64 - 1) ((2 ^ 63 + 2 ^ k + len + 42) * 3 / 2)

section Alloc

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (γ e : Nat) (ctx : Ptr)

/-- The state at the top of `loop31` (no new node yet). -/
def Inv31 (u f : Option Ptr) (cu cf : Nat) (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  ⟪s.cur_first_node = u ∧ s.cur_new_node = none⟫ ⋆ (mem CI ctx u f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆
    (node.Used CI γ e cu u ⋆ (node.ChainC CI f cf ⋆ (epFee γ e φ ⋆ plain)))))

def Exit31 (len k : Nat) (φ : Frac) : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.ret v, _) => (inv CI γ e ctx).allocPost len k φ v ⋆ plain
  | _ => ⟪False⟫

include h in
set_option maxHeartbeats 4000000 in
theorem loop31_none (cu : Nat) (φ : Frac) (len : BitVec 64) (k : Nat) (hl : 0 < len.toNat) (hk : k < 64)
    (hfit : CI.FitsUpTo (need len.toNat k) 3) (hc : len.toNat + (2 ^ k - 1) < 2 ^ 64)
    (s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (Inv31 CI γ e ctx none none cu 0 φ s)
      ((heap_ArenaAllocator_alloc.loop31 len ⟨BitVec.ofNat 6 k⟩ ctx).run s)
      (fun r => if heap_ArenaAllocator_alloc.again31 r.1 then Inv31 CI γ e ctx none none cu 0 φ r.2
        else Exit31 CI γ e ctx len.toNat k φ r) := by
  have hd := child_decode CI
  rw [heap_ArenaAllocator_alloc.loop31.eq_def]
  fsym [CAllocSpec.alloc_upTo h hfit, node_push_alloc, FTotalTriple.region_storePacked_wpts, FTotalTriple.region_store_wpts,
    FTotalTriple.region_storeAll, FTotalTriple.region_storeBytesAll]

end Alloc

end AllocArena.ArenaSpecFixed
