import ArenaSpecFixed.AllocInv

/-!
# `ArenaSpecFixed`: `alloc` on the first node
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux NodeLayout

/-- The `resizing` bit set in an even size. -/
theorem size_or_one {sz : Nat} (h2 : sz % 2 = 0) :
    RmwOp.or.apply false (BitVec.ofNat 64 sz) (Packed.toBits (Packed.ofBits 1#64 : heap_ArenaAllocator_Node_Size)) =
      BitVec.ofNat 64 (sz + 1) := by
  have h : (BitVec.ofNat 64 sz) &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.and_one_is_mod]; omega
  rw [show (Packed.toBits (Packed.ofBits 1#64 : heap_ArenaAllocator_Node_Size)) = 1#64 by decide]
  show _ ||| _ = _
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.ofNat_add]

/-- **`beginResize`** of a node that nobody resizes: its bytes, with the size word marked. -/
theorem beginResize_ct (N : Ptr) (sz : Nat) (h2 : sz % 2 = 0) (hs : sz < 2 ^ 64) :
    CTriple (Tgt := Tgt) (wpts N (BitVec.ofNat 64 sz)) (heap_ArenaAllocator_Node_beginResize N)
      (fun r => FAssn.ex fun l : BitVec 64 => ⟪r = some ⟨N, l⟩ ∧ l.toNat = sz⟫ ⋆ wpts N (BitVec.ofNat 64 (sz + 1))) := by
  unfold heap_ArenaAllocator_Node_beginResize
  rw [← size_or_one h2]
  fsym

/-- **`endResize`** of the node that `beginResize` marked: its size word holds the new size. -/
theorem endResize_ct (N : Ptr) (sz : Nat) (new old : BitVec 64) (h2 : sz % 2 = 0) (ho : old.toNat = sz) (h24 : 24 ≤ sz)
    (hn : sz ≤ new.toNat) (he : new.toNat % 2 = 0) :
    CTriple (Tgt := Tgt) (wpts N (BitVec.ofNat 64 (sz + 1))) (heap_ArenaAllocator_Node_endResize N new old) (fun _ => wpts N new) := by
  unfold heap_ArenaAllocator_Node_endResize
  fsym

section Alloc

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (γ e : Nat) (ctx : Ptr)

/-- The state at the top of `loop31` (`loop31.inv`), as the first part takes it. -/
def MidF (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun f : Option Ptr => ⟪s.cur_new_node = none⟫ ⋆ (FAssn.ex fun cf : Nat =>
    mem CI ctx s.cur_first_node f ⋆ (node.ChainC CI f cf ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆
      ((FAssn.ex fun cu : Nat => node.Used CI γ e cu s.cur_first_node ⋆ epFee γ e φ) ⋆ plain))))

/-- An exit that the next part passes on. -/
theorem pass {σ ε : Type} {x : ε} {s : σ} {Q S : ε × σ → FAssn} (hq : ∀ r, Q (x, s) r → S (x, s) r) :
    CTriple (Q (x, s)) ((pure x : CM Tgt σ ε).run s) S :=
  CTriple.pre (CTriple.ret (x, s)) hq

end Alloc

end AllocArena.ArenaSpecFixed
