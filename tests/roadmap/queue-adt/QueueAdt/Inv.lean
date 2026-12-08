import QueueAdt.Gen
import ZigLean.Sep.Full.ArrMove
import ZigLean.Sep.Full.Ghost
import ZigLean.Sep.Full.AutoAttr
import ZigLean.Sep.Full.ListSeg

set_option linter.unusedVariables false

namespace QueueAdt
open Zig Zig.Full Zig.Full.FAssn

@[fsym_inv] def Shift_pop.loop22.inv (p0 : Zig.Ptr) (s0 : Shift_popLocals) (h0 : Shift) (a0 : List (BitVec 16)) (s : Shift_popLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ h0.len.toNat ∧
      1 ≤ s0.i.toNat ∧
      h0.len.toNat ≤ h0.items.len.toNat ∧
      a0.length = h0.items.len.toNat⟫ ⋆
    up (pts p0 8 h0) ⋆
    up (arr h0.items.ptr (arrMove a0 s0.i.toNat 1 s.i.toNat)) ⋆
    plain

@[fsym_inv] def Shift_pop.loop22.meas (p0 : Zig.Ptr) (h0 : Shift) (s : Shift_popLocals) : Nat :=
  h0.len.toNat - s.i.toNat

@[fsym_inv] def Shift_pop.loop22.post (p0 : Zig.Ptr) (s0 : Shift_popLocals) (h0 : Shift) (a0 : List (BitVec 16)) (r : Shift_popExit × Shift_popLocals) : FAssn :=
  ⟪r.1 = Shift_popExit.br21 ∧
      r.2.i.toNat = h0.len.toNat⟫ ⋆
    up (pts p0 8 h0) ⋆
    up (arr h0.items.ptr (arrMove a0 s0.i.toNat 1 h0.len.toNat)) ⋆
    plain

@[fsym_inv] def Shift_pop.loop22.credits.inv (p0 : Zig.Ptr) (s0 : Shift_popLocals) (h0 : Shift) (a0 : List (BitVec 16)) (s : Shift_popLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ h0.len.toNat ∧
      1 ≤ s0.i.toNat ∧
      h0.len.toNat ≤ h0.items.len.toNat ∧
      a0.length = h0.items.len.toNat ∧
      n = h0.len.toNat - s.i.toNat⟫ ⋆
    up (pts p0 8 h0) ⋆
    up (arr h0.items.ptr (arrMove a0 s0.i.toNat 1 s.i.toNat))

@[fsym_inv] def Shift_pop.loop22.credits.post (p0 : Zig.Ptr) (s0 : Shift_popLocals) (h0 : Shift) (a0 : List (BitVec 16)) (r : Shift_popExit × Shift_popLocals) : FAssn :=
  ⟪r.1 = Shift_popExit.br21 ∧
      r.2.i.toNat = h0.len.toNat⟫ ⋆
    up (pts p0 8 h0) ⋆
    up (arr h0.items.ptr (arrMove a0 s0.i.toNat 1 h0.len.toNat))

set_option fsym.report true in
theorem stepPlain (p0 : Zig.Ptr) (s0 : Shift_popLocals) (h0 : Shift) (a0 : List (BitVec 16)) (s : Shift_popLocals) :
    FTotalTriple (Shift_pop.loop22.inv p0 s0 h0 a0 s) ((Shift_pop.loop22 p0).run s)
      (fun r => if Shift_pop.again22 r.1 then ⟪Shift_pop.loop22.meas p0 h0 r.2 < Shift_pop.loop22.meas p0 h0 s⟫ ⋆ Shift_pop.loop22.inv p0 s0 h0 a0 r.2
        else Shift_pop.loop22.post p0 s0 h0 a0 r) := by
  unfold Shift_pop.loop22 Shift_pop.loop22.inv Shift_pop.loop22.meas Shift_pop.loop22.post
  fsym [Zig.Full.arrMove_upd, Zig.Full.arrMove_exit_upd]

end QueueAdt
