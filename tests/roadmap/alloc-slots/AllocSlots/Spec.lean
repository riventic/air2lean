import AllocSlots.Impl
import ZigLean.Sep.Fsym.AutoAll

namespace AllocSlots

open Zig Zig.FAssn Gen

section Entries

variable (ctx : Ptr) (N : BumpBuf) (m : BitVec 64) (c : Nat) (fs : List Ptr)

/-- The requests that a slot fits. -/
def Fits (n k : Nat) : Prop := n ≤ 16 ∧ 2 ^ k ≤ 8

theorem resize_at (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : BlockKind) (q q' φ : Frac)
    (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hpos : 0 < s.len.toNat) (hq : q'.val ≤ q.val) :
    FTTotalTriple ((invAt ctx N m fun d gs => d = c ∧ gs = fs).own ⋆ ((inv ctx N m).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv ctx N m).relBytes s.ptr A S K n.toNat s.len.toNat tl)) (vt.resize ctx s k n ra)
      ((invAt ctx N m fun d gs => d = c ∧ gs = fs).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) := by
  fsym

theorem alloc_at (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hl : 0 < len.toNat) (hk : k < 64) :
    FTTotalTriple ((invAt ctx N m fun d gs => d = c ∧ gs = fs).own) (vt.alloc ctx len k ra)
      ((inv ctx N m).allocPost len.toNat k φ) := by
  fsym

theorem free_at (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple ((invAt ctx N m fun d gs => d = c ∧ gs = fs).own ⋆ (inv ctx N m).granted s.ptr k φ bs) (vt.free ctx s k ra)
      (fun _ => (invAt ctx N m fun d gs => d = c ∧ gs = s.ptr :: fs).own) := by
  refine FTTotalTriple.eupd (P' := (invAt ctx N m fun d gs => d = c ∧ gs = fs).own ⋆ FAssn.ex fun bs : Array Byte =>
    FAssn.ex fun q : Frac => ⟪bs.size = 16 ∧ N.IsSlot 16 s.ptr⟫ ⋆ slotBytes N 16 3 none s.ptr bs q) (EUpd.frameL ?_) (by fsym)
  sorry

end Entries

end AllocSlots
