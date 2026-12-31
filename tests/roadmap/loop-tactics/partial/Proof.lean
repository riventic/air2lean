import Partial.Gen
import Partial.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# Values folded by operations that may fail: the clients of `Partial/Inv.lean` (P09)

Each theorem is one `fsym` walk, which applies the loop's generated invariant, measure and exit post. The invariant says
that the value so far is the fold of the step. That the next operation has a value (no product overflows, a flagged float
operation `Fits`) is left to the walk of the iteration: a theorem's own premise says it of the function's specification,
and `Folded.eq_rec` turns the fold into that. No step is counted (`unmetered`).
-/

open Zig Zig.FAssn

namespace Partial

variable {A S B T : Nat} {K L : BlockKind} {bs cs : Array Byte}

/-- The product of the first items. -/
def prodTo (f : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => 1
  | n + 1 => prodTo f n * f n

/-- `powers`' hash of the first items. -/
def hashTo (f : Nat → BitVec 16) : Nat → BitVec 32
  | 0 => 7
  | n + 1 => mulWrap (hashTo f n ^^^ BitVec.ofNat 32 (f n).toNat) 31

/-- Horner's rule over the first items: the expression in program order. -/
def hornerTo (f : Nat → F64) (x : F64) : Nat → FExpr .f64
  | 0 => .leaf (Float.zero false)
  | n + 1 => .sub (.mul (hornerTo f x n) (.leaf x)) (.leaf (f n))

/-- Powers of ten times `x` do not overflow below the last one. -/
theorem scaled {x : BitVec 64} {n u : Nat} (h : x.toNat * 10 ^ n < 2 ^ 64) (hu : u ≤ n) :
    (x * 10 ^ u).toNat = x.toNat * 10 ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have := Nat.mul_le_mul_left x.toNat (Nat.pow_le_pow_right (n := 10) (by decide) hu)
    have small := Nat.lt_of_le_of_lt this h
    rw [BitVec.pow_succ, ← BitVec.mul_assoc, BitVec.toNat_mul, ih (Nat.le_of_succ_le hu), show (10 : BitVec 64).toNat = 10 from rfl,
      Nat.mul_assoc, ← Nat.pow_succ, Nat.mod_eq_of_lt small]

/-- `product` is the product of the items, if none of its prefixes overflows. -/
theorem product_total (p : Ptr) (n : BitVec 64) (f : Nat → BitVec 32) (hf : FirstItems f bs n.toNat)
    (hs : 4 * n.toNat ≤ bs.size) (hfit : ∀ k, k < n.toNat → (prodTo f k).toNat * (f k).toNat < 2 ^ 32) :
    FTotalTriple (up (regionIn p A S K 4 bs) ⋆ unmetered) (product p n)
      (fun r => ⟪r = prodTo f n.toNat⟫ ⋆ up (regionIn p A S K 4 bs) ⋆ unmetered) := by
  have key {k : Nat} {r : BitVec 32} (h : Folded (fun u x => x * f u) 0 1 k r) : r = prodTo f k := h.eq_rec rfl rfl fun _ => rfl
  unfold product
  fsym
  all_goals grind [Zig.lt_unsigned]

/-- `powers` multiplies the number in memory by ten for each item, if the last product does not overflow, and hashes the
items. -/
theorem powers_total (a p : Ptr) (n x : BitVec 64) (f : Nat → BitVec 16) (hf : FirstItems f bs n.toNat)
    (hs : 2 * n.toNat ≤ bs.size) (hfit : x.toNat * 10 ^ n.toNat < 2 ^ 64) :
    FTotalTriple (up (pts a 8 x) ⋆ up (regionIn p A S K 2 bs) ⋆ unmetered) (powers a p n)
      (fun r => FAssn.ex fun y => ⟪r = hashTo f n.toNat ∧ y = x * 10 ^ n.toNat⟫ ⋆ up (pts a 8 y) ⋆
        up (regionIn p A S K 2 bs) ⋆ unmetered) := by
  have hash {k : Nat} {r : BitVec 32}
      (h : Folded (fun u x => mulWrap (x ^^^ BitVec.ofNat 32 (f u).toNat) 31) 0 7 k r) : r = hashTo f k :=
    h.eq_rec rfl rfl fun _ => rfl
  have power {k : Nat} {r : BitVec 64} (h : Folded (fun _ y => y * 10) 0 x k r) : r = x * 10 ^ k :=
    h.eq_rec (F := (x * 10 ^ ·)) rfl (by simp) fun k => by simp [BitVec.pow_succ, BitVec.mul_assoc]
  have room {k : Nat} (h : k < n.toNat) : (x * 10 ^ k).toNat * 10 < 2 ^ 64 := by
    have := Nat.mul_le_mul_left x.toNat (Nat.pow_le_pow_right (n := 10) (by decide) h)
    rw [scaled hfit (Nat.le_of_lt h), Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.lt_of_le_of_lt this hfit
  unfold powers
  fsym
  all_goals grind [Zig.lt_unsigned]

/-- `dot` returns a permitted result of the sum of products: of any order, with any products fused. -/
theorem dot_total (p q : Ptr) (n : BitVec 64) (f g : Nat → F32) (hf : FirstItems f bs n.toNat)
    (hg : FirstItems g cs n.toNat) (hs : 4 * n.toNat ≤ bs.size) (ht : 4 * n.toNat ≤ cs.size)
    (hfit : (FExpr.dot f g n.toNat).Fits) :
    FTotalTriple (up (regionIn p A S K 4 bs) ⋆ up (regionIn q B T L 4 cs) ⋆ unmetered) (dot p q n)
      (fun r => ⟪(FExpr.dot f g n.toNat).Permitted r⟫ ⋆ up (regionIn p A S K 4 bs) ⋆ up (regionIn q B T L 4 cs) ⋆
        unmetered) := by
  obtain ⟨hadd, hmul⟩ := FExpr.dot_step hfit
  have h0 : (Zig.Float.ofBits 0#32 : F32) = Float.zero false := by decide +kernel
  unfold dot
  fsym
  all_goals grind [Folded.dot, Zig.lt_unsigned]

/-- `horner` returns a permitted result of Horner's rule. -/
theorem horner_total (p : Ptr) (n : BitVec 64) (x : F64) (f : Nat → F64) (hf : FirstItems f bs n.toNat)
    (hs : 8 * n.toNat ≤ bs.size) (hfit : ∀ k, k ≤ n.toNat → (hornerTo f x k).Fits)
    (hmul : ∀ k, k < n.toNat → (FExpr.mul (hornerTo f x k) (.leaf x)).Fits) :
    FTotalTriple (up (regionIn p A S K 8 bs) ⋆ unmetered) (horner p n x)
      (fun r => ⟪(hornerTo f x n.toNat).Permitted r⟫ ⋆ up (regionIn p A S K 8 bs) ⋆ unmetered) := by
  have h0 : (Zig.Float.ofBits 0#64 : F64) = Float.zero false := by decide +kernel
  have key {k : Nat} {s r : FExpr .f64} (h : Folded (fun u s => (s.mul (.leaf x)).sub (.leaf (f u))) 0 s k r)
      (hs : s = .leaf (Float.zero false)) : r = hornerTo f x k := h.eq_rec rfl hs fun _ => rfl
  unfold horner
  fsym
  all_goals grind [hornerTo, Zig.lt_unsigned]

end Partial
