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
  | n + 1 => mulWrap (hashTo f n ^^^ (f n).setWidth 32) 31

/-- Horner's rule over the first items: the expression in program order. -/
def hornerTo (f : Nat → F64) (x : F64) : Nat → FExpr .f64
  | 0 => .leaf (Float.zero false)
  | n + 1 => .sub (.mul (hornerTo f x n) (.leaf x)) (.leaf (f n))

/-- `product` is the product of the items, if none of its prefixes overflows. -/
theorem product_total (p : Ptr) (n : BitVec 64) (f : Nat → BitVec 32) (hf : FirstItems f bs n.toNat)
    (hs : 4 * n.toNat ≤ bs.size) (hfit : ∀ k, k < n.toNat → (prodTo f k).toNat * (f k).toNat < 2 ^ 32) :
    FTotalTriple (up (regionIn p A S K 4 bs) ⋆ unmetered) (product p n)
      (fun r => ⟪r = prodTo f n.toNat⟫ ⋆ up (regionIn p A S K 4 bs) ⋆ unmetered) := by
  unfold product
  fsym
  all_goals grind [Folded.eq_rec, prodTo]

/-- `powers` multiplies the number in memory by ten for each item, if the last product does not overflow, and hashes the
items. -/
theorem powers_total (a p : Ptr) (n x : BitVec 64) (f : Nat → BitVec 16) (hf : FirstItems f bs n.toNat)
    (hs : 2 * n.toNat ≤ bs.size) (hfit : x.toNat * 10 ^ n.toNat < 2 ^ 64) :
    FTotalTriple (up (pts a 8 x) ⋆ up (regionIn p A S K 2 bs) ⋆ unmetered) (powers a p n)
      (fun r => ⟪r = hashTo f n.toNat⟫ ⋆ up (pts a 8 (x * 10 ^ n.toNat)) ⋆ up (regionIn p A S K 2 bs) ⋆ unmetered) := by
  unfold powers
  fsym
  all_goals grind [Folded.eq_rec, hashTo]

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
  all_goals grind [Folded.dot]

/-- `horner` returns a permitted result of Horner's rule. -/
theorem horner_total (p : Ptr) (n : BitVec 64) (x : F64) (f : Nat → F64) (hf : FirstItems f bs n.toNat)
    (hs : 8 * n.toNat ≤ bs.size) (hfit : ∀ k, k ≤ n.toNat → (hornerTo f x k).Fits)
    (hmul : ∀ k, k < n.toNat → (FExpr.mul (hornerTo f x k) (.leaf x)).Fits) :
    FTotalTriple (up (regionIn p A S K 8 bs) ⋆ unmetered) (horner p n x)
      (fun r => ⟪(hornerTo f x n.toNat).Permitted r⟫ ⋆ up (regionIn p A S K 8 bs) ⋆ unmetered) := by
  have h0 : (Zig.Float.ofBits 0#64 : F64) = Float.zero false := by decide +kernel
  unfold horner
  fsym
  all_goals grind [Folded.eq_rec, hornerTo]

end Partial
