import FastMath.V0_17_1.Gen
import ZigLean.Float.FastDot
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Mem.Items

/-!
The generated `dot` of `regions.zig` (F03): two slices of `f64` whose items are `f` and `g`. What the
proof supplies is the loop's invariant; `fsym` walks the translation.

* `dot_total`: the result is a permitted result of `Σ f i * g i` in program order, so the statement
  holds for every association, commutation and contraction that `@setFloatMode(.optimized)` allows
  the compiler (premise MTH-09).
* `dot_error`: the same in numbers, by the library's error bound.
* Rejected: the strict result, and a sum that may overflow.
-/

open Zig Zig.FAssn Zig.Auto

namespace FastMath.V0_17_1

/-- The two slices. -/
abbrev items (x y : Ptr) (f g : Nat → F64) (n A S B T : Nat) (K L : BlockKind) (bs cs : Array Byte) : FAssn :=
  ⟪FirstItems f bs n ∧ FirstItems g cs n ∧ 8 * n ≤ bs.size ∧ 8 * n ≤ cs.size⟫ ⋆
    (up (regionIn x A S K 8 bs) ⋆ (up (regionIn y B T L 8 cs) ⋆ unmetered))

@[fsym_inv] def run.loop22.inv (i9 i12 : Slice) (i13 : BitVec 64) (f g : Nat → F64) (A S B T : Nat)
    (K L : BlockKind) (bs cs : Array Byte) (s : runLocals) : FAssn :=
  ⟪i9.len = i13 ∧ i12.len = i13 ∧ s.local5.toNat ≤ i13.toNat ∧ s.s = .dot f g s.local5.toNat⟫ ⋆
    items i9.ptr i12.ptr f g i13.toNat A S B T K L bs cs

@[fsym_inv] def run.loop22.meas (i13 : BitVec 64) (s : runLocals) : Nat := i13.toNat - s.local5.toNat

@[fsym_inv] def run.loop22.post (i9 i12 : Slice) (i13 : BitVec 64) (f g : Nat → F64) (A S B T : Nat)
    (K L : BlockKind) (bs cs : Array Byte) (r : runExit × runLocals) : FAssn :=
  ⟪r.1 = .br21 ∧ r.2.s = .dot f g i13.toNat⟫ ⋆ items i9.ptr i12.ptr f g i13.toNat A S B T K L bs cs

variable {x y : Ptr} {f g : Nat → F64} {n : BitVec 64} {A S B T : Nat} {K L : BlockKind} {bs cs : Array Byte}

/-- **The generated dot product under every permitted transformation.** -/
theorem dot_total (hfit : (FExpr.dot f g n.toNat).Fits) :
    FTotalTriple (items x y f g n.toNat A S B T K L bs cs) (run x y n)
      (fun r => ⟪(FExpr.dot f g n.toNat).Permitted r⟫ ⋆ items x y f g n.toNat A S B T K L bs cs) := by
  obtain ⟨hadd, hmul⟩ := FExpr.dot_step hfit
  have h0 : (Zig.Float.ofBits 0#64 : F64) = Float.zero false := by decide +kernel
  fsym
  all_goals grind [FExpr.dot, Zig.lt_unsigned]

/-- **In numbers**, for items of magnitude at most `W`: the distance to the exact sum. -/
theorem dot_error {a b : Nat → Rat} {W : Rat} (hW : 1 ≤ W)
    (hf : ∀ i, i < n.toNat → (f i).toRat? = some (a i) ∧ -W ≤ a i ∧ a i ≤ W)
    (hg : ∀ i, i < n.toNat → (g i).toRat? = some (b i) ∧ -W ≤ b i ∧ b i ≤ W)
    (hov : ((1 + FloatFmt.f64.unitRoundoff) * (1 + FloatFmt.f64.underflowError)) ^ (2 * n.toNat) *
      (1 + n.toNat * (W * W)) < FloatFmt.f64.overflowBound) :
    FTotalTriple (items x y f g n.toNat A S B T K L bs cs) (run x y n)
      (fun r => ⟪∃ q, r.toRat? = some q ∧ (q - ratSum (fun i => a i * b i) n.toNat).abs ≤
        ((1 + FloatFmt.f64.unitRoundoff) ^ (2 * n.toNat) - 1) *
            ratSum (fun i => (a i).abs * (b i).abs) n.toNat +
          (1 + FloatFmt.f64.unitRoundoff) ^ (2 * n.toNat) *
            ((1 + FloatFmt.f64.underflowError) ^ (2 * n.toNat) - 1) * (1 + n.toNat * (W * W))⟫ ⋆
        items x y f g n.toNat A S B T K L bs cs) :=
  (dot_total (FExpr.dot_fits_of_le hW hf hg hov)).post fun _ _ h =>
    have h := sep_lift.mp h; sep_lift.mpr ⟨FExpr.dot_error hW hf hg h.1, h.2⟩

/-- The strict result is not provable: the compiler may add in another order. -/
theorem strict_unprovable : True := by
  fail_if_success
    have strict (x y : Ptr) (f g : Nat → F64) (n : BitVec 64) (A S B T : Nat) (K L : BlockKind)
        (bs cs : Array Byte) (hfit : (FExpr.dot f g n.toNat).Fits) :
        FTotalTriple (items x y f g n.toNat A S B T K L bs cs) (run x y n)
          (fun r => ⟪r = (FExpr.dot f g n.toNat).eval⟫ ⋆ items x y f g n.toNat A S B T K L bs cs) := by
      obtain ⟨hadd, hmul⟩ := FExpr.dot_step hfit
      have h0 : (Zig.Float.ofBits 0#64 : F64) = Float.zero false := by decide +kernel
      fsym
      all_goals grind [FExpr.dot, Zig.lt_unsigned]
  trivial

/-- Without the premise that the sum fits, a flagged operation may be poison. -/
theorem unfit_unprovable : True := by
  fail_if_success
    have unfit (x y : Ptr) (f g : Nat → F64) (n : BitVec 64) (A S B T : Nat) (K L : BlockKind)
        (bs cs : Array Byte) :
        FTotalTriple (items x y f g n.toNat A S B T K L bs cs) (run x y n)
          (fun _ => items x y f g n.toNat A S B T K L bs cs) := by
      have h0 : (Zig.Float.ofBits 0#64 : F64) = Float.zero false := by decide +kernel
      fsym
      all_goals grind [FExpr.dot, Zig.lt_unsigned]
  trivial

end FastMath.V0_17_1
