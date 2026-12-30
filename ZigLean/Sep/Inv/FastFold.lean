import ZigLean.Float.FastDot
import ZigLean.Sep.Fsym.FastFloat
import ZigLean.Sep.Inv.Fold

/-!
# Fast-math values that a loop folds (P09, F03)

A loop under `@setFloatMode(.optimized)` moves a local by flagged operations: `s += x * y`. Its value is an expression
(`FExpr`), and an operation has one only if the expression `Fits`. The equations below say so; `air2lean-invgen` reads
the step of the fold off them, and states their premises for every iteration (`Air2Lean/InvGenDigest.lean`).
`foldUp_dot` says what the fold of a dot product's step is.
-/

namespace Zig

variable {fmt : FloatFmt} {a b : FExpr fmt}

theorem Float.fastAdd_ok (h : (FExpr.add a b).Fits) : Float.fastAdd a b = pure (.add a b) := fastFit_ok h

theorem Float.fastSub_ok (h : (FExpr.sub a b).Fits) : Float.fastSub a b = pure (.sub a b) := fastFit_ok h

theorem Float.fastMul_ok (h : (FExpr.mul a b).Fits) : Float.fastMul a b = pure (.mul a b) := fastFit_ok h

theorem Float.fastNeg_ok (h : (FExpr.neg a).Fits) : Float.fastNeg a = pure (.neg a) := fastFit_ok h

theorem Float.fastDiv_ok (h : (FExpr.div a b).Fits) : Float.fastDiv a b = pure (.div a b) := fastFit_ok h

/-- The fold of `s += x * y` from `+0` is the dot product's expression. -/
theorem foldUp_dot (x y : Nat → Float fmt) (n : Nat) :
    foldUp (fun u s => FExpr.add s (.mul (.leaf (x u)) (.leaf (y u)))) 0 n (.leaf (Float.zero false)) = .dot x y n := by
  induction n with
  | zero => exact foldUp_of_le (Nat.le_refl 0)
  | succ n ih => rw [foldUp_succ (Nat.zero_le n), ih]; rfl

/-- **The exit of a loop that computes a dot product.** -/
theorem Folded.dot {x y : Nat → Float fmt} {lo n : Nat} {s r : FExpr fmt}
    (h : Folded (fun u s => FExpr.add s (.mul (.leaf (x u)) (.leaf (y u)))) lo s n r) (hlo : lo = 0)
    (hs : s = .leaf (Float.zero false)) : r = .dot x y n := by
  subst hlo hs
  rw [folded_iff] at h
  exact h.trans (foldUp_dot x y n)

end Zig
