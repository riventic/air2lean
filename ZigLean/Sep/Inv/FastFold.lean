import ZigLean.Float.FastDot
import ZigLean.Sep.Fsym.FastFloat
import ZigLean.Sep.Inv.Fold

/-!
# Fast-math values that a loop folds (P09, F03)

A loop under `@setFloatMode(.optimized)` moves a local by flagged operations: `s += x * y`. Its value is an expression
(`FExpr`), and an operation has one only if the expression `Fits`. The equations below say so; `air2lean-invgen` reads
the step of the fold off them (`Air2Lean/InvGenDigest.lean`), and the caller's walk of an iteration shows their premises.
`Folded.dot` says what the fold of a dot product's step is.
-/

namespace Zig

variable {fmt : FloatFmt} {a b : FExpr fmt}

theorem Float.fastAdd_ok (h : (FExpr.add a b).Fits) : Float.fastAdd a b = pure (.add a b) := fastFit_ok h

theorem Float.fastSub_ok (h : (FExpr.sub a b).Fits) : Float.fastSub a b = pure (.sub a b) := fastFit_ok h

theorem Float.fastMul_ok (h : (FExpr.mul a b).Fits) : Float.fastMul a b = pure (.mul a b) := fastFit_ok h

theorem Float.fastNeg_ok (h : (FExpr.neg a).Fits) : Float.fastNeg a = pure (.neg a) := fastFit_ok h

theorem Float.fastDiv_ok (h : (FExpr.div a b).Fits) : Float.fastDiv a b = pure (.div a b) := fastFit_ok h

/-- **The exit of a loop that computes a dot product**, `s += x * y` from `+0`. -/
theorem Folded.dot {x y : Nat → Float fmt} {lo n : Nat} {s r : FExpr fmt}
    (h : Folded (fun u s => FExpr.add s (.mul (.leaf (x u)) (.leaf (y u)))) lo s n r) (hlo : lo = 0)
    (hs : s = .leaf (Float.zero false)) : r = .dot x y n :=
  h.eq_rec hlo hs fun _ => rfl

end Zig
