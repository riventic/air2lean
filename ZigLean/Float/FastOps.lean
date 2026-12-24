import ZigLean.Float.Fast
import ZigLean.Mem.Basic

/-!
# The model of fast-math operations (F03)

The value of a flagged operation is the expression it computes (`FExpr`, `ZigLean/Float/Fast.lean`):
an operand that no flagged operation made enters as a leaf. An expression has no single float: the
compiler may duplicate the operation and rewrite each copy with its use. So every **use** outside the
region (a strict operation, a store, a return, a compare) goes through `Float.fastObserve`, which
picks one `Permitted` float with the next words of the explicit oracle `Mem.arbitrary`, as a
transcendental call does (`ZigLean/Float/LibmCall.lean`). Two uses of one value are two picks.

A theorem about every start memory therefore holds for every permitted result, and no proof can
use the strict one: that is a fact of the kernel, not of a proof's discipline
(docs/architecture-audit/2026-12-08-f03-envelope.md, E2). Every pick is lawful by construction
(`FExpr.pick_permitted`), every permitted float is the pick of some words
(`Float.fastObserve_complete`), and without words (the empty oracle, as in the differential test)
the pick is the strict result (`Float.fastObserve_strict`).

`nnan` and `ninf` make a NaN or infinite operand or result poison, in every association that the
compiler may choose. An operation is `.illegal` unless its expression `Fits`, which excludes both
for all of them (docs/research/F03.md §What the flags permit). This is conservative: a
region whose `abs1` reaches the overflow threshold is rejected although the strict evaluation, or
even every evaluation, stays finite.

**Open premise.** That a native fast-math operation returns one of these picks is not a theorem and is
not covered by MTH-01 (strict IEEE arithmetic). It is the proposed premise MTH-09, which the maintainer
has not accepted (docs/research/F03.md). Until then the theorems about this module concern the
model only, and the translator rejects every `*_optimized` tag, so no translated code reaches it.
-/

namespace Zig

variable {fmt : FloatFmt}

namespace FExpr

/-- The float that a use of `e` sees for the oracle's word `w`: the strict result with the bits of
`w` flipped if that is a permitted result, else the strict result. -/
def pick (e : FExpr fmt) (w : BitVec fmt.width) : Float fmt :=
  let r : Float fmt := ⟨e.eval.bits ^^^ w⟩
  if w ≠ 0 ∧ e.Permitted r then r else e.eval

theorem pick_zero (e : FExpr fmt) : e.pick 0 = e.eval := by simp [pick]

theorem pick_permitted {e : FExpr fmt} (h : e.Fits) (w : BitVec fmt.width) : e.Permitted (e.pick w) := by
  unfold pick
  dsimp only
  split
  · next hw => exact hw.2
  · exact permitted_eval h

/-- Every permitted result is a pick. -/
theorem exists_pick {e : FExpr fmt} {r : Float fmt} (h : e.Permitted r) : ∃ w, e.pick w = r := by
  refine ⟨e.eval.bits ^^^ r.bits, ?_⟩
  unfold pick
  have hr : (⟨e.eval.bits ^^^ (e.eval.bits ^^^ r.bits)⟩ : Float fmt) = r := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  simp only [hr]
  split
  · rfl
  · next hn =>
    have hw : e.eval.bits ^^^ r.bits = 0 := Decidable.byContradiction fun hw => hn ⟨hw, h⟩
    exact congrArg Float.mk (BitVec.xor_eq_zero_iff.mp hw)

end FExpr

/-- The value of a flagged operation: its expression, unless a NaN or an infinity can occur. -/
def Float.fastFit (e : FExpr fmt) : Result (FExpr fmt) := if e.Fits then pure e else throw .illegal

/-- `add_optimized`. -/
def Float.fastAdd (a b : FExpr fmt) : Result (FExpr fmt) := Float.fastFit (.add a b)

/-- `sub_optimized`. -/
def Float.fastSub (a b : FExpr fmt) : Result (FExpr fmt) := Float.fastFit (.sub a b)

/-- `mul_optimized`. -/
def Float.fastMul (a b : FExpr fmt) : Result (FExpr fmt) := Float.fastFit (.mul a b)

/-- `neg_optimized`. -/
def Float.fastNeg (a : FExpr fmt) : Result (FExpr fmt) := Float.fastFit (.neg a)

/-- One use of the value `e` outside its region. Two words cover the widest format. -/
def Float.fastObserve (e : FExpr fmt) : MemM (Float fmt) := do
  let lo ← arbitraryWord
  let hi ← arbitraryWord
  pure (e.pick ((hi ++ lo).setWidth fmt.width))

/-- `cmp_*_optimized` with the strict comparison `op`: a use of both operands. -/
def Float.fastCmp (op : Float fmt → Float fmt → Bool) (a b : FExpr fmt) : MemM Bool := do
  let a ← Float.fastFit a
  let b ← Float.fastFit b
  let x ← Float.fastObserve a
  let y ← Float.fastObserve b
  pure (op x y)

theorem Float.fastFit_ok {e : FExpr fmt} (h : e.Fits) : Float.fastFit e = pure e := by
  simp [Float.fastFit, h]

/-- A NaN or infinite operand is `.illegal`. -/
theorem Float.fastFit_of_not_finite {e : FExpr fmt} (h : e.finite = false) :
    Float.fastFit e = throw .illegal := by simp [Float.fastFit, FExpr.Fits, h]

theorem Float.fastObserve_run (e : FExpr fmt) (m : Mem) :
    (Float.fastObserve e).run m = pure
      (e.pick ((m.arbitrary.getD (m.arbitraryNext + 1) 0 ++ m.arbitrary.getD m.arbitraryNext 0).setWidth
        fmt.width), { m with arbitraryNext := m.arbitraryNext + 2 }) := rfl

/-- **The strict oracle.** Without words a use sees the strict IEEE result. -/
theorem Float.fastObserve_strict (e : FExpr fmt) (m : Mem) (h : m.arbitrary = #[]) :
    (Float.fastObserve e).run m = pure (e.eval, { m with arbitraryNext := m.arbitraryNext + 2 }) := by
  rw [Float.fastObserve_run, h, ← e.pick_zero]
  simp

/-- **Every permitted result is a run**, from every memory, for some words of the oracle. -/
theorem Float.fastObserve_complete {e : FExpr fmt} {r : Float fmt} (h : e.Permitted r) (m : Mem) :
    ∃ ws, (Float.fastObserve e).run { m with arbitrary := ws } =
      pure (r, { m with arbitrary := ws, arbitraryNext := m.arbitraryNext + 2 }) := by
  obtain ⟨w, rfl⟩ := FExpr.exists_pick h
  refine ⟨((Array.replicate m.arbitraryNext 0).push (w.setWidth 64)).push ((w >>> 64).setWidth 64), ?_⟩
  rw [Float.fastObserve_run]
  have hw : (((w >>> 64).setWidth 64 : BitVec 64) ++ (w.setWidth 64 : BitVec 64)).setWidth fmt.width = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : fmt.width ≤ 128 := by cases fmt <;> decide
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, hi, decide_true,
      Bool.true_and]
    split
    · next h => simp [h]
    · next h => simp [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  have h0 : (((Array.replicate m.arbitraryNext (0 : BitVec 64)).push (w.setWidth 64)).push
      ((w >>> 64).setWidth 64)).getD m.arbitraryNext 0 = w.setWidth 64 := by
    simp [Array.getElem?_push, Array.getElem_push]
  have h1 : (((Array.replicate m.arbitraryNext (0 : BitVec 64)).push (w.setWidth 64)).push
      ((w >>> 64).setWidth 64)).getD (m.arbitraryNext + 1) 0 = (w >>> 64).setWidth 64 := by
    simp [Array.getElem_push]
  dsimp only
  rw [h0, h1, hw]

end Zig
