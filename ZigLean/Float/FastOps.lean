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

/-- `div_float_optimized`. -/
def Float.fastDiv (a b : FExpr fmt) : Result (FExpr fmt) := Float.fastFit (.div a b)

/-- One use of the value `e` outside its region. Two words cover the widest format. -/
def Float.fastObserve (e : FExpr fmt) : MemM (Float fmt) := do
  let lo ← arbitraryWord
  let hi ← arbitraryWord
  pure (e.pick ((hi ++ lo).setWidth fmt.width))

/-! ## Operations that are no rewriting step

LLVM rewrites a flagged rounding to an integer, remainder, minimum or maximum only by its value. Such an
operation is a use of its operands, and its result is a new leaf: **one** float for all its uses. A
compiler that computed the operation twice from differently rounded operands would break that, so the
translator step must admit such a result only with one use (docs/research/F03.md §Recommendation). -/

/-- A flagged quotient, rounded to an integer by `f`. -/
def Float.fastDivRound (f : Float fmt → Float fmt) (a b : FExpr fmt) : MemM (FExpr fmt) := do
  let e ← Float.fastDiv a b
  let q ← Float.fastObserve e
  pure (.leaf (f q))

/-- `div_trunc_optimized`. -/
def Float.fastDivTrunc (a b : FExpr fmt) : MemM (FExpr fmt) := Float.fastDivRound Float.trunc a b

/-- `div_floor_optimized`. -/
def Float.fastDivFloor (a b : FExpr fmt) : MemM (FExpr fmt) := Float.fastDivRound Float.floor a b

/-- `div_ceil_optimized` (Zig 0.17.1). -/
def Float.fastDivCeil (a b : FExpr fmt) : MemM (FExpr fmt) := Float.fastDivRound Float.ceil a b

/-- `div_exact_optimized` is the flagged quotient itself (LLVM backend). `.illegal` unless the quotient of
the operands is exact, as for the strict `Float.divExactChk`. -/
def Float.fastDivExact (a b : FExpr fmt) : MemM (FExpr fmt) := do
  let e ← Float.fastDiv a b
  let x ← Float.fastObserve a
  let y ← Float.fastObserve b
  if Float.exactQuotient x y (x.div y) then pure e else throw .illegal

/-- The remainder of one use of each operand; `.illegal` for a zero divisor, whose remainder is NaN. -/
def Float.fastRemPick (a b : FExpr fmt) : MemM (Float fmt) := do
  let x ← Float.fastObserve a
  let y ← Float.fastObserve b
  if y.eq (Float.zero false) then throw .illegal else pure (x.rem y)

/-- `rem_optimized`. -/
def Float.fastRem (a b : FExpr fmt) : MemM (FExpr fmt) := do
  let a ← Float.fastFit a
  let b ← Float.fastFit b
  pure (.leaf (← Float.fastRemPick a b))

/-- `mod_optimized` on the LLVM backend: `a < 0 ? rem(rem(a, b) + b, b) : rem(a, b)`, all flagged. Each
operand is used again at each place. The self-hosted x86_64 backend computes another function
(`Float.modAddOnce`), which this one does not cover. -/
def Float.fastMod (a b : FExpr fmt) : MemM (FExpr fmt) := do
  let a ← Float.fastFit a
  let b ← Float.fastFit b
  let r ← Float.fastRemPick a b
  if (← Float.fastObserve a).lt (Float.zero false) then
    let s ← Float.fastAdd (.leaf r) b
    pure (.leaf (← Float.fastRemPick s b))
  else pure (.leaf r)

/-- One step of `reduce_optimized` with `.Min`. -/
def Float.fastMin (a b : FExpr fmt) : MemM (FExpr fmt) := do
  let a ← Float.fastFit a
  let b ← Float.fastFit b
  let x ← Float.fastObserve a
  let y ← Float.fastObserve b
  pure (.leaf (x.min y))

/-- One step of `reduce_optimized` with `.Max`. -/
def Float.fastMax (a b : FExpr fmt) : MemM (FExpr fmt) := do
  let a ← Float.fastFit a
  let b ← Float.fastFit b
  let x ← Float.fastObserve a
  let y ← Float.fastObserve b
  pure (.leaf (x.max y))

/-- `reduce_optimized` with `.Add` over the lanes `e :: es`: the sum's expression, so every order. -/
def Float.fastReduceAdd (e : FExpr fmt) (es : List (FExpr fmt)) : Result (FExpr fmt) :=
  Float.fastFit (es.foldl .add e)

/-- `reduce_optimized` with `.Mul` over the lanes `e :: es`. -/
def Float.fastReduceMul (e : FExpr fmt) (es : List (FExpr fmt)) : Result (FExpr fmt) :=
  Float.fastFit (es.foldl .mul e)

/-- `reduce_optimized` with `.Min` over the lanes `e :: es`. A minimum of non-NaN floats has the same value
in every order. -/
def Float.fastReduceMin (e : FExpr fmt) (es : List (FExpr fmt)) : MemM (FExpr fmt) :=
  es.foldlM Float.fastMin e

/-- `reduce_optimized` with `.Max` over the lanes `e :: es`. -/
def Float.fastReduceMax (e : FExpr fmt) (es : List (FExpr fmt)) : MemM (FExpr fmt) :=
  es.foldlM Float.fastMax e

/-! ## `@intFromFloat` -/

/-- `int_from_float_optimized` to an `n`-bit integer, signed per `s`: a use of the operand. Out of range
is `.illegal` (`fptosi` has no flag and gives poison). -/
def Float.fastToInt (s : Bool) (n : Nat) (e : FExpr fmt) : MemM (BitVec n) := do
  let e ← Float.fastFit e
  let r ← Float.fastObserve e
  r.toInt s n false

/-- The value of a finite float, truncated toward zero. -/
def Float.truncated (x : Float fmt) : Int := truncRat (FExpr.leafVal x)

/-- `int_from_float_optimized_safe`: two flagged compares with the limits, then the conversion
(`Air/Legalize.zig`, `safeIntFromFloatBlockPayload`). The three uses may see different floats, so the
conversion can be `.illegal` after the checks passed. A limit that the format rounds to infinity (`2^31` in
`f16`) makes its compare poison: `.illegal`. -/
def Float.fastToIntSafe (s : Bool) (n : Nat) (e : FExpr fmt) : MemM (BitVec n) := do
  let e ← Float.fastFit e
  if (n : Int) - (if s then 1 else 0) > fmt.emax then throw .illegal
  let x ← Float.fastObserve e
  let y ← Float.fastObserve e
  if x.truncated < intLo s n ∨ y.truncated > intHi s n then throw .overflow
  Float.fastToInt s n e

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
