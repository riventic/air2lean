import ZigLean.Float.FastOpsLemmas

/-!
# F03 design audit: kernel-checked counterexamples and their answers

`docs/architecture-audit/2026-12-08-f03-envelope.md`. E1 and E2 concern the design first approved
in `docs/research/F03.md`; the sections "answered" show that the model in `ZigLean/Float/Fast.lean`
and `ZigLean/Float/FastOps.lean` does not have the defect. E3 is a condition on the translator, which
rejects every `*_optimized` tag today. Untrusted by design, like every file under
`tests/roadmap/architecture-audit/`. The full build elaborates this file (scripts/lean-deps.py).

* **E1 (the envelope's underflow term).** The design requires the strict IEEE result to be a
  `Permitted` result, with `|r - real e| ≤ gamma(size e) * abs e` "plus the underflow term".
  Read as F06's per-operation absolute term (`size e · η`), the strict result of
  `(x * x) * z` for `x = 2^-540`, `z = 2^1000` (f64) lies outside it: the inner product underflows
  to `+0`, so the strict result is `0`, while `real e = abs e = 2^-80`. Any underflow term of the
  form `c · η` with `c < 2^995` fails the same way: an underflowed product is scaled by the
  magnitude of the factors it later meets.
* **E2 (`@[irreducible]` is no fence).** The design keeps proofs inside the envelope by marking
  each `fast.*` wrapper `@[irreducible]` over the strict operation. `unfold` (the equation lemma)
  still reaches the strict result, so a kernel-checked theorem about the model of a fast-mode
  function can state the strict value. For the probe's `fma_shape` (`a * b + c`,
  `tests/roadmap/fast-math/probe.zig`) that value is `+0`; every ReleaseSafe/ReleaseFast record
  of `tests/roadmap/fast-math/records` has `0xbc90000000000000` (`-2^-54`) natively.
* **E3 (a region does not end at a store or a return).** The compiler forwards a stored value to its
  load and inlines calls, so a flagged value that comes back as a leaf still belongs to its region.
  A sum of eight ones, stored, loaded and added to `2^53`: adding the ones to `2^53` one by one gives
  `2^53` natively, which no pick of the stored value explains (`split_region`), although it is permitted
  for the whole region (`whole_region`).
* **E4 (nor at a strict operation).** LLVM folds a flagged operation with an unflagged operand if only
  the root has the flag, so the result of a strict operation is no leaf that native code respects
  (`strict_operand`, `strict_sqrt_operand`).
* **E5 (a quotient is an estimate).** Statements about flagged quotients, conversions and reductions that look
  safe and are false: one rounding per quotient (`quotient_estimate`), a finite strict result as premise
  (`quotient_range`, `quotient_merge`, `quotient_cancels`), the integer of an exact quotient
  (`quotient_trunc`, `to_int_either`), the order of the lanes (`reduce_order`).
* **E6 (a flagged compare chooses between equal values).** LLVM takes `nsz` from the compare for a select, so
  the program may go on with the zero of the other sign (`select_other_zero`), also when both compared zeros
  have the same sign (`select_same_sign`). The model is `.illegal` for a compare of two possible zeros.
* **E7 (a flagged remainder by a power of two is no operation on one float).** LLVM computes it as
  `a - trunc(a / y)·y` with the flags on each step, and the two uses of `a` may see different floats. So
  `@rem(a / 3.0 - 1.0, 8.0)` is `8.0` natively for `a = 51`, which is the remainder of no float (`rem_below`).
  The model has that expression as a second way (`rem_two_uses`).
-/

namespace Zig.F03Audit

/-- An f64 from its bits. -/
def f64 (bits : Nat) : Float .f64 := Float.ofBits (BitVec.ofNat 64 bits)

/-! ## E1 -/

def x : Float .f64 := f64 (483 * 2 ^ 52)   -- 2^-540
def z : Float .f64 := f64 (2023 * 2 ^ 52)  -- 2^1000

theorem x_val : x.toRat? = some ((2 : Rat) ^ (-540 : Int)) := by decide +kernel
theorem z_val : z.toRat? = some ((2 : Rat) ^ (1000 : Int)) := by decide +kernel

/-- Strict `(x * x) * z`: the inner product underflows to `+0`, the result is `0`. -/
theorem strict_left : (Float.mul (Float.mul x x) z).toRat? = some 0 := by decide +kernel

/-- The reassociation `x * (x * z)` is exact: `2^-80`. -/
theorem strict_right :
    (Float.mul x (Float.mul x z)).toRat? = some ((2 : Rat) ^ (-80 : Int)) := by
  decide +kernel

/-- The per-operation reading of the envelope, `|r - real e| ≤ gamma 2 · abs e + 2 · η` for
`e = (x * x) * z` (`real e = abs e = 2^-80`, `size e = 2`), excludes the strict result `0`. -/
theorem strict_outside_envelope :
    let u := FloatFmt.unitRoundoff .f64
    ¬ ((2 : Rat) ^ (-80 : Int) - 0 ≤
        2 * u / (1 - 2 * u) * (2 : Rat) ^ (-80 : Int) + 2 * FloatFmt.underflowError .f64) := by
  decide +kernel

/-! ### E1 answered -/

def underflowing : FExpr .f64 := .mul (.mul (.leaf x) (.leaf x)) (.leaf z)

theorem underflowing_fits : underflowing.Fits := by decide +kernel

/-- The strict result `0` is inside the envelope: its underflow term is scaled by `z`. -/
theorem strict_permitted : underflowing.Permitted (Float.mul (Float.mul x x) z) :=
  FExpr.permitted_eval underflowing_fits

/-- So is the exact result of the reassociation. -/
theorem reassociated_permitted : underflowing.Permitted (Float.mul x (Float.mul x z)) :=
  (FExpr.Rearranged.mulAssoc (.leaf x) (.leaf x) (.leaf z)).permitted underflowing_fits
    (.mul (.leaf x) (.mul (.leaf x) (.leaf z)))

/-- `abs e` does not bound the partial results of every association, so it cannot decide overflow:
for `a = b = 2^1000`, `c = 2^-1000` it is `2^1000` for `(a·c)·b`, whose product `a·b` overflows. The
model's guard is about `abs1` and rejects the expression. -/
theorem abs_misses_overflow :
    let c := f64 (23 * 2 ^ 52)  -- 2^-1000
    let e : FExpr .f64 := .mul (.mul (.leaf z) (.leaf c)) (.leaf z)
    e.abs = (2 : Rat) ^ (1000 : Int) ∧ (Float.mul z z).isInf = true ∧ ¬ e.Fits := by
  decide +kernel

/-! ## E2 -/

/-- A wrapper as the design states it: the strict operation, `@[irreducible]`. -/
@[irreducible] def fastMul (a b : Float .f64) : Float .f64 := Float.mul a b
@[irreducible] def fastAdd (a b : Float .f64) : Float .f64 := Float.add a b

def a : Float .f64 := f64 0x3ff0000002000000  -- 1 + 2^-27
def b : Float .f64 := f64 0x3feffffffc000000  -- 1 - 2^-27
def c : Float .f64 := f64 0xbff0000000000000  -- -1

/-- The model of `fma_shape` through the irreducible wrappers is `+0`; natively it is `-2^-54`. -/
theorem fma_shape_through_wrappers : fastAdd (fastMul a b) c = f64 0 := by
  unfold fastAdd fastMul; decide +kernel

/-! ### E2 answered -/

/-- `fma_shape` in the model: `a * b + c`, both operations flagged, returned. -/
def fmaShape (a b c : Float .f64) : MemM (Float .f64) := do
  let i3 ← (StateT.lift (Float.fastMul (.leaf a) (.leaf b)) : MemM (FExpr .f64))
  let i4 ← (StateT.lift (Float.fastAdd i3 (.leaf c)) : MemM (FExpr .f64))
  Float.fastObserve i4

/-- `-2^-54`, the native result. -/
def native : Float .f64 := f64 0xbc90000000000000

theorem fmaShape_run (m : Mem) : (fmaShape a b c).run m =
    (Float.fastObserve (.add (.mul (.leaf a) (.leaf b)) (.leaf c))).run m := by
  have h1 : Float.fastMul (.leaf a) (.leaf b) = pure (.mul (.leaf a) (.leaf b)) :=
    Float.fastFit_ok (by decide +kernel)
  have h2 : Float.fastAdd (.mul (.leaf a) (.leaf b)) (.leaf c) =
      pure (.add (.mul (.leaf a) (.leaf b)) (.leaf c)) := Float.fastFit_ok (by decide +kernel)
  have lift_bind : ∀ (e : FExpr .f64) (f : FExpr .f64 → MemM (Float .f64)),
      ((StateT.lift (pure e : Result _) : MemM (FExpr .f64)) >>= f) = f e := fun _ _ => rfl
  unfold fmaShape
  rw [h1, lift_bind, h2, lift_bind]

/-- The strict oracle runs the model to the strict result … -/
theorem fmaShape_strict (m : Mem) (h : m.arbitrary = #[]) :
    (fmaShape a b c).run m = pure (f64 0, { m with arbitraryNext := m.arbitraryNext + 2 }) := by
  have he : (FExpr.add (.mul (.leaf a) (.leaf b)) (.leaf c)).eval = f64 0 := by decide +kernel
  rw [fmaShape_run, Float.fastObserve_strict _ m h, he]

/-- … the native result is a run too, from every memory for some words … -/
theorem fmaShape_native (m : Mem) : ∃ ws, (fmaShape a b c).run { m with arbitrary := ws } =
    pure (native, { m with arbitrary := ws, arbitraryNext := m.arbitraryNext + 2 }) := by
  obtain ⟨ws, h⟩ := Float.fastObserve_complete (r := native)
    (e := .add (.mul (.leaf a) (.leaf b)) (.leaf c)) (by decide +kernel) m
  exact ⟨ws, (fmaShape_run _).trans h⟩

/-- … so the strict value is **not** a theorem about the model: the statement for every oracle is
refuted by the native result, whatever tactic would prove it. -/
theorem fmaShape_strict_not_provable :
    ¬ ∀ (m : Mem) r m', (fmaShape a b c).run m = pure (r, m') → r = f64 0 := by
  intro h
  obtain ⟨ws, hr⟩ := fmaShape_native {}
  exact absurd (h _ _ _ hr) (by decide +kernel)

/-! ## E3 -/

def one : Float .f64 := f64 0x3ff0000000000000
def big : Float .f64 := f64 (1076 * 2 ^ 52)  -- 2^53

/-- The sum of `n + 1` ones, added to `start` one by one. -/
def ones (start : FExpr .f64) : Nat → FExpr .f64
  | 0 => start
  | n + 1 => .add (ones start n) (.leaf one)

/-- One region: `1 + … + 1 + 2^53` (eight ones) may be computed as `((2^53 + 1) + 1) + …`, whose every
step rounds back to `2^53`. -/
theorem whole_region : (FExpr.add (ones (.leaf one) 7) (.leaf big)).Permitted big ∧
    (ones (.leaf big) 8).eval = big := by
  decide +kernel

theorem ones_real : (ones (.leaf one) 7).real = 8 ∧ (ones (.leaf one) 7).err ≤ 1 := by decide +kernel

/-- The region cut at a store or a return: no permitted value `r` of the ones, added to `2^53` as a
leaf, permits `2^53`. -/
theorem split_region (r : Float .f64) (h : (ones (.leaf one) 7).Permitted r) :
    ¬ (FExpr.add (.leaf r) (.leaf big)).Permitted big := by
  obtain ⟨q, hq, h1, h2⟩ := h
  rintro ⟨q', hq', -, h4⟩
  obtain ⟨hr, he⟩ := ones_real
  have hbig : big.toRat? = some ((2 : Rat) ^ 53) := by decide +kernel
  rw [hbig] at hq'
  cases hq'
  have hu : FloatFmt.f64.unitRoundoff * (2 : Rat) ^ 53 = 1 := by decide +kernel
  have hu' : FloatFmt.f64.unitRoundoff ≤ 1 / 100 := by decide +kernel
  have hη : FloatFmt.f64.underflowError * (2 : Rat) ^ 53 ≤ 1 / 100 := by decide +kernel
  have hη' : FloatFmt.f64.underflowError ≤ 1 / 100 := by decide +kernel
  have h0 := FloatFmt.unitRoundoff_pos .f64
  have h0' := FloatFmt.underflowError_pos .f64
  have h53 : Rat.abs ((2 : Rat) ^ 53) = (2 : Rat) ^ 53 ∧ ¬ (2 : Rat) ^ 53 ≤ 1 := by decide +kernel
  have hqa : q.abs = q := Rat.abs_of_nonneg (by grind)
  rw [FExpr.err_eq] at h4
  simp only [FExpr.real, FExpr.abs, FExpr.abs1, FExpr.size, FExpr.leafVal, FExpr.weight, hq, hbig,
    Option.getD_some, h53.1, h53.2, hqa, show ¬ q ≤ 1 by grind, ite_false] at h4
  -- `q ≤ u·(q + 2^53) + (1 + u)·η·(q + 2^53)` with `7 ≤ q ≤ 9`.
  generalize FloatFmt.f64.unitRoundoff = u at *
  generalize FloatFmt.f64.underflowError = η at *
  generalize (2 : Rat) ^ 53 = B at *
  have k1 := Rat.mul_le_mul_of_nonneg_right hu' (show 0 ≤ q by grind)
  have k2 := Rat.mul_le_mul_of_nonneg_right hη' (show 0 ≤ q by grind)
  have k3 : 0 ≤ η * (q + B) := Rat.mul_nonneg (by grind) (by grind)
  have k4 := Rat.mul_le_mul_of_nonneg_right hu' k3
  grind

/-! ## E4 -/

/-- `(x * 0.1) * 0.7` with a **strict** first product and a flagged second one. The strict result
enters the region as a leaf; natively the two are one product `x * 0.06999999999999999`
(`tests/roadmap/fast-math`, case `strict_mul`), and its result is outside the envelope of the leaf. -/
theorem strict_operand :
    let x := f64 0x3fd804e45d4fb8c5
    let t := Float.mul x (f64 0x3fb999999999999a)
    let e : FExpr .f64 := .mul (.leaf t) (.leaf (f64 0x3fe6666666666666))
    e.Fits ∧ Float.mul x (f64 0x3fb1eb851eb851eb) = f64 0x3f9ae6c254075e4c ∧
      ¬ e.Permitted (f64 0x3f9ae6c254075e4c) := by
  decide +kernel

/-- `s * s` for the strict `s = @sqrt(x)` is natively `x` (case `strict_sqrt`), two units off the
square of the rounded root. -/
theorem strict_sqrt_operand :
    let x := f64 0x3ff0000000000001
    let e : FExpr .f64 := .mul (.leaf (Float.sqrt x)) (.leaf (Float.sqrt x))
    e.Fits ∧ e.eval = one ∧ ¬ e.Permitted x := by
  decide +kernel

/-! ## E5: quotients -/

/-- An f32 from its bits. -/
def f32 (bits : Nat) : Float .f32 := Float.ofBits (BitVec.ofNat 32 bits)

/-- **One flagged f32 quotient is not one rounding, nor four.** For `x / y` an estimate `e` of `1 / y` within
`rcpps`'s bound and LLVM's Newton step give `w`, more than four roundings off. The model's five permit it. -/
theorem quotient_estimate :
    let x := f32 0x3f814706
    let y := f32 0x3f810e40
    let e := f32 0x3f7dd01f
    let q₀ := x.mul e
    let w := q₀.add (e.mul (x.sub (y.mul q₀)))
    let q := FExpr.leafVal x * (FExpr.leafVal y)⁻¹
    let u := FloatFmt.unitRoundoff .f32
    (FExpr.leafVal e * FExpr.leafVal y - 1).abs ≤ 3 / 8192 ∧ w = f32 0x3f80384d ∧
      ¬ (FExpr.leafVal w - q).abs ≤ ((1 + u) ^ 4 - 1) * q ∧ (FExpr.div (.leaf x) (.leaf y)).Permitted w := by
  decide +kernel

/-- **A finite strict quotient is no reason to accept a flagged one.** On x86_64, for `x = 2^127` and
`y = 1.5·2^126` the reciprocal is subnormal, `rcpps` gives 0 and the vector quotient is 0, not `4/3`; for
`y = 2^-127` the estimate is infinite and the quotient NaN (`tests/roadmap/fast-math`, case `f32x4_div`). -/
theorem quotient_range :
    ((f32 0x7f000000).div (f32 0x7ec00000)).isFinite = true ∧
      ¬ (FExpr.div (.leaf (f32 0x7f000000)) (.leaf (f32 0x7ec00000))).Fits ∧
      ((f32 0x3f800000).div (f32 0x00400000)).isFinite = true ∧
      ¬ (FExpr.div (.leaf (f32 0x3f800000)) (.leaf (f32 0x00400000))).Fits := by
  decide +kernel

/-- **Divisors are multiplied first**: `x / y / z` is `2^-200` as written, but `y·z` overflows and
`x / (y·z)` is 0. -/
theorem quotient_merge :
    let x := z                       -- 2^1000
    let y := f64 (1623 * 2 ^ 52)     -- 2^600
    ((x.div y).div y).toRat? = some ((2 : Rat) ^ (-200 : Int)) ∧ x.div (y.mul y) = f64 0 ∧
      ¬ (FExpr.div (.div (.leaf x) (.leaf y)) (.leaf y)).Fits := by
  decide +kernel

/-- **A divisor may cancel**: `1 / ((1 + 2^-53) - 1)` is infinite as written, `2^53` exactly. A bound on the
leaves is no premise for it; `Conditioned` rejects it. -/
theorem quotient_cancels :
    let t := f64 (970 * 2 ^ 52)      -- 2^-53
    let d : FExpr .f64 := .sub (.add (.leaf one) (.leaf t)) (.leaf one)
    d.Fits ∧ d.real = (2 : Rat) ^ (-53 : Int) ∧ (one.div d.eval).isInf = true ∧
      ¬ (FExpr.div (.leaf one) d).Fits := by
  decide +kernel

/-- **An exact quotient stays an estimate**: `x / 49` for `x = 49` is natively `x·(1 / 49)`, just below 1, and
truncates to 0. So `@divTrunc(49, 49) = 1` is no theorem about flagged code. -/
theorem quotient_trunc :
    let x := f64 0x4048800000000000
    let r := x.mul (one.div x)
    r = f64 0x3fefffffffffffff ∧ (FExpr.div (.leaf x) (.leaf x)).Fits ∧
      (FExpr.div (.leaf x) (.leaf x)).Permitted r ∧ r.trunc = f64 0 ∧ (x.div x).trunc = one := by
  decide +kernel

/-- **`@intFromFloat` may see either neighbour**: `(0.1 + 0.7)·10` is just below 8 as written and 8 after
distribution. Both are permitted, so the integer is 7 or 8. -/
theorem to_int_either :
    let e : FExpr .f64 := .mul (.add (.leaf (f64 0x3fb999999999999a)) (.leaf (f64 0x3fe6666666666666)))
      (.leaf (f64 0x4024000000000000))
    e.Fits ∧ e.eval = f64 0x401fffffffffffff ∧ e.Permitted e.eval ∧ e.Permitted (f64 0x4020000000000000) ∧
      e.eval.truncated = 7 ∧ (f64 0x4020000000000000).truncated = 8 := by
  decide +kernel

/-- **The order of a sum of lanes is free**: `2^53 + 1 + 1 + 1` lane by lane is `2^53`, in pairs it is
`2^53 + 2`. Neither is the exact value, both are permitted. -/
theorem reduce_order :
    let e : FExpr .f64 := [one, one, one].foldl (fun s x => .add s (.leaf x)) (.leaf big)
    let r := (big.add one).add (one.add one)
    e.Fits ∧ e.eval = big ∧ e.Permitted big ∧ r ≠ big ∧ e.Permitted r := by
  decide +kernel

/-! ## E6 -/

def pz : Float .f64 := f64 0
def nz : Float .f64 := f64 0x8000000000000000

/-- `if (x < y) x else y` for `x = -0.0`, `y = +0.0`: every use of the operands compares as not less, so the
program selects `+0.0`. Native code on aarch64 (a minimum instruction) returns `-0.0`. -/
theorem select_other_zero {s t : Float .f64} (hs : (FExpr.leaf nz).Permitted s) (ht : (FExpr.leaf pz).Permitted t) :
    s.lt t = false ∧ nz ≠ pz := by
  refine ⟨?_, by decide +kernel⟩
  have h1 := hs.of_leaf (q := 0) (by decide +kernel)
  have h2 := ht.of_leaf (q := 0) (by decide +kernel)
  rw [lt_of_toRat h1 h2]
  decide

/-- `if (x > 0) x else -0.0` for `x = +0.0` compares two zeros of one sign, and Zig 0.14.1 and 0.15.2 return
`+0.0` for the selected `-0.0`. So a guard against zeros of different sign is not enough. -/
theorem select_same_sign : pz.gt pz = false ∧ nz ≠ pz := by decide +kernel

/-- Answered: a compare of two zeros is `.illegal`, whatever their signs and the oracle. -/
theorem select_illegal (op : Float .f64 → Float .f64 → Bool) (m : Mem) :
    ∀ x ∈ [pz, nz], ∀ y ∈ [pz, nz], (Float.fastCmp op (.leaf x) (.leaf y)).run m = throw .illegal := by
  have h : ∀ x ∈ [pz, nz], (FExpr.leaf x).Fits ∧ (FExpr.leaf x).real.abs ≤ (FExpr.leaf x).err := by
    decide +kernel
  intro x hx y hy
  unfold Float.fastCmp
  rw [Float.fastFit_ok (h x hx).1, Float.fastFit_ok (h y hy).1]
  exact congrArg (StateT.run · m) (ite_eq_left (⟨(h x hx).2, (h y hy).2⟩ : (FExpr.leaf x).BothZero (.leaf y)))

/-! ## E7 -/

def three : Float .f64 := f64 0x4008000000000000
def eight : Float .f64 := f64 0x4020000000000000

/-- `51 / 3 - 1`. -/
def sixteen : FExpr .f64 := .sub (.div (.leaf (f64 0x4049800000000000)) (.leaf three)) (.leaf one)

/-- A remainder by 8 is never 8: the statement of MTH-09 as first approved, "an operation on one such float for
each operand", excludes the native result. -/
theorem rem_below {x : Float .f64} {q : Rat} (hx : x.toRat? = some q) : (x.rem eight).toRat? ≠ some 8 := by
  rw [toRat?_rem hx (show eight.toRat? = some 8 by decide +kernel) (by decide)]
  intro h
  have h := Option.some.inj h
  have hd : (8 : Rat) * (q / 8) = q := by grind
  have h1 := truncRat_bounds (q / 8)
  grind

/-- Answered: `8.0` is a result of `sixteen - 1·8`, where 1 truncates a permitted quotient of `sixteen` by 8. -/
theorem rem_two_uses :
    let q := f64 0x3fffffffffffffff    -- 2 - 2^-52
    sixteen.Fits ∧ eight.isPow2 = true ∧ (FExpr.div sixteen (.leaf eight)).Permitted q ∧ q.trunc = one ∧
      (FExpr.sub sixteen (.mul (.leaf q.trunc) (.leaf eight))).Permitted eight := by
  decide +kernel

end Zig.F03Audit
