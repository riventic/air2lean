import ZigLean.Float.FastLemmas

/-!
# The expression of a flagged dot product (F03)

`FExpr.dot x y n` is the expression that `s += x * y` builds in `n` iterations from `+0` under
`@setFloatMode(.optimized)`. It is one program order; a `Permitted` result of it is what the
compiled code may return for every association, commutation and contraction (`ZigLean/Float/Fast.lean`).

* `dot_fits`, `dot_step`: every operation of the loop fits if the whole expression does.
* `dot_fits_of_le`: it does for items of magnitude at most `W`, unless `n·W²` nears the overflow bound.
* `dot_error`: the envelope in numbers: a permitted result is within
  `((1 + u)^2n - 1)·Σ |xᵢ|·|yᵢ|` plus the underflow part of `Σ xᵢ·yᵢ`.
-/

namespace Zig.FExpr

variable {fmt : FloatFmt} {x y : Nat → Float fmt}

/-- The expression of the first `n` iterations. -/
def dot (x y : Nat → Float fmt) : Nat → FExpr fmt
  | 0 => .leaf (Float.zero false)
  | n + 1 => .add (dot x y n) (.mul (.leaf (x n)) (.leaf (y n)))

/-- Every prefix fits if the whole sum does. -/
theorem dot_fits {n k : Nat} (h : (dot x y n).Fits) (hk : k ≤ n) : (dot x y k).Fits := by
  induction n with
  | zero => rwa [Nat.le_zero.mp hk]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact ih (Fits.add h).1 (by omega)
    · exact h

/-- Each operation of the loop fits if the whole sum does. -/
theorem dot_step {n : Nat} (h : (dot x y n).Fits) :
    (∀ k, k < n → (FExpr.add (dot x y k) (.mul (.leaf (x k)) (.leaf (y k)))).Fits) ∧
      ∀ k, k < n → (FExpr.mul (.leaf (x k)) (.leaf (y k))).Fits :=
  have hadd k (hk : k < n) := dot_fits (k := k + 1) h hk
  ⟨hadd, fun k hk => (Fits.add (hadd k hk)).2⟩

theorem dot_divides (n : Nat) : (dot x y n).divides = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, divides, ih]

/-- What the envelope of `dot` is made of, for finite items of magnitude at most `W`. -/
theorem dot_sums {a b : Nat → Rat} {W : Rat} {n : Nat} (hW : 1 ≤ W)
    (hx : ∀ i, i < n → (x i).toRat? = some (a i) ∧ -W ≤ a i ∧ a i ≤ W)
    (hy : ∀ i, i < n → (y i).toRat? = some (b i) ∧ -W ≤ b i ∧ b i ≤ W) :
    (dot x y n).finite = true ∧ (dot x y n).size = 2 * n ∧
      (dot x y n).real = ratSum (fun i => a i * b i) n ∧
      (dot x y n).abs = ratSum (fun i => (a i).abs * (b i).abs) n ∧
      (dot x y n).abs1 ≤ 1 + n * (W * W) := by
  have hz : (Float.zero false : Float fmt).toRat? = some 0 := by
    simp [Float.toRat?, classify_zero, finiteToRat_zero]
  have fin : ∀ {x : Float fmt} {v : Rat}, x.toRat? = some v → x.isFinite = true := by
    intro x v h
    obtain ⟨_, _, _, h, -⟩ := exists_finite_of_toRat? h
    simp [Zig.Float.isFinite, h]
  have wt : ∀ v : Rat, -W ≤ v → v ≤ W → weight v ≤ W ∧ 0 ≤ weight v := by
    intro v h1 h2
    have := (weight_bounds v).2
    refine ⟨?_, by grind⟩
    unfold weight
    rcases Rat.le_total (a := 0) (b := v) with h | h
    · rw [Rat.abs_of_nonneg h]; split <;> assumption
    · rw [Rat.abs_of_nonpos h]; split <;> grind
  induction n with
  | zero =>
    simp only [dot, finite, size, real, abs, abs1, leafVal, hz, fin hz, ratSum, Option.getD_some,
      show weight 0 = 1 by decide +kernel]
    exact ⟨by trivial, by trivial, by trivial, by decide +kernel, by grind⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
    obtain ⟨hxn, x1, x2⟩ := hx n (by omega)
    obtain ⟨hyn, y1, y2⟩ := hy n (by omega)
    obtain ⟨wx, wx0⟩ := wt _ x1 x2
    obtain ⟨wy, wy0⟩ := wt _ y1 y2
    have hp := Rat.mul_le_mul_of_nonneg_right wx wy0
    have hp' := Rat.mul_le_mul_of_nonneg_left wy (show 0 ≤ W by grind)
    simp only [dot, finite, size, real, abs, abs1, leafVal, hxn, hyn, Option.getD_some, h1, h2, h3, h4,
      fin hxn, fin hyn, ratSum]
    refine ⟨by trivial, by omega, by trivial, by trivial, ?_⟩
    push_cast
    grind

/-- The sum fits if `n` products of items of magnitude at most `W` stay below the overflow bound. -/
theorem dot_fits_of_le {a b : Nat → Rat} {W : Rat} {n : Nat} (hW : 1 ≤ W)
    (hx : ∀ i, i < n → (x i).toRat? = some (a i) ∧ -W ≤ a i ∧ a i ≤ W)
    (hy : ∀ i, i < n → (y i).toRat? = some (b i) ∧ -W ≤ b i ∧ b i ≤ W)
    (hov : ((1 + fmt.unitRoundoff) * (1 + fmt.underflowError)) ^ (2 * n) * (1 + n * (W * W)) < fmt.overflowBound) :
    (dot x y n).Fits := by
  obtain ⟨h1, h2, -, -, h5⟩ := dot_sums hW hx hy
  have hu := FloatFmt.unitRoundoff_pos fmt
  have hη := FloatFmt.underflowError_pos fmt
  have hρ : 0 < (1 + fmt.unitRoundoff) * (1 + fmt.underflowError) := Rat.mul_pos (by grind) (by grind)
  refine ⟨h1, .inr ?_, .inl (dot_divides n)⟩
  have := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt (Rat.pow_pos (n := 2 * n) hρ))
  rw [h2]
  grind

/-- **The envelope in numbers**: every permitted result for `n` pairs of finite items of magnitude at most
`W`, whatever order the compiler adds in and whichever products it fuses. -/
theorem dot_error {a b : Nat → Rat} {W : Rat} {n : Nat} {r : Float fmt} (hW : 1 ≤ W)
    (hx : ∀ i, i < n → (x i).toRat? = some (a i) ∧ -W ≤ a i ∧ a i ≤ W)
    (hy : ∀ i, i < n → (y i).toRat? = some (b i) ∧ -W ≤ b i ∧ b i ≤ W) (h : (dot x y n).Permitted r) :
    ∃ q, r.toRat? = some q ∧ (q - ratSum (fun i => a i * b i) n).abs ≤
      ((1 + fmt.unitRoundoff) ^ (2 * n) - 1) * ratSum (fun i => (a i).abs * (b i).abs) n +
      (1 + fmt.unitRoundoff) ^ (2 * n) * ((1 + fmt.underflowError) ^ (2 * n) - 1) * (1 + n * (W * W)) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := dot_sums hW hx hy
  have hu := FloatFmt.unitRoundoff_pos fmt
  have hη := FloatFmt.underflowError_pos fmt
  obtain ⟨q, hq, e1, e2⟩ := h
  refine ⟨q, hq, ?_⟩
  have hk : 0 ≤ (1 + fmt.unitRoundoff) ^ (2 * n) * ((1 + fmt.underflowError) ^ (2 * n) - 1) := by
    have g1 := one_le_pow (ρ := 1 + fmt.unitRoundoff) (by grind) (2 * n)
    have g2 := one_le_pow (ρ := 1 + fmt.underflowError) (by grind) (2 * n)
    exact Rat.mul_nonneg (by grind) (by grind)
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 hk
  rw [err_eq, h2, h3, h4] at e1 e2
  rcases Rat.le_total (a := 0) (b := q - ratSum (fun i => a i * b i) n) with h0 | h0
  · rw [Rat.abs_of_nonneg h0]; grind
  · rw [Rat.abs_of_nonpos h0]; grind

end Zig.FExpr
