import ZigLean.Float.LibmMono

/-!
Certificates at concrete operands (`decide +kernel` evaluates a box), and contracts that native routines
do not have. Each theorem takes one recorded native result (a row of
`bounds.json`, of `mono.json`, or of `transcendental-probe/f128_via_f64.zig`) as a hypothesis on a routine
`f` and refutes the contract by a certificate, so no program can assume the contract of that routine without a
contradiction. `below` and `above` name the certified number between the exact value and the float `b`
that the result passes.
-/

open Zig

namespace LibmClient

/-- `sin 1 = 0.84147…`. -/
theorem sin_one : SinGe 1 (84147 / 100000) ∧ SinLe 1 (84148 / 100000) :=
  ⟨.of_corners 3 (by decide +kernel), .of_corners 3 (by decide +kernel)⟩

/-- `cos 1 = 0.54030…`. -/
theorem cos_one : CosGe 1 (54030 / 100000) ∧ CosLe 1 (54031 / 100000) :=
  ⟨.of_corners 3 (by decide +kernel), .of_corners 3 (by decide +kernel)⟩

/-- `tan 2 = -2.18503…`: past `π / 2` the cosine is negative. -/
theorem tan_two : TanGe 2 (-218504 / 100000) ∧ TanLe 2 (-218503 / 100000) :=
  ⟨.of_corners 4 (-1) (by decide +kernel), .of_corners 4 (-1) (by decide +kernel)⟩

/-- `sin (-22) = 0.00885…`: an operand far from zero needs a later box, but no multiple of `π`. -/
theorem sin_neg_22 : SinGe (-22) (885 / 100000) ∧ SinLe (-22) (886 / 100000) :=
  ⟨.of_corners 19 (by decide +kernel), .of_corners 19 (by decide +kernel)⟩

variable {fmt : FloatFmt} {op : LibmOp} {k : Nat} {f : Zig.Float fmt → Zig.Float fmt}

private theorem refute_below (x b : Zig.Float fmt) {q below d : Rat} (hc : op.Below q below)
    (hx : x.toRat? = some q ∧ b.toRat? = some d ∧ d ≤ below - fmt.slack k below)
    (hr : Zig.Float.le b (f x) = false) : ¬ LibmBound k op fmt f := fun B => by
  rw [(B x).ge q b below d hx.1 hx.2.1 hc hx.2.2] at hr
  exact absurd hr (by decide)

private theorem refute_above (x b : Zig.Float fmt) {q above d : Rat} (hc : op.Above q above)
    (hx : x.toRat? = some q ∧ b.toRat? = some d ∧ above + fmt.slack k above ≤ d)
    (hr : Zig.Float.le (f x) b = false) : ¬ LibmBound k op fmt f := fun B => by
  rw [(B x).le q b above d hx.1 hx.2.1 hc hx.2.2] at hr
  exact absurd hr (by decide)

/-! ## Exponentials and logarithms

An error of a few units needs an estimate `(1 + q / n) ^ n` with an index `n` that no kernel can expand. `sqrDown`
bounds it from below by squarings that round down. -/

/-- `x ^ (2 ^ k)`, rounded down to a multiple of `2 ^ -P` after each squaring. -/
private def sqrDown (P : Nat) : Nat → Rat → Rat
  | 0, x => x
  | k + 1, x => sqrDown P k ((x * x * 2 ^ P).floor / 2 ^ P)

private theorem sqrDown_le (P : Nat) : ∀ (k : Nat) {x : Rat}, 0 ≤ x → sqrDown P k x ≤ x ^ (2 ^ k)
  | 0, x, _ => by rw [sqrDown, Nat.pow_zero, Rat.pow_one]; exact Rat.le_refl
  | k + 1, x, hx => by
    have hP : (0 : Rat) < 2 ^ P := Rat.pow_pos (by decide)
    have hxx := Rat.mul_nonneg hx hx
    have hf : (0 : Rat) ≤ (x * x * 2 ^ P).floor := by
      exact_mod_cast Rat.le_floor_iff.mpr (by simpa using Rat.mul_nonneg hxx (Rat.le_of_lt hP))
    have he : ((x * x * 2 ^ P).floor / 2 ^ P : Rat) * 2 ^ P = (x * x * 2 ^ P).floor := Rat.div_mul_cancel (by grind)
    have h0 : (0 : Rat) ≤ (x * x * 2 ^ P).floor / 2 ^ P :=
      Rat.le_of_mul_le_mul_right (by rw [he, Rat.zero_mul]; exact hf) hP
    have h1 : ((x * x * 2 ^ P).floor / 2 ^ P : Rat) ≤ x * x :=
      Rat.le_of_mul_le_mul_right (by rw [he]; exact Rat.floor_le _) hP
    refine Rat.le_trans (sqrDown_le P k h0) (Rat.le_trans (Rat.pow_le_pow_left h0 h1 _) ?_)
    rw [show x * x = x ^ 2 by grind, ← Rat.pow_mul', Nat.pow_succ, Nat.mul_comm]
    exact Rat.le_refl

private theorem expGe_of_squares {q b : Rat} (P k : Nat)
    (h : (-((2 ^ k : Nat) : Rat) < q ∧ q < (2 ^ k : Nat)) ∧ 0 ≤ 1 + q / (2 ^ k : Nat) ∧
      b ≤ sqrDown P k (1 + q / (2 ^ k : Nat))) : ExpGe q b :=
  ⟨2 ^ k, h.1, Rat.le_trans h.2.2 (sqrDown_le P k h.2.1)⟩

private theorem expLe_of_squares {q b : Rat} (P k : Nat)
    (h : (-((2 ^ k : Nat) : Rat) < q ∧ q < (2 ^ k : Nat)) ∧ 0 ≤ 1 - q / (2 ^ k : Nat) ∧
      0 ≤ b ∧ 1 ≤ b * sqrDown P k (1 - q / (2 ^ k : Nat))) :
    ExpLe q b :=
  ⟨2 ^ k, h.1, Rat.le_trans h.2.2.2 (Rat.mul_le_mul_of_nonneg_left (sqrDown_le P k h.2.1) h.2.2.1)⟩

/-- An exponential or a logarithm that misses any bound has no `LibmContract`. -/
theorem not_contract (hop : op.isTrig = false) (h : ¬ LibmBound k op fmt f) : ¬ LibmContract op fmt f :=
  fun C => h ((C.bound hop).mono (Nat.zero_le _))

/-- An `f80` or `f128` `@exp` or `@exp2` that computes in `f64` (Zig 0.14.1 to 0.16.0, musl's of aarch64 at every version)
is `inf` from about 710 or 1024 on, but `e^1100` and `2^1100` are below `2^2300`. No bound up to `2^100` units holds. -/
theorem exp_via_f64 (hfmt : fmt = .f80 ∨ fmt = .f128) (hop : op = .exp ∨ op = .exp2) {x : Zig.Float fmt} {q : Rat}
    (hx : x.toRat? = some q) (hq : q ≤ 1100) (h : f x = .inf false) : ¬ LibmBound (2 ^ 100) op fmt f := by
  have hc : op.Above q (2 ^ 2300) := by
    rcases hop with rfl | rfl
    · exact ExpLe.mono_left ⟨2048, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩ hq
    · exact PowLe.mono_left (by decide) (q := 1100) ⟨by decide +kernel, by decide +kernel⟩ hq
  rcases hfmt with rfl | rfl
  · exact refute_above x ⟨0x4bb78000000000000000⟩ (d := 2 ^ 3000) hc ⟨hx, by decide +kernel, by decide +kernel⟩
      (by rw [h]; decide +kernel)
  · exact refute_above x ⟨0x4bb70000000000000000000000000000⟩ (d := 2 ^ 3000) hc
      ⟨hx, by decide +kernel, by decide +kernel⟩ (by rw [h]; decide +kernel)

/-- The logarithm of a negative number is a NaN. -/
theorem log_negative {x : Zig.Float fmt} {q : Rat} (hx : x.toRat? = some q) (hq : op.DomainError q)
    (h : (f x).isNaN = false) : ¬ LibmContract op fmt f := fun C => by
  rw [(C x).domain q hx hq] at h
  cases h

/-- An `f128` logarithm that computes in `f64` rounds the least negative operand to `-0`. -/
theorem log_f128_via_f64 (hop : op = .log ∨ op = .log2 ∨ op = .log10) {f : F128 → F128}
    (h : f ⟨0x80000000000000000000000000000001⟩ = .inf true) : ¬ LibmContract op .f128 f :=
  log_negative (x := ⟨0x80000000000000000000000000000001⟩) (q := -1 / 2 ^ 16494) (by decide +kernel)
    (by rcases hop with rfl | rfl | rfl <;> (show (_ : Rat) < 0; decide +kernel)) (by rw [h]; decide +kernel)

/-- So does an `f80` one. -/
theorem log_f80_via_f64 (hop : op = .log ∨ op = .log2 ∨ op = .log10) {f : F80 → F80}
    (h : f ⟨0x80000000000000000001⟩ = .inf true) : ¬ LibmContract op .f80 f :=
  log_negative (x := ⟨0x80000000000000000001⟩) (q := -1 / 2 ^ 16445) (by decide +kernel)
    (by rcases hop with rfl | rfl | rfl <;> (show (_ : Rat) < 0; decide +kernel)) (by rw [h]; decide +kernel)

private theorem x_subnormal : (⟨0x4ff5281570⟩ : F64).toRat? = some (0x4ff5281570 / 2 ^ 1074 : Rat) := by decide +kernel

/-- compiler_rt's `f64` `@log2` (0.14.1 to 0.17.1) is `10^-6` too great at a subnormal operand: more than `2^20`
units. -/
theorem log2_f64_subnormal {f : F64 → F64} (h : f ⟨0x4ff5281570⟩ = ⟨0xc0902eb720810ee9⟩) :
    ¬ LibmBound (2 ^ 20) .log2 .f64 f :=
  refute_above ⟨0x4ff5281570⟩ ⟨0xc0902eb720a00000⟩ (q := 0x4ff5281570 / 2 ^ 1074) (above := -2099321 / 2027)
    (d := -2171975941 / 2 ^ 21)
    ⟨by decide +kernel, .inr (by decide +kernel)⟩ ⟨x_subnormal, by decide +kernel, by decide +kernel⟩
    (by rw [h]; decide +kernel)

/-- So is its `f64` `@log10`. -/
theorem log10_f64_subnormal {f : F64 → F64} (h : f ⟨0x4ff5281570⟩ = ⟨0xc0737c5389e7bc0f⟩) :
    ¬ LibmBound (2 ^ 20) .log10 .f64 f :=
  refute_above ⟨0x4ff5281570⟩ ⟨0xc0737c5389e80000⟩ (q := 0x4ff5281570 / 2 ^ 1074) (above := -370695 / 1189)
    (d := -10461278525 / 2 ^ 25)
    ⟨by decide +kernel, .inr (by decide +kernel)⟩ ⟨x_subnormal, by decide +kernel, by decide +kernel⟩
    (by rw [h]; decide +kernel)

/-- So is the `f64` `@log` of 0.15.2. -/
theorem log_f64_subnormal {f : F64 → F64} (h : f ⟨0x4ff5281570⟩ = ⟨0xc0866f05ddc4fd4a⟩) :
    ¬ LibmBound (2 ^ 20) .log .f64 f :=
  refute_above ⟨0x4ff5281570⟩ ⟨0xc0866f05dde00000⟩ (q := 0x4ff5281570 / 2 ^ 1074)
    (above := -717877865 / 10 ^ 6) (d := -3010997999 / 2 ^ 22)
    ⟨by decide +kernel, expGe_of_squares 1200 44 (by decide +kernel)⟩
    ⟨x_subnormal, by decide +kernel, by decide +kernel⟩ (by rw [h]; decide +kernel)

/-- The `f64` `@log` of 0.14.1 gives `-745.8…` just below `2^-1022`, where the exact value is `-708.3…`. -/
theorem log_f64_subnormal_exponent {f : F64 → F64} (h : f ⟨0xfffffffffffff⟩ = ⟨0xc0874e9c65eceee0⟩) :
    ¬ LibmBound (2 ^ 40) .log .f64 f :=
  refute_below ⟨0xfffffffffffff⟩ ⟨0xc086300000000000⟩ (q := 0xfffffffffffff / 2 ^ 1074) (below := -709) (d := -710)
    ⟨by decide +kernel, expLe_of_squares 64 20 (by decide +kernel)⟩ (by decide +kernel) (by rw [h]; decide +kernel)

/-- The `f32` `@exp2` of 0.14.1 is 0 where the result is subnormal. -/
theorem exp2_f32_subnormal {f : F32 → F32} (h : f ⟨0xc2fc0001⟩ = ⟨0⟩) : ¬ LibmBound (2 ^ 20) .exp2 .f32 f :=
  refute_below ⟨0xc2fc0001⟩ ⟨0x200000⟩ (q := -0xfc0001 / 2 ^ 17) (below := 1 / 2 ^ 127) (d := 1 / 2 ^ 128)
    (PowGe.mono_left (by decide) (q := -127) (.inr (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    (by rw [h]; decide +kernel)

/-- musl's `f128` `@exp2` (aarch64, every version) is 0 from `2^-16446` on, a subnormal number. -/
theorem exp2_f128_musl {f : F128 → F128} (h : f ⟨0xc00d00f8000000000000000000000000⟩ = ⟨0⟩) :
    ¬ LibmBound (2 ^ 40) .exp2 .f128 f :=
  refute_below ⟨0xc00d00f8000000000000000000000000⟩ ⟨0x800000000000⟩ (q := -16446) (below := 1 / 2 ^ 16446)
    (d := 1 / 2 ^ 16447) (.inr (by decide +kernel)) (by decide +kernel) (by rw [h]; decide +kernel)

/-- musl's `f80` `@exp` (x86_64, every version) is `2 * 2^-16445` near `e^-16445`, which is below `2^-16445`. -/
theorem exp_f80_musl {f : F80 → F80} (h : f ⟨0xc00d8079ffffffffffff⟩ = ⟨2⟩) : ¬ LibmBound 0 .exp .f80 f :=
  refute_above ⟨0xc00d8079ffffffffffff⟩ ⟨1⟩ (q := -0x8079ffffffffffff / 2 ^ 49) (above := 1 / 2 ^ 16445)
    (d := 1 / 2 ^ 16445) (expLe_of_squares 64 16 (by decide +kernel)) (by decide +kernel) (by rw [h]; decide +kernel)

/-! ## Tangent and sine -/

/-- `tan 177.5 = -66350.7…`. -/
theorem tan_177_5 : TanLe (355 / 2) (-66000) := .of_corners 124 (-1) (by decide +kernel)

private theorem x_177_5 : (⟨0x598c⟩ : F16).toRat? = some (355 / 2) := by decide +kernel

/-- `tan 177.5` is past the least `f16`, `-65504`: the contract accepts the `-inf` that every `f16` `@tan`
gives there. -/
theorem tan_f16_overflow : LibmOp.tan.Accepts (⟨0x598c⟩ : F16) (.inf true) where
  nan h := absurd h (by decide +kernel)
  atInf neg h := by
    rw [show (⟨0x598c⟩ : F16).classify = .finite false 1420 (-3) by decide +kernel] at h
    cases h
  atZero h := by
    rw [x_177_5] at h
    exact absurd (Option.some.inj h) (by decide +kernel)
  domain _ _ h := h.elim
  defined _ _ _ := by decide +kernel
  overflow q b c h hb := by
    rw [x_177_5] at h
    cases h
    refine ⟨fun _ => by decide +kernel, fun hbelow => ?_⟩
    -- no `f16` is below `-65536`
    exact absurd (Rat.le_trans (Float.toRat?_range hb).1 (hbelow.consistent tan_177_5)) (by decide +kernel)
  ge _ _ _ _ _ h := h.elim
  le _ _ _ _ _ h := h.elim

/-- An overflow has the sign of the exact value: `+inf` there breaks the contract. -/
theorem tan_f16_overflow_sign {f : F16 → F16} (h : f ⟨0x598c⟩ = .inf false) : ¬ LibmContract .tan .f16 f :=
  fun C => ((C ⟨0x598c⟩).overflow (355 / 2) (.zero false) 0 x_177_5 (by decide +kernel)).1
    (tan_177_5.imp fun _ _ h => by grind) (by rw [h]; decide +kernel)

/-- `tan 1` is inside every format, so an overflow there breaks the contract. -/
theorem tan_one_overflow {f : Zig.Float fmt → Zig.Float fmt} {x : Zig.Float fmt}
    (hx : x.toRat? = some 1) (h : (f x).toRat? = none) : ¬ LibmContract .tan fmt f := fun C => by
  obtain ⟨v, hv⟩ := (C x).finite 1 hx (.tan (by decide) (by decide))
  rw [h] at hv
  cases hv

/-- Their `f128` `@sin` computes in `f64` too: `@sin(1)` has 53 correct bits. No bound up to `2^40` units
holds. -/
theorem sin_f128_via_f64 {f : F128 → F128}
    (h : f ⟨0x3fff0000000000000000000000000000⟩ = ⟨0x3ffeaed548f090cee000000000000000⟩) :
    ¬ LibmBound (2 ^ 40) .sin .f128 f :=
  refute_below ⟨0x3fff0000000000000000000000000000⟩ ⟨0x3ffeaed548f090cee040000000000000⟩
    (q := 1) (below := 0x1aed548f090cee041 / 2 ^ 65) (d := 0x1aed548f090cee04 / 2 ^ 61)
    (.of_corners (b := 0x1aed548f090cee041 / 2 ^ 65) 6 (by decide +kernel)) (by decide +kernel)
    (by rw [h]; decide +kernel)

/-- libSystem's `f64` `tan` (Zig 0.14.1 and 0.15.2 on macOS) is not faithful, and misses the bound `1`. -/
theorem tan_f64_libSystem {f : F64 → F64} (h : f ⟨0x402dd9cbdf639d5c⟩ = ⟨0xbfefd1f3c7235da7⟩) :
    ¬ LibmBound 1 .tan .f64 f :=
  refute_below ⟨0x402dd9cbdf639d5c⟩ ⟨0xbfefd1f3c7235da6⟩
    (q := 0x77672f7d8e757 / 2 ^ 47) (below := -0x1fd1f3c7235da3d9f / 2 ^ 65)
    (d := -0xfe8f9e391aed3 / 2 ^ 52)
    (.of_corners (b := -0x1fd1f3c7235da3d9f / 2 ^ 65) 18 (-1) (by decide +kernel)) (by decide +kernel)
    (by rw [h]; decide +kernel)

/-! ## Monotonicity -/

/-- The `f128` `@cos` of Zig 0.16.0 and 0.17.1 computes `1 + x` below `2^-112`, which rounds up to
`1 + 2^-112` above `2^-113`: it rises there, but the cosine falls. -/
theorem cos_f128_not_mono {f : F128 → F128}
    (h : f ⟨0x3f8e0000000000000000000000000000⟩ = ⟨0x3fff0000000000000000000000000000⟩ ∧
      f ⟨0x3f8e0000000000000000000000000001⟩ = ⟨0x3fff0000000000000000000000000001⟩) :
    ¬ LibmMono .cos .f128 f := fun M => by
  have := (M ⟨0x3f8e0000000000000000000000000000⟩ ⟨0x3f8e0000000000000000000000000001⟩ (1 / 2 ^ 113)
    ((2 ^ 112 + 1) / 2 ^ 225) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
    (.cos (by decide +kernel) (by decide +kernel))
  rw [h.1, h.2] at this
  exact absurd this (by decide +kernel)

/-- Their `f80` `@cos` gives 1 at `-2^-64` and the float below 1 at the next operand, where the cosine rises.
Both results are neighbours of the exact value: no bound refutes them. -/
theorem cos_f80_not_mono {f : F80 → F80}
    (h : f ⟨0xbfbf8000000000000000⟩ = ⟨0x3fff8000000000000000⟩ ∧
      f ⟨0xbfbeffffffffffffffff⟩ = ⟨0x3ffeffffffffffffffff⟩) :
    ¬ LibmMono .cos .f80 f := fun M => by
  have := (M ⟨0xbfbf8000000000000000⟩ ⟨0xbfbeffffffffffffffff⟩ (-1 / 2 ^ 64) (-(2 ^ 64 - 1) / 2 ^ 128)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 (.cos (by decide +kernel) (by decide +kernel))
  rw [h.1, h.2] at this
  exact absurd this (by decide +kernel)

/-- musl's `f80` `@exp` on x86_64 (every version) falls between two neighbours. -/
theorem exp_f80_musl_not_mono {f : F80 → F80}
    (h : f ⟨0x3ffec63d76c6dc65c9d3⟩ = ⟨0x40008ad4c6452c728916⟩ ∧
      f ⟨0x3ffec63d76c6dc65c9d4⟩ = ⟨0x40008ad4c6452c728915⟩) :
    ¬ LibmMono .exp .f80 f := fun M => by
  have := (M ⟨0x3ffec63d76c6dc65c9d3⟩ ⟨0x3ffec63d76c6dc65c9d4⟩ (0xc63d76c6dc65c9d3 / 2 ^ 64)
    (0xc63d76c6dc65c9d4 / 2 ^ 64) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 trivial
  rw [h.1, h.2] at this
  exact absurd this (by decide +kernel)

/-- The `f128` `@cos` at the second operand is above 1, so the routine is not faithful either. -/
theorem cos_f128_above_one {f : F128 → F128}
    (h : f ⟨0x3f8e0000000000000000000000000001⟩ = ⟨0x3fff0000000000000000000000000001⟩) :
    ¬ LibmBound 0 .cos .f128 f := fun B => by
  obtain ⟨v, hv, _, h1⟩ := B.cos_range (x := ⟨0x3f8e0000000000000000000000000001⟩)
    (q := (2 ^ 112 + 1) / 2 ^ 225) (by decide +kernel)
  rw [h, show (⟨0x3fff0000000000000000000000000001⟩ : F128).toRat? = some ((2 ^ 112 + 1) / 2 ^ 112 : Rat) by
    decide +kernel] at hv
  cases hv
  exact absurd h1 (by decide +kernel)

/-- The least positive `f16` is `2^-24`. -/
private theorem f16_least {b : F16} {c : Rat} (hb : b.toRat? = some c) (hc : 0 < c) : 1 / 2 ^ 24 ≤ c := by
  obtain ⟨s, m, e, hcl, hv⟩ := exists_finite_of_toRat? hb
  obtain ⟨rfl, hm⟩ := finiteToRat_sign_of_pos hv hc
  have he : (-24 : Int) ≤ e := (classify_finite_range hcl).1
  have h1 : (1 : Rat) ≤ m := by
    exact_mod_cast (Rat.natCast_le_natCast.mpr (Nat.one_le_iff_ne_zero.mpr hm) : ((1 : Nat) : Rat) ≤ m)
  have h2 := (Rat.zpow_le_zpow_iff (β := 2) (by decide)).mpr he
  rw [show (2 : Rat) ^ (-24 : Int) = 1 / 2 ^ 24 by decide +kernel] at h2
  rw [← hv, finiteToRat_false_eq_zpow]
  have := Rat.mul_le_mul_of_nonneg_right h1 (show (0 : Rat) ≤ 2 ^ e by grind)
  grind

/-- **Monotonicity is a contract of its own**: a faithful routine can give the two floats around
`e^-32 < e^-31` in the wrong order. -/
theorem faithful_not_mono :
    ∃ f : F16 → F16, LibmContract .exp .f16 f ∧ LibmBound 0 .exp .f16 f ∧ ¬ LibmMono .exp .f16 f := by
  obtain ⟨g, C⟩ := LibmContract.exists .exp .f16
  have hx : (⟨0xd000⟩ : F16).toRat? = some (-32) := by decide +kernel
  have hy : (⟨0xcfc0⟩ : F16).toRat? = some (-31) := by decide +kernel
  have h0 : (⟨0⟩ : F16).toRat? = some 0 := by decide +kernel
  have h1 : (⟨1⟩ : F16).toRat? = some (1 / 2 ^ 24 : Rat) := by decide +kernel
  -- both exact values are between the neighbours `0` and `2^-24`, so both are acceptable at both
  have accepts {x r : F16} {q v : Rat} (hq : x.toRat? = some q) (hr : r.toRat? = some v)
      (hl : ExpGe q (1 / 2 ^ 100)) (hu : ExpLe q (1 / 2 ^ 25)) (hv : 0 ≤ v ∧ v ≤ 1 / 2 ^ 24) :
      LibmOp.exp.Accepts x r := by
    refine .of_number hq hr id (fun _ => trivial) (fun b c hb hc => ?_) fun b c hb hc => ?_
    · have h2 : ¬ 0 < c := fun h => absurd (Rat.le_trans (f16_least hb h) (ExpGe.consistent hc hu))
        (by decide +kernel)
      rw [le_of_toRat hb hr]
      exact decide_eq_true (Rat.le_trans (Rat.not_lt.mp h2) hv.1)
    · have h2 : 0 < c := Rat.not_le.mp fun h => absurd (Rat.le_trans (ExpGe.consistent hl hc) h) (by decide +kernel)
      rw [le_of_toRat hr hb]
      exact decide_eq_true (Rat.le_trans hv.2 (f16_least hb h2))
  have C' : LibmContract .exp .f16 fun x =>
      if x.bits = 0xd000 then ⟨1⟩ else if x.bits = 0xcfc0 then ⟨0⟩ else g x := by
    rintro ⟨x⟩
    dsimp only
    split
    · subst x
      exact accepts hx h1 ⟨64, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
        ⟨64, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩ (by decide +kernel)
    split
    · subst x
      exact accepts hy h0 ⟨64, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
        ⟨64, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩ (by decide +kernel)
    exact C _
  refine ⟨_, C', C'.bound rfl, fun M => ?_⟩
  have : Zig.Float.le (⟨1⟩ : F16) ⟨0⟩ = true := (M ⟨0xd000⟩ ⟨0xcfc0⟩ _ _ hx hy (by decide +kernel)).1 trivial
  exact absurd this (by decide +kernel)

end LibmClient
