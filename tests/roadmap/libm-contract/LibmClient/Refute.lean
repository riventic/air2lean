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

/-- The `f128` `@exp` of Zig 0.14.1 and 0.15.2 computes in `f64`: `@exp(1000)` is `inf`, but
`e^1000 ≤ 2^1990`. No bound up to `2^100` units holds. -/
theorem exp_f128_via_f64 {f : F128 → F128}
    (h : f ⟨0x4008f400000000000000000000000000⟩ = .inf false) : ¬ LibmBound (2 ^ 100) .exp .f128 f :=
  refute_above ⟨0x4008f400000000000000000000000000⟩ ⟨0x47cf0000000000000000000000000000⟩
    (q := 1000) (above := 2 ^ 1990) (d := 2 ^ 2000)
    ⟨2048, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩ (by decide +kernel)
    (by rw [h]; decide +kernel)

/-- So it has no `LibmContract`. -/
theorem exp_f128_via_f64_contract {f : F128 → F128}
    (h : f ⟨0x4008f400000000000000000000000000⟩ = .inf false) : ¬ LibmContract .exp .f128 f :=
  fun C => exp_f128_via_f64 h ((C.bound rfl).mono (Nat.zero_le _))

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
