import ZigLean.Float.LibmBound

/-!
Certificates at concrete operands (`decide +kernel` evaluates a box), and contracts that native routines
do not have. Each theorem takes one recorded native result (a row of
`bounds.json`, or of `transcendental-probe/f128_via_f64.zig`) as a hypothesis on a routine `f` and
refutes the contract by a certificate, so no program can assume the contract of that routine without a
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

end LibmClient
