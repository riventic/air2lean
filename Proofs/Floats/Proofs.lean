import ZigLean.Float.Allowed
import ZigLean.Float.RoundTrip
import Proofs.Floats.Gen
import ZigLean.Witness

/-!
# Proofs about `examples/floats/floats.zig`

`isNan` is `x != x`, `clamp` is `lo`/`hi`-bounded, `celsius` is `null` below 0 K's Celsius
offset, `dot` is a slice dot-product, `lerp`/`hypot2` are plain arithmetic. Local helper
lemmas are named to move into a general `ZigLean/Float/Lemmas.lean` later.
-/

open Floats

namespace Zig

/-- `a - b` is NaN whenever `a` is (`Float.sub`/`Float.add`'s `.nan` case short-circuits before
`b` is inspected). -/
theorem Float.isNaN_sub_left {fmt : FloatFmt} (a b : Float fmt) (h : a.isNaN) :
    (Float.sub a b).isNaN := by
  have ha := (Zig.isNaN_iff a).mp h
  unfold Float.sub Float.add
  rw [ha]
  exact Zig.isNaN_nan

/-- `pure (some x)` is never `pure none` in the `Zig.Result` monad (the `Option` constructors
stay distinct once wrapped in `Except.ok`). -/
theorem pure_some_ne_none {α : Type} (x : α) :
    (pure (some x) : Zig.Result (Option α)) ≠ pure none := by
  show some (Except.ok (some x)) ≠ some (Except.ok none)
  simp

/-- A non-NaN value equals itself (`Float.eq`'s `.nan` case is the only one that isn't
reflexive). -/
theorem Float.eq_refl {fmt : FloatFmt} (a : Float fmt) (ha : ¬a.isNaN) : Float.eq a a = true := by
  unfold Float.eq
  unfold Float.isNaN at ha
  cases hca : a.classify with
  | nan => simp [hca] at ha
  | inf s => simp
  | finite s m e => simp

/-- A non-NaN value is `≤` itself (`Float.le`'s `eq` disjunct, via `Float.eq_refl`). -/
theorem Float.le_refl {fmt : FloatFmt} (a : Float fmt) (ha : ¬a.isNaN) : Float.le a a = true := by
  unfold Float.le
  rw [Float.eq_refl a ha]
  simp

/-- For non-NaN operands, `¬(a < b)` gives `b ≤ a` (the missing half of `Float.lt`/`Float.le`'s
totality: NaN is the only case where neither direction holds). -/
theorem Float.le_of_not_lt {fmt : FloatFmt} {a b : Float fmt} (ha : ¬a.isNaN) (hb : ¬b.isNaN)
    (h : Float.lt a b = false) : Float.le b a = true := by
  unfold Float.isNaN at ha hb
  unfold Float.lt at h
  unfold Float.le Float.lt Float.eq
  cases hca : a.classify with
  | nan => simp [hca] at ha
  | inf sa =>
    cases hcb : b.classify with
    | nan => simp [hcb] at hb
    | inf sb =>
      rw [hca, hcb] at h
      cases sa <;> cases sb <;> simp_all
    | finite sb mb eb =>
      rw [hca, hcb] at h
      simp_all
  | finite sa ma ea =>
    cases hcb : b.classify with
    | nan => simp [hcb] at hb
    | inf sb =>
      rw [hca, hcb] at h
      simp_all
    | finite sb mb eb =>
      rw [hca, hcb] at h
      have h' : ¬ (finiteToRat sa ma ea < finiteToRat sb mb eb) := of_decide_eq_false h
      have h'' : finiteToRat sb mb eb ≤ finiteToRat sa ma ea := Rat.not_lt.mp h'
      cases Rat.le_iff_lt_or_eq.mp h'' with
      | inl hlt => simp [hlt]
      | inr heq => simp [heq]

/-- For non-NaN operands, `a ≤ b` gives `¬(b < a)` (the converse of `Float.le_of_not_lt`: `≤`
and the reverse strict order are mutually exclusive). -/
theorem Float.lt_eq_false_of_le {fmt : FloatFmt} {a b : Float fmt} (ha : ¬a.isNaN) (hb : ¬b.isNaN)
    (h : Float.le a b = true) : Float.lt b a = false := by
  unfold Float.isNaN at ha hb
  unfold Float.le at h
  unfold Float.lt at *
  cases hca : a.classify with
  | nan => simp [hca] at ha
  | inf sa =>
    cases hcb : b.classify with
    | nan => simp [hcb] at hb
    | inf sb =>
      rw [hca, hcb] at h
      unfold Float.eq at h
      rw [hca, hcb] at h
      cases sa <;> cases sb <;> simp_all
    | finite sb mb eb =>
      rw [hca, hcb] at h
      unfold Float.eq at h
      rw [hca, hcb] at h
      simp_all
  | finite sa ma ea =>
    cases hcb : b.classify with
    | nan => simp [hcb] at hb
    | inf sb =>
      rw [hca, hcb] at h
      unfold Float.eq at h
      rw [hca, hcb] at h
      simp_all
    | finite sb mb eb =>
      rw [hca, hcb] at h
      unfold Float.eq at h
      rw [hca, hcb] at h
      have hor : finiteToRat sa ma ea < finiteToRat sb mb eb ∨
          finiteToRat sa ma ea = finiteToRat sb mb eb := by
        match Bool.or_eq_true_iff.mp h with
        | .inl h1 => exact Or.inl (of_decide_eq_true h1)
        | .inr h1 => exact Or.inr (eq_of_beq h1)
      have hle2 : finiteToRat sa ma ea ≤ finiteToRat sb mb eb :=
        Rat.le_iff_lt_or_eq.mpr hor
      exact decide_eq_false (Rat.not_lt.mpr hle2)

/-- `hypot2`'s monadic scaffolding reduces to the plain arithmetic expression it computes: no
branches, so `zig_unfold` alone finishes it. -/
theorem hypot2_body (a b : Zig.F64) :
    hypot2 a b = pure (Float.sqrt (Float.add (Float.mul a a) (Float.mul b b))) := by
  unfold hypot2
  simp [zig_unfold]

end Zig

/-- `isNan` is exactly `Float.isNaN` (`docs/floats.md` NaN semantics: `x != x`). -/
theorem isNan_spec (x : Zig.F64) : isNan x = pure (Zig.Float.isNaN x) := by
  unfold isNan
  simp [zig_unfold, Zig.eq_self]

/-- `isNan` gives the same answer for every allowed operand (`ZigLean/Float/Allowed.lean`): NaN
detection does not depend on the sign or payload the target gives a NaN. -/
theorem isNan_allowed {x r : Zig.F64} (h : Zig.Float.Allowed x r) : isNan r = isNan x := by
  rw [isNan_spec, isNan_spec, h.isNaN_eq]

/-- `0 / 0` is a NaN whose sign and payload the target picks; `isNan` detects every one of them. -/
theorem isNan_zero_div_zero :
    Zig.Float.AllowedSpec (pure (Zig.Float.div (Zig.Float.zero false) (Zig.Float.zero false)))
      (fun r : Zig.F64 => isNan r = pure true) := by
  have hnan : (Zig.Float.div (Zig.Float.zero false) (Zig.Float.zero false) : Zig.F64).isNaN := by
    unfold Zig.Float.div; rw [Zig.Float.classify_zero]; simp
  exact ⟨_, rfl, fun r hr => by simp only [isNan_spec, hr.isNaN_of_isNaN hnan]⟩

/-- `clamp`'s monadic scaffolding reduces to a plain nested `if` on `x < lo` / `x > hi`. -/
theorem clamp_body (x lo hi : Zig.F32) : clamp x lo hi =
    pure (if Zig.Float.lt x lo then lo else if Zig.Float.gt x hi then hi else x) := by
  unfold clamp
  cases h1 : Zig.Float.lt x lo <;> cases h2 : Zig.Float.gt x hi <;> rfl

/-- `clamp x lo hi` always lands in `[lo, hi]`, for non-NaN operands with `lo ≤ hi`. -/
theorem clamp_spec (x lo hi : Zig.F32) (hxn : ¬x.isNaN) (hlon : ¬lo.isNaN) (hhin : ¬hi.isNaN)
    (hle : Zig.Float.le lo hi) :
    ∃ r, clamp x lo hi = pure r ∧ Zig.Float.le lo r ∧ Zig.Float.le r hi := by
  rw [clamp_body]
  cases h1 : Zig.Float.lt x lo with
  | true => exact ⟨lo, rfl, Zig.Float.le_refl lo hlon, hle⟩
  | false =>
    cases h2 : Zig.Float.gt x hi with
    | true => exact ⟨hi, rfl, hle, Zig.Float.le_refl hi hhin⟩
    | false =>
      refine ⟨x, rfl, Zig.Float.le_of_not_lt hxn hlon h1, ?_⟩
      exact Zig.Float.le_of_not_lt hhin hxn h2

/-- `clamp x lo hi = x` when `x` is already in `[lo, hi]` (non-NaN operands). -/
theorem clamp_id (x lo hi : Zig.F32) (hxn : ¬x.isNaN) (hlon : ¬lo.isNaN) (hhin : ¬hi.isNaN)
    (hlex : Zig.Float.le lo x) (hxhi : Zig.Float.le x hi) : clamp x lo hi = pure x := by
  rw [clamp_body]
  have h1 : Zig.Float.lt x lo = false := Zig.Float.lt_eq_false_of_le hlon hxn hlex
  have h2 : Zig.Float.gt x hi = false := Zig.Float.lt_eq_false_of_le hxn hhin hxhi
  rw [h1, h2]
  rfl

/-- `clamp` maps an allowed operand to an allowed result of the model's: its comparisons are
false for a NaN of any payload, so a NaN passes through as a NaN, and a non-NaN operand is
fixed. A proof about `clamp` of a varying result (e.g. of `0 / 0`) needs no payload. -/
theorem clamp_allowed {x r : Zig.F32} (lo hi : Zig.F32) (h : Zig.Float.Allowed x r) :
    ∃ v v', clamp x lo hi = pure v ∧ clamp r lo hi = pure v' ∧ Zig.Float.Allowed v v' := by
  rw [clamp_body, clamp_body, h.lt_eq (.refl lo), h.gt_eq (.refl hi)]
  refine ⟨_, _, rfl, rfl, ?_⟩
  split
  · exact .refl _
  · split
    · exact .refl _
    · exact h

/-- `dot` of two empty slices is `+0` (the model's zero result, no addends). -/
theorem dot_nil : dot (#[] : Array Zig.F64) (#[] : Array Zig.F64) =
    pure (Zig.Float.ofBits (0 : BitVec 64) : Zig.F64) := by
  have hbody : (dot.loop15 (#[] : Array Zig.F64) #[] (0 : BitVec 64)).run
      ({ s := Zig.Float.ofBits (0 : BitVec 64), local4 := 0 } : dotLocals) =
      pure (dotExit.br14, ({ s := Zig.Float.ofBits (0 : BitVec 64), local4 := 0 } : dotLocals)) := by
    unfold dot.loop15
    simp [zig_unfold, Zig.lt]
  have hloop := Zig.M.loop_run (dot.loop15 (#[] : Array Zig.F64) #[] (0 : BitVec 64)) dot.again15
    ({ s := Zig.Float.ofBits (0 : BitVec 64), local4 := 0 } : dotLocals)
  rw [hbody] at hloop
  simp [zig_unfold, dot.again15] at hloop
  unfold dot
  simp [zig_unfold, Zig.len, hloop]

/-- `dot` of two slices with different lengths panics (the length check before the loop). -/
theorem dot_len_mismatch (xs ys : Array Zig.F64) (hxs : xs.size < 2 ^ 64) (hys : ys.size < 2 ^ 64)
    (h : xs.size ≠ ys.size) : dot xs ys = throw .panic := by
  unfold dot
  have hne : Zig.len xs ≠ Zig.len ys := by
    unfold Zig.len
    intro hc
    apply h
    have := congrArg BitVec.toNat hc
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxs, Nat.mod_eq_of_lt hys] at this
  simp [zig_unfold, hne]

/-- `celsius`'s monadic scaffolding reduces to a plain `if` on `k < 0`, regardless of which
branch is taken (the surrounding `StateT`/`ExceptT` plumbing is the same shape either way). -/
theorem celsius_body (k : Zig.F32) : celsius k =
    if Zig.Float.lt k (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) then pure none
    else pure (some (Zig.Float.sub k (Zig.Float.ofBits (1133024051 : BitVec 32) : Zig.F32))) := by
  unfold celsius
  cases hlt : Zig.Float.lt k (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) <;> rfl

/-- `celsius k = none` iff `k < 0` (the Kelvin value is below absolute zero's Celsius
representation is never reached: the check is on `k` itself, before the offset). Holds for
every `k`, NaN included — `Float.lt`'s `.nan` case is `false`, matching `celsius`'s `else`
branch, so the unused hypothesis only documents the caller's expected precondition. -/
theorem celsius_null_iff (k : Zig.F32) (_h : ¬ k.isNaN) :
    celsius k = pure none ↔ Zig.Float.lt k (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) := by
  rw [celsius_body]
  cases hlt : Zig.Float.lt k (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32)
  · simp [Zig.pure_some_ne_none]
  · simp

/-- `celsius` of a NaN never returns `none`: it takes the `else` branch (`k < 0` is `false` for
NaN) and subtracts, propagating the NaN. -/
theorem celsius_nan (k : Zig.F32) (h : k.isNaN) :
    ∃ r, celsius k = pure (some r) ∧ r.isNaN := by
  have hlt : Zig.Float.lt k (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) = false := by
    have hc := (Zig.isNaN_iff k).mp h
    unfold Zig.Float.lt
    rw [hc]
  refine ⟨Zig.Float.sub k (Zig.Float.ofBits (1133024051 : BitVec 32) : Zig.F32), ?_, ?_⟩
  · rw [celsius_body, hlt]; rfl
  · exact Zig.Float.isNaN_sub_left k _ h

/-- `hypot2 a b` (`sqrt(a*a + b*b)`) is never NaN and never negative, for finite operands: each
square is non-negative regardless of its operand's own sign (`Zig.mul_self_nonneg`), their sum
stays non-negative (`Zig.add_nonneg`), and `sqrt` preserves both facts (`Zig.sqrt_nonneg_of_sign`). -/
theorem hypot2_not_neg (a b : Zig.F64) {sa sb : Bool} {ma mb : Nat} {ea eb : Int}
    (ha : a.classify = .finite sa ma ea) (hb : b.classify = .finite sb mb eb) :
    ∃ r, hypot2 a b = pure r ∧ r.isNaN = false ∧ r.signBit = false := by
  have hmulA := Zig.mul_self_nonneg ha
  have hmulB := Zig.mul_self_nonneg hb
  have hadd := Zig.add_nonneg hmulA.1 hmulA.2 hmulB.1 hmulB.2
  have hsqrt := Zig.sqrt_nonneg_of_sign hadd.1 hadd.2
  exact ⟨_, Zig.hypot2_body a b, hsqrt.1, hsqrt.2⟩


/-- `lerp`'s monadic scaffolding reduces to the plain arithmetic expression `a + (b - a) * t`. -/
theorem lerp_body (a b t : Zig.F64) :
    lerp a b t = pure (Zig.Float.add a (Zig.Float.mul (Zig.Float.sub b a) t)) := by
  unfold lerp
  simp [zig_unfold]

/-- `lerp a b (+0) = a`, for finite `a` other than `-0` and a finite `b - a`: `(b - a) * (+0)` is a
signed zero, and adding a signed zero to `a` rounds `a`'s own exact value, which gives back `a`
(`Zig.add_zero_right`, via the round trip `Zig.roundRat_exact`). -/
theorem lerp_t0 (a b : Zig.F64) (ha : a.isFinite = true)
    (hsub_nan : (Zig.Float.sub b a).isNaN = false) (hsub_inf : (Zig.Float.sub b a).isInf = false)
    (ha0 : a ≠ Zig.Float.zero true) :
    lerp a b (Zig.Float.ofBits (0 : BitVec 64)) = pure a := by
  rw [lerp_body, show (Zig.Float.ofBits (0 : BitVec 64) : Zig.F64) = Zig.Float.zero false by decide]
  unfold Zig.Float.isNaN at hsub_nan
  unfold Zig.Float.isInf at hsub_inf
  unfold Zig.Float.isFinite at ha
  cases hd : (Zig.Float.sub b a).classify with
  | nan => rw [hd] at hsub_nan; cases hsub_nan
  | inf sd => rw [hd] at hsub_inf; cases hsub_inf
  | finite sd md ed =>
    cases hca : a.classify with
    | nan => rw [hca] at ha; cases ha
    | inf sa => rw [hca] at ha; cases ha
    | finite sa ma ea =>
      rw [Zig.mul_zero_right hd, Zig.add_zero_right hca ha0 rfl]

/-- `lerp (-0) b (+0)` is the zero whose sign is that of `b - (-0)`: `-0 + (±0)` keeps the sign of
the second zero (`-0 + -0 = -0`, `-0 + +0 = +0`). -/
theorem lerp_t0_negzero (b : Zig.F64) (hsub_nan : (Zig.Float.sub b (Zig.Float.zero true)).isNaN = false)
    (hsub_inf : (Zig.Float.sub b (Zig.Float.zero true)).isInf = false) :
    lerp (Zig.Float.zero true) b (Zig.Float.ofBits (0 : BitVec 64)) =
      pure (Zig.Float.zero (Zig.Float.sub b (Zig.Float.zero true)).signBit) := by
  rw [lerp_body, show (Zig.Float.ofBits (0 : BitVec 64) : Zig.F64) = Zig.Float.zero false by decide]
  unfold Zig.Float.isNaN at hsub_nan
  unfold Zig.Float.isInf at hsub_inf
  cases hd : (Zig.Float.sub b (Zig.Float.zero true)).classify with
  | nan => rw [hd] at hsub_nan; cases hsub_nan
  | inf sd => rw [hd] at hsub_inf; cases hsub_inf
  | finite sd md ed =>
    rw [Zig.mul_zero_right hd, ← Zig.sign_of_classify_finite hd]
    unfold Zig.Float.add
    rw [Zig.classify_zero, Zig.classify_zero]
    cases sd <;> simp [Rat.add_zero]

/-! ## Non-vacuity witnesses: the IEEE values `+0` and `1` -/

nonvacuity_witness clamp_id :=
  ⟨Zig.Float.ofBits 0, Zig.Float.ofBits 0, Zig.Float.ofBits 0x3f800000, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
nonvacuity_witness lerp_t0 :=
  ⟨Zig.Float.ofBits 0x3ff0000000000000, Zig.Float.ofBits 0, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, trivial⟩
nonvacuity_witness lerp_t0_negzero := ⟨Zig.Float.ofBits 0, by decide +kernel, by decide +kernel, trivial⟩
