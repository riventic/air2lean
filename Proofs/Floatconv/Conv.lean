import ZigLean
import ZigLean.Float.Allowed
import ZigLean.Float.RoundTrip

/-!
# The conversions of `examples/floatconv/floatconv.zig`, for every translation

The Floatconv theorems, stated once over the code of the two functions they are about, with no
translation named. `ToByte f` says that `f` is `@intFromFloat` of an `f32` to `u8` with the
safety check; `Bits32 f` says that `f` is `@bitCast` of an `f32` to `u32`
(`docs/floats.md` §Semantics). A translation proves the two facts about its own `toByte` and
`bits32` (`Proofs/Floatconv/Proofs.lean` for the public translation,
`Proofs/Floatconv/ConvCases.lean` for each golden case with its own translation) and gets every
theorem here. Local helper lemmas are named to move into a general `ZigLean/Float/Lemmas.lean`
later.
-/

namespace Zig

/-- `@intFromFloat` of a NaN always throws `.illegal`, whether or not the safety check is
active (`Float.toInt`'s `.nan` case ignores `safe`): the check's comparisons are false for a
NaN, so it is unchecked illegal behaviour. -/
theorem Float.toInt_of_isNaN {fmt : FloatFmt} (s : Bool) (n : Nat) (safe : Bool) (x : Float fmt)
    (h : x.isNaN) : Float.toInt s n safe x = throw .illegal := by
  unfold Float.toInt
  rw [(Zig.isNaN_iff x).mp h]

end Zig

namespace Floatconv.Conv

/-- The code of `toByte`: `@intFromFloat` to `u8`, safety on. -/
def ToByte (f : Zig.F32 → Zig.Result (BitVec 8)) : Prop :=
  ∀ x, f x = Zig.Float.toInt false 8 true x

/-- The code of `bits32`: `@bitCast` to `u32`. -/
def Bits32 (f : Zig.F32 → Zig.Result (BitVec 32)) : Prop :=
  ∀ x, f x = Zig.Float.toBits? x

variable {toByte : Zig.F32 → Zig.Result (BitVec 8)} {bits32 : Zig.F32 → Zig.Result (BitVec 32)}

/-- `toByte` of a NaN throws `.illegal` (`docs/floats.md`: `@intFromFloat` of NaN is illegal
behaviour that the safety check does not catch). -/
theorem toByte_nan (hc : ToByte toByte) (x : Zig.F32) (h : x.isNaN) : toByte x = throw .illegal := by
  rw [hc, Zig.Float.toInt_of_isNaN _ _ _ _ h]

/-- `@bitCast` of a NaN to an integer throws `.unspecified` (`docs/floats.md`: NaN has no
defined bit pattern to bit-cast). -/
theorem bits32_nan (hc : Bits32 bits32) (x : Zig.F32) (h : x.isNaN) :
    bits32 x = throw .unspecified := by
  rw [hc]
  unfold Zig.Float.toBits?
  simp [h]
  rfl

/-- `@bitCast` of a non-NaN float to an integer is exactly its bits. -/
theorem bits32_ok (hc : Bits32 bits32) (x : Zig.F32) (h : ¬ x.isNaN) : bits32 x = pure x.bits := by
  rw [hc]
  unfold Zig.Float.toBits?
  simp [h]
  rfl

/-- `toByte` (`@intFromFloat` to `u8`, safety on) of a float whose exact value lies in `(-1, 256)`
succeeds, returning the truncation-toward-zero of that value. -/
theorem toByte_ok (hc : ToByte toByte) (x : Zig.F32) {q : Rat} (hx : x.toRat? = some q)
    (hlo : -1 < q) (hhi : q < 256) :
    toByte x = pure (BitVec.ofNat 8 (Zig.truncRat q).toNat) := by
  rw [hc, Zig.toInt_of_toRat hx]
  have h1 : ¬ Zig.truncRat q < 0 := by
    rw [Zig.truncRat_lt_zero_iff]
    exact Rat.not_le.mpr hlo
  have h2 : ¬ Zig.truncRat q > 255 := by
    rw [Zig.truncRat_gt_iff (by decide : (0:Int) ≤ 255)]
    have heq : ((255:Int) : Rat) + 1 = 256 := by grind
    rw [heq]
    exact Rat.not_le.mpr hhi
  have hnn : (0:Int) ≤ Zig.truncRat q := by omega
  have htoNat : ((Zig.truncRat q).toNat : Int) = Zig.truncRat q := Int.toNat_of_nonneg hnn
  have hbv : BitVec.ofInt 8 (Zig.truncRat q) = BitVec.ofNat 8 (Zig.truncRat q).toNat := by
    conv => lhs; rw [← htoNat]
    exact BitVec.ofInt_natCast 8 (Zig.truncRat q).toNat
  simp [zig_unfold, h1, h2, hbv]

/-- `toByte` (`@intFromFloat` to `u8`, safety on) of a finite float throws `.overflow` iff its
exact value lies outside `(-1, 256)`. -/
theorem toByte_overflow_of_finite (hc : ToByte toByte) (x : Zig.F32) {q : Rat}
    (hx : x.toRat? = some q) :
    toByte x = throw .overflow ↔ q ≤ -1 ∨ 256 ≤ q := by
  rw [hc, Zig.toInt_of_toRat hx]
  have h1 : Zig.truncRat q < 0 ↔ q ≤ -1 := Zig.truncRat_lt_zero_iff
  have h2 : Zig.truncRat q > 255 ↔ 256 ≤ q := by
    rw [Zig.truncRat_gt_iff (by decide : (0:Int) ≤ 255)]
    have heq : ((255:Int) : Rat) + 1 = 256 := by grind
    rw [heq]
  by_cases hcond : Zig.truncRat q < 0 ∨ Zig.truncRat q > 255
  · have hb : (decide (Zig.truncRat q < 0) || decide (Zig.truncRat q > 255)) = true := by
      rw [Bool.or_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact hcond
    simp [hb, zig_unfold]
    exact hcond.imp h1.mp h2.mp
  · have hne := not_or.mp hcond
    have hnq : ¬ (q ≤ -1 ∨ 256 ≤ q) := not_or.mpr ⟨fun h => hne.1 (h1.mpr h), fun h => hne.2 (h2.mpr h)⟩
    simp [zig_unfold, hne.1, hne.2, hnq]
    intro h
    injection h with h'
    injection h'

/-- `toByte` (`@intFromFloat` to `u8`, safety on) of an infinite float throws `.overflow`
(`Float.toInt`'s `.inf` case ignores the exact magnitude and always panics when `safe`). -/
theorem toByte_overflow_of_inf (hc : ToByte toByte) (x : Zig.F32) (h : x.isInf) :
    toByte x = throw .overflow := by
  rw [hc]
  unfold Zig.Float.isInf at h
  cases hcl : x.classify with
  | inf s => unfold Zig.Float.toInt; rw [hcl]; simp [zig_unfold]
  | nan => rw [hcl] at h; simp at h
  | finite _ _ _ => rw [hcl] at h; simp at h

/-- `toByte` (`@intFromFloat` to `u8`, safety on) has the same outcome on every allowed operand
(`ZigLean/Float/Allowed.lean`): target variation of a NaN does not reach the integer. -/
theorem toByte_allowed (hc : ToByte toByte) {x r : Zig.F32} (h : Zig.Float.Allowed x r) :
    toByte r = toByte x := by
  rw [hc, hc, Zig.Float.toInt_allowed _ _ _ h]

/-- Illegal input stays explicit under target variation: `toByte` of every allowed result of an
infinite model result (e.g. `1 / 0`) panics with `.overflow`. -/
theorem toByte_allowed_overflow (hc : ToByte toByte) {x r : Zig.F32} (h : Zig.Float.Allowed x r)
    (hx : x.isInf) : toByte r = throw .overflow := by
  rw [toByte_allowed hc h, toByte_overflow_of_inf hc x hx]

/-- `toByte` of every allowed result of a NaN — any sign or payload — throws `.illegal`: no
payload makes it succeed. -/
theorem toByte_allowed_nan (hc : ToByte toByte) {x r : Zig.F32} (h : Zig.Float.Allowed x r)
    (hx : x.isNaN) : toByte r = throw .illegal :=
  toByte_nan hc r (h.isNaN_of_isNaN hx)

end Floatconv.Conv
