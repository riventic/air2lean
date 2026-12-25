import ZigLean.Sep.Fsym.AutoRules

/-!
# Step rules of the remaining checked integer operations

The checked integer operations of `ZigLean/Basic.lean` that have no step rule in
`ZigLean/Sep/Fsym/AutoRules.lean` (`add`, `sub`, `mul` of both signednesses, unsigned `rem` and
`divTrunc`) or `ZigLean/Sep/Fsym/AutoConc.lean` (unsigned `divExact`): division of every rounding,
remainder and modulus, negation, and the checked and exact shifts, each for both signednesses and
every width. Without a rule `fsym` stops at the command (`no rule`), so a generated function with
a signed `/` or a `@mod` could not be walked.

Each rule is the operation's `Result` with its illegal-behaviour branches refuted by the rule's
premises, which are the model's own conditions (`b ≠ 0`, no `minInt / -1`, a shift count below
the width, an exact quotient or shift), so the walk leaves an unprovable one as a visible side
goal. An unsigned result is stated by its value (`r.toNat = …`), which the arithmetic solver
reads; a signed result is stated as an equation with the `BitVec` operation, as the signed
`add`/`sub`/`mul` rules state theirs.

The unsigned value of a right shift is in `fsym_arith` (`toNat_shr_false`), so that the result of
`shrChk false` is arithmetic too.
-/

namespace Zig.Auto

open FAssn

variable {w m : Nat} {P : FAssn}

-- The model's signed-overflow conditions (`minInt / -1`, `minInt % -1`) in values, so that the
-- arithmetic solver proves the signed rules' premises from the generated guard
-- (`a != minInt || b != -1`); a shift count's check in values.
attribute [fsym_arith] BitVec.sdivOverflow_eq Zig.remOverflows BitVec.neg_one_eq_allOnes
  BitVec.toNat_intMin BitVec.toNat_allOnes Bool.and_eq_false_iff Zig.shiftCountOk

/-- The unsigned value of `>>`: the value divided by `2 ^ count`. -/
@[fsym_arith] theorem toNat_shr_false (a : BitVec w) (b : BitVec m) :
    (Zig.shr false a b).toNat = a.toNat / 2 ^ b.toNat := by
  simp only [Zig.shr, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

/-- The test of an exact signed division (`@divExact`, a C pointer difference) in values. `high`:
before the equality of words is read as one of unsigned values. -/
@[fsym_arith high] theorem srem_eq_zero (a b : BitVec w) :
    (a.srem b = 0#w) = (a.toInt % b.toInt = 0) := by
  rw [← BitVec.toInt_inj, BitVec.toInt_srem, BitVec.toInt_zero]
  exact propext ⟨fun h => Int.emod_eq_zero_of_dvd (Int.dvd_of_tmod_eq_zero h),
    fun h => Int.tmod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero h)⟩

/-- The unsigned value of a signed quotient (rounded toward zero), by the division `omega` reads. -/
@[fsym_arith] theorem toNat_sdiv (a b : BitVec w) :
    (a.sdiv b).toNat =
      ((if 0 ≤ a.toInt then a.toInt / b.toInt else -(-a.toInt / b.toInt)) % 2 ^ w).toNat := by
  have h : (a.sdiv b).toNat = ((a.sdiv b).toInt % 2 ^ w).toNat := by
    rw [toInt_eq_div, Int.sub_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast (a.sdiv b).isLt), Int.toNat_natCast]
  have e : a.toInt.tdiv b.toInt =
      if 0 ≤ a.toInt then a.toInt / b.toInt else -(-a.toInt / b.toInt) := by
    split
    · next h => exact Int.tdiv_eq_ediv_of_nonneg h
    · next h => rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]
  rw [h, BitVec.toInt_sdiv, e, show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by simp, Int.bmod_emod]

/-! ## Unsigned -/

/-- A checked unsigned `@mod` by a nonzero divisor (the same value as `%`). -/
@[fsym] theorem mod_step {a b : BitVec w} (h : b ≠ 0) :
    FTotalTriple P (StateT.lift (Zig.mod false a b) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat % b.toNat⟫ ⋆ P) := by
  have e : Zig.mod false a b = pure (a % b) := by
    simp only [Zig.mod, h, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [e]; exact read_val BitVec.toNat_umod

/-- A checked unsigned `@divFloor` by a nonzero divisor (the same value as `/`). -/
@[fsym] theorem divFloor_step {a b : BitVec w} (h : b ≠ 0) :
    FTotalTriple P (StateT.lift (Zig.divFloor false a b) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat / b.toNat⟫ ⋆ P) := by
  have e : Zig.divFloor false a b = pure (a / b) := by
    simp only [Zig.divFloor, h, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [e]; exact read_val BitVec.toNat_udiv

private theorem divCeil_lt {a b : BitVec w} (hb : 0 < b.toNat) :
    (a.toNat + b.toNat - 1) / b.toNat < 2 ^ w := by
  have ha := a.isLt
  have hN : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [Nat.div_lt_iff_lt_mul hb]
  have hle : b.toNat - 1 ≤ 2 ^ w * (b.toNat - 1) := Nat.le_mul_of_pos_left _ hN
  have e : 2 ^ w * b.toNat = 2 ^ w * (b.toNat - 1) + 2 ^ w := by
    rw [← Nat.mul_succ]; congr 1; omega
  generalize 2 ^ w * (b.toNat - 1) = X at *
  generalize 2 ^ w * b.toNat = Y at *
  generalize 2 ^ w = N at *
  omega

/-- A checked unsigned `@divCeil` by a nonzero divisor: the quotient rounded up. -/
@[fsym] theorem divCeil_step {a b : BitVec w} (h : b ≠ 0) :
    FTotalTriple P (StateT.lift (Zig.divCeil false a b) : MemM (BitVec w))
      (fun r => ⟪r.toNat = (a.toNat + b.toNat - 1) / b.toNat⟫ ⋆ P) := by
  have e : Zig.divCeil false a b = pure (BitVec.ofNat w ((a.toNat + b.toNat - 1) / b.toNat)) := by
    simp only [Zig.divCeil, h, Bool.false_eq_true, ↓reduceIte]
  rw [e]; exact read_val (Zig.toNat_ofNat_of_lt (divCeil_lt (BitVec.toNat_pos_of_ne_zero h)))

/-- An unsigned negation, which only `0` survives (any other value overflows). -/
@[fsym] theorem neg_step {a : BitVec w} {safe : Bool} (h : a.toNat = 0) :
    FTotalTriple P (StateT.lift (Zig.neg false a safe) : MemM (BitVec w))
      (fun r => ⟪r.toNat = 0⟫ ⋆ P) := by
  have ha : a = 0 := BitVec.eq_of_toNat_eq (by simpa using h)
  subst ha
  have e : Zig.neg false (0 : BitVec w) safe = pure 0 := by
    rw [Zig.neg, sub_ok (by simp)]; simp
  rw [e]; exact read_val (by simp)

/-- A checked `<<` (a width that is not a power of two) with its count below the width. -/
@[fsym] theorem shlChk_step {a : BitVec w} {b : BitVec m} (h : Zig.shiftCountOk w b = true) :
    FTotalTriple P (StateT.lift (Zig.shlChk a b) : MemM (BitVec w))
      (fun r => ⟪r = Zig.shl a b⟫ ⋆ P) :=
  result_step (fun h => ⟨Zig.shl a b, by simp [Zig.shlChk, h], rfl⟩) h

/-- A checked `>>` (a width that is not a power of two) with its count below the width, of
either signedness (an unsigned value by `toNat_shr_false`). -/
@[fsym] theorem shrChk_step {s : Bool} {a : BitVec w} {b : BitVec m}
    (h : Zig.shiftCountOk w b = true) :
    FTotalTriple P (StateT.lift (Zig.shrChk s a b) : MemM (BitVec w))
      (fun r => ⟪r = Zig.shr s a b⟫ ⋆ P) :=
  result_step (fun h => ⟨Zig.shr s a b, by simp [Zig.shrChk, h], rfl⟩) h

/-- An unsigned `@shlExact` that shifts out no set bit. -/
@[fsym] theorem shlExact_step {a : BitVec w} {b : BitVec m} (hc : Zig.shiftCountOk w b = true)
    (h : a.toNat * 2 ^ b.toNat < 2 ^ w) :
    FTotalTriple P (StateT.lift (Zig.shlExact false a b) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat * 2 ^ b.toNat⟫ ⋆ P) := by
  have hv : (a <<< b.toNat).toNat = a.toNat * 2 ^ b.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]
  have hb : Zig.shr false (a <<< b.toNat) b = a := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_shr_false, hv, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have e : Zig.shlExact false a b = pure (a <<< b.toNat) := by
    simp [Zig.shlExact, hc, hb]
  rw [e]; exact read_val hv

/-- An unsigned `@shrExact` that shifts out no set bit. -/
@[fsym] theorem shrExact_step {a : BitVec w} {b : BitVec m} (hc : Zig.shiftCountOk w b = true)
    (h : a.toNat % 2 ^ b.toNat = 0) :
    FTotalTriple P (StateT.lift (Zig.shrExact false a b) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat / 2 ^ b.toNat⟫ ⋆ P) := by
  have hb : Zig.shl (Zig.shr false a b) b = a := by
    apply BitVec.eq_of_toNat_eq
    rw [Zig.shl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_shr_false,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h), Nat.mod_eq_of_lt a.isLt]
  have e : Zig.shrExact false a b = pure (Zig.shr false a b) := by
    simp [Zig.shrExact, hc, hb]
  rw [e]; exact read_val (toNat_shr_false a b)

/-! ## Signed -/

/-- A signed `@divTrunc` (`/` of signed integers) by a nonzero divisor, not `minInt / -1`. -/
@[fsym] theorem divTrunc_signed_step (a b : BitVec w) (h0 : b ≠ 0) (h : a.sdivOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.divTrunc true a b) : MemM (BitVec w))
      (fun v => ⟪v = a.sdiv b⟫ ⋆ P) :=
  result_step (pre := b ≠ 0 ∧ a.sdivOverflow b = false)
    (fun ⟨h0, h⟩ => ⟨a.sdiv b, by simp only [Zig.divTrunc, h0, h, Bool.false_eq_true, ↓reduceIte], rfl⟩) ⟨h0, h⟩

/-- A signed `@divFloor` by a nonzero divisor, not `minInt / -1`: the floored quotient. -/
@[fsym] theorem divFloor_signed_step (a b : BitVec w) (h0 : b ≠ 0) (h : a.sdivOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.divFloor true a b) : MemM (BitVec w))
      (fun v => ⟪v = BitVec.ofInt w (Int.fdiv a.toInt b.toInt)⟫ ⋆ P) :=
  result_step (pre := b ≠ 0 ∧ a.sdivOverflow b = false)
    (fun ⟨h0, h⟩ => ⟨_, by simp only [Zig.divFloor, h0, h, Bool.false_eq_true, ↓reduceIte], rfl⟩) ⟨h0, h⟩

/-- A signed `@divCeil` by a nonzero divisor, not `minInt / -1`: the quotient rounded up. -/
@[fsym] theorem divCeil_signed_step (a b : BitVec w) (h0 : b ≠ 0) (h : a.sdivOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.divCeil true a b) : MemM (BitVec w))
      (fun v => ⟪v = BitVec.ofInt w (-Int.fdiv (-a.toInt) b.toInt)⟫ ⋆ P) :=
  result_step (pre := b ≠ 0 ∧ a.sdivOverflow b = false)
    (fun ⟨h0, h⟩ => ⟨_, by simp only [Zig.divCeil, h0, h, Bool.false_eq_true, ↓reduceIte], rfl⟩) ⟨h0, h⟩

/-- A signed `@divExact` by a nonzero divisor, not `minInt / -1`, whose quotient is exact. -/
@[fsym] theorem divExact_signed_step (a b : BitVec w) (h0 : b ≠ 0) (h : a.sdivOverflow b = false)
    (hx : a.sdiv b * b = a) :
    FTotalTriple P (StateT.lift (Zig.divExact true a b) : MemM (BitVec w))
      (fun v => ⟪v = a.sdiv b⟫ ⋆ P) :=
  result_step (pre := b ≠ 0 ∧ a.sdivOverflow b = false ∧ a.sdiv b * b = a)
    (fun ⟨h0, h, hx⟩ => ⟨a.sdiv b, by simp only [Zig.divExact, h0, h, hx, decide_false, Bool.true_and, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte], rfl⟩)
    ⟨h0, h, hx⟩

/-- A signed `@rem` by a nonzero divisor, not `minInt % -1`: the remainder with the sign of `a`. -/
@[fsym] theorem rem_signed_step (a b : BitVec w) (h0 : b ≠ 0) (h : Zig.remOverflows a b = false) :
    FTotalTriple P (StateT.lift (Zig.rem true a b) : MemM (BitVec w))
      (fun v => ⟪v = a.srem b⟫ ⋆ P) :=
  result_step (pre := b ≠ 0 ∧ Zig.remOverflows a b = false)
    (fun ⟨h0, h⟩ => ⟨a.srem b, by simp only [Zig.rem, h0, h, Bool.false_eq_true, ↓reduceIte], rfl⟩) ⟨h0, h⟩

/-- A signed `@mod` by a nonzero divisor, not `minInt % -1`: the remainder with the sign of `b`. -/
@[fsym] theorem mod_signed_step (a b : BitVec w) (h0 : b ≠ 0) (h : Zig.remOverflows a b = false) :
    FTotalTriple P (StateT.lift (Zig.mod true a b) : MemM (BitVec w))
      (fun v => ⟪v = a.smod b⟫ ⋆ P) :=
  result_step (pre := b ≠ 0 ∧ Zig.remOverflows a b = false)
    (fun ⟨h0, h⟩ => ⟨a.smod b, by simp only [Zig.mod, h0, h, Bool.false_eq_true, ↓reduceIte], rfl⟩) ⟨h0, h⟩

/-- A signed negation that does not overflow (not `minInt`), checked or plain. -/
@[fsym] theorem neg_signed_step (a : BitVec w) {safe : Bool} (h : (0 : BitVec w).ssubOverflow a = false) :
    FTotalTriple P (StateT.lift (Zig.neg true a safe) : MemM (BitVec w))
      (fun v => ⟪v = -a⟫ ⋆ P) :=
  result_step (fun h => ⟨-a, by simp only [Zig.neg, Zig.sub, h, Bool.false_eq_true, ↓reduceIte]; rfl, rfl⟩) h

/-- A signed `@shlExact` whose shift the arithmetic right shift undoes (no bit other than the
sign's copies shifted out). -/
@[fsym] theorem shlExact_signed_step {a : BitVec w} {b : BitVec m}
    (hc : Zig.shiftCountOk w b = true) (h : Zig.shr true (a <<< b.toNat) b = a) :
    FTotalTriple P (StateT.lift (Zig.shlExact true a b) : MemM (BitVec w))
      (fun v => ⟪v = a <<< b.toNat⟫ ⋆ P) :=
  result_step (pre := Zig.shiftCountOk w b = true ∧ Zig.shr true (a <<< b.toNat) b = a)
    (fun ⟨hc, h⟩ => ⟨a <<< b.toNat, by simp [Zig.shlExact, hc, h], rfl⟩) ⟨hc, h⟩

/-- A signed `@shrExact` that shifts out no set bit. -/
@[fsym] theorem shrExact_signed_step {a : BitVec w} {b : BitVec m}
    (hc : Zig.shiftCountOk w b = true) (h : Zig.shl (Zig.shr true a b) b = a) :
    FTotalTriple P (StateT.lift (Zig.shrExact true a b) : MemM (BitVec w))
      (fun v => ⟪v = Zig.shr true a b⟫ ⋆ P) :=
  result_step (pre := Zig.shiftCountOk w b = true ∧ Zig.shl (Zig.shr true a b) b = a)
    (fun ⟨hc, h⟩ => ⟨Zig.shr true a b, by simp [Zig.shrExact, hc, h], rfl⟩) ⟨hc, h⟩

/-! ## Signed operations on numbers that are not negative

A signed operation whose operands are not negative and whose result is a number of the type is the
unsigned one, and these rules state it so (`r.toNat = …`): a chain of such steps (nanoseconds from a
`timespec`) stays linear for the arithmetic solver, where the registered signed rules (`v = a + b`)
leave it the sign cases of a wide type. Not registered: a proof names them (`fsym [add_nonneg_step, …]`),
since the operands' sign is not in the operation. -/

/-- An `@intCast` of a number that is not negative, to a type with room for its double: the number. -/
theorem intCast_nonneg_step {a : BitVec w} {s₁ s₂ safe : Bool} (ha : 2 * a.toNat < 2 ^ w)
    (hm : 2 * a.toNat < 2 ^ m) :
    FTotalTriple P (StateT.lift (Zig.intCast s₁ s₂ m a safe) : MemM (BitVec m))
      (fun r => ⟪r.toNat = a.toNat⟫ ⋆ P) := by
  have hv : Zig.val s₁ a = (a.toNat : Int) := by
    cases s₁
    · rfl
    · exact BitVec.toInt_eq_toNat_of_lt ha
  refine result_step (pre := True) (fun _ => ⟨BitVec.ofNat m a.toNat, ?_, ?_⟩) trivial
  · have hr : Zig.intLo s₂ m ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ Zig.intHi s₂ m := by
      cases m with
      | zero => simp at hm; simp; omega
      | succ k =>
        rw [Nat.pow_succ] at hm
        have hk : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
        cases s₂
        · simp only [Zig.intLo_unsigned, Zig.intHi_unsigned, Int.pow_succ]; omega
        · simp only [Zig.intLo_signed_succ, Zig.intHi_signed_succ]; omega
    unfold Zig.intCast
    simp only [hv, hr, and_self, ↓reduceIte, BitVec.ofInt_natCast]
  · rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- Signed `+` of two numbers that are not negative, whose sum is a number of the type. -/
theorem add_nonneg_step {a b : BitVec w} {safe : Bool} (h : 2 * (a.toNat + b.toNat) < 2 ^ w) :
    FTotalTriple P (StateT.lift (Zig.add true a b safe) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat + b.toNat⟫ ⋆ P) := by
  refine result_step (pre := True) (fun _ => ⟨a + b, ?_, BitVec.toNat_add_of_lt (by omega)⟩) trivial
  have ho : a.saddOverflow b = false := by
    unfold BitVec.saddOverflow
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
    cases w with
    | zero => simp at h; simp; omega
    | succ k =>
      rw [Nat.pow_succ] at h
      have hk : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
      simp only [Nat.add_sub_cancel, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [Zig.add, ho]

/-- Signed `*` of two numbers that are not negative, whose product is a number of the type. -/
theorem mul_nonneg_step {a b : BitVec w} {safe : Bool} (ha : 2 * a.toNat < 2 ^ w)
    (hb : 2 * b.toNat < 2 ^ w) (h : 2 * (a.toNat * b.toNat) < 2 ^ w) :
    FTotalTriple P (StateT.lift (Zig.mul true a b safe) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat * b.toNat⟫ ⋆ P) := by
  refine result_step (pre := True) (fun _ => ⟨a * b, ?_, BitVec.toNat_mul_of_lt (by omega)⟩) trivial
  have ho : a.smulOverflow b = false := by
    unfold BitVec.smulOverflow
    rw [BitVec.toInt_eq_toNat_of_lt ha, BitVec.toInt_eq_toNat_of_lt hb, ← Int.natCast_mul]
    generalize a.toNat * b.toNat = p at h
    cases w with
    | zero => simp at h; simp; omega
    | succ k =>
      rw [Nat.pow_succ] at h
      have hk : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
      simp only [Nat.add_sub_cancel, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [Zig.mul, ho]

end Zig.Auto
