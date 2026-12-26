import ZigLean.SimpAttr

/-!
# `BitVec` facts in the simp set of an x86_64 block

They remove the cuts and the `Nat` round trip of `div` for operands that came from narrower
`BitVec`s (`ZigLean/Isa/X86.lean`). They are arithmetic and name no instruction: `simp [zig_unfold]`
also uses them in proofs about functions without inline asm, which do not rest on an instruction
model for it.
-/

namespace Zig.Isa.X86

/-- A `BitVec n` as a number is below every `k ≥ 2 ^ n`: the cuts of a read vanish. -/
@[zig_unfold] theorem toNat_mod_of_pow_le {n : Nat} (v : BitVec n) {k : Nat} (h : 2 ^ n ≤ k) :
    v.toNat % k = v.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt h)

/-- The quotient of `div` with a zero upper half is `BitVec` division. -/
@[zig_unfold] theorem ofNat_toNat_div {n : Nat} (a b : BitVec n) :
    BitVec.ofNat n (a.toNat / b.toNat) = a / b := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]

/-- The remainder of `div` with a zero upper half is `BitVec` remainder. -/
@[zig_unfold] theorem ofNat_toNat_mod {n : Nat} (a b : BitVec n) :
    BitVec.ofNat n (a.toNat % b.toNat) = a % b := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]

/-- A quotient of an `n`-bit dividend fits `n` bits: no #DE for overflow. -/
@[zig_unfold] theorem pow_le_toNat_div {n : Nat} (a : BitVec n) (d : Nat) {k : Nat}
    (h : 2 ^ n ≤ k) : (k ≤ a.toNat / d) = False :=
  eq_false (Nat.not_le.mpr
    (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt) h))

@[zig_unfold] theorem toNat_eq_zero {n : Nat} (a : BitVec n) : (a.toNat = 0) = (a = 0) := by
  apply propext
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa using h
  · intro h
    simp [h]

end Zig.Isa.X86
