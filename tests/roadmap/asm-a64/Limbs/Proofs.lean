import Limbs.Gen
import ZigLean.Sep.Full.AutoAll

/-!
# Two aarch64 asm blocks, proved from the instruction model (A02)

`Limbs/Gen.lean` is the translation of `limbs.zig` for aarch64-linux. Both blocks are defined
functions over `ZigLean/Isa/A64.lean`, so what they compute is proved, from the aarch64 half of
premise ASM-07 and no other fact about an instruction.

* `add256_spec`: the carry chain is the 256-bit sum: `out` holds its four limbs, the result is the
  carry; `a` and `b` are unchanged, and nothing else is written.
* `rem32_spec`: `udiv` and `msub` give the remainder, and `n` for a zero divisor.
-/

open Zig Zig.Full Zig.Full.FAssn Zig.Isa.A64

namespace Limbs

/-- The number whose little-endian 64-bit limbs are `l`. -/
def value : List (BitVec 64) → Nat
  | [] => 0
  | x :: l => x.toNat + 2 ^ 64 * value l

/-- The four low limbs of a number. -/
def limbs (n : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 n, BitVec.ofNat 64 (n / 2 ^ 64), BitVec.ofNat 64 (n / 2 ^ 128),
    BitVec.ofNat 64 (n / 2 ^ 192)]

attribute [-zig_unfold] Zig.Isa.A64.addWithCarry in
/-- The block of `add256` is the 256-bit addition. -/
theorem add256_block (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    let n := value [a0, a1, a2, a3] + value [b0, b1, b2, b3]
    airIsa_1378607901 a0 a1 a2 a3 b0 b1 b2 b3 =
      (BitVec.ofNat 64 (n / 2 ^ 256), BitVec.ofNat 64 n, BitVec.ofNat 64 (n / 2 ^ 64),
        BitVec.ofNat 64 (n / 2 ^ 128), BitVec.ofNat 64 (n / 2 ^ 192)) := by
  simp only [value]
  simp [zig_unfold]
  have h0 := addWithCarry_toNat a0 b0 false
  generalize addWithCarry a0 b0 false = s0 at *
  have h1 := addWithCarry_toNat a1 b1 s0.2.c
  generalize addWithCarry a1 b1 s0.2.c = s1 at *
  have h2 := addWithCarry_toNat a2 b2 s1.2.c
  generalize addWithCarry a2 b2 s1.2.c = s2 at *
  have h3 := addWithCarry_toNat a3 b3 s2.2.c
  generalize addWithCarry a3 b3 s2.2.c = s3 at *
  have := s0.1.isLt
  have := s1.1.isLt
  have := s2.1.isLt
  have := s3.1.isLt
  cases h : s3.2.c <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at * <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp <;> omega

/-- `add256` stores the 256-bit sum of `as` and `bs` to `out` and returns the carry. -/
theorem add256_spec (out a b : Ptr) (os as bs : List (BitVec 64)) (ho : os.length = 4)
    (ha : as.length = 4) (hb : bs.length = 4) :
    FTotalTriple (up (arr out os) ⋆ up (arr a as) ⋆ up (arr b bs)) (add256 out a b)
      (fun carry => ⟪carry = BitVec.ofNat 64 ((value as + value bs) / 2 ^ 256)⟫ ⋆
        up (arr out (limbs (value as + value bs))) ⋆ up (arr a as) ⋆ up (arr b bs)) := by
  match os, as, bs with
  | [o0, o1, o2, o3], [a0, a1, a2, a3], [b0, b1, b2, b3] =>
    fsym [add256_block]

/-- The quotient times the divisor, taken off: the remainder, also for a zero divisor. -/
theorem sub_udiv_mul {w : Nat} (n d : BitVec w) : n - n / d * d = n % d := by
  have ht : (n / d * d).toNat = n.toNat / d.toNat * d.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) n.isLt)]
  have hle : n / d * d ≤ n := by
    rw [BitVec.le_def, ht]
    exact Nat.div_mul_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle, ht, BitVec.toNat_umod]
  have := Nat.div_add_mod n.toNat d.toNat
  rw [Nat.mul_comm] at this
  omega

/-- `rem32` never faults, unlike `%` in Zig: a zero divisor gives `n`. -/
theorem rem32_spec (n d : BitVec 32) : rem32 n d = pure (if d = 0 then n else n % d) := by
  have h : (if d = 0 then n else n % d) = n - n / d * d := by
    rw [sub_udiv_mul]
    split
    · simp [*]
    · rfl
  rw [h]
  simp [rem32, zig_unfold]

end Limbs
