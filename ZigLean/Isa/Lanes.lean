import ZigLean.Sha2

/-!
# The 32-bit lanes of a vector register (A02)

A 128-bit vector register as four 32-bit lanes, lane 0 in the lowest bits, which both x86_64 and
aarch64 use (Intel SDM vol. 1, 4.6; Arm ARM A1.4). The definitions name no instruction. The laws
are kernel proofs: `bv_decide` would bring in `Lean.ofReduceBool`.
-/

namespace Zig.Isa

/-- Lane `k` of four. -/
def lane (x : BitVec 128) (k : Nat) : BitVec 32 := x.extractLsb' (32 * k) 32

/-- The register with the lanes `a` (lowest), `b`, `c`, `d`. -/
def ofLanes (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

/-- Bit `i` of a register given by its lanes. -/
theorem getLsbD_ofLanes (a b c d : BitVec 32) (i : Nat) :
    (ofLanes a b c d).getLsbD i =
      if i < 32 then a.getLsbD i else if i < 64 then b.getLsbD (i - 32) else
      if i < 96 then c.getLsbD (i - 64) else d.getLsbD (i - 96) := by
  show ((((d ++ c) ++ b) ++ a : BitVec (32 + 32 + 32 + 32))).getLsbD i = _
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h1 : i < 32
  · simp [h1]
  by_cases h2 : i < 64
  · simp [h1, h2, show i - 32 < 32 by omega]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show i - 64 < 32 by omega]
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show ¬ i - 64 < 32 by omega]

/-- Bit `i` of a lane. -/
theorem getLsbD_lane (x : BitVec 128) (k i : Nat) :
    (lane x k).getLsbD i = (decide (i < 32) && x.getLsbD (32 * k + i)) := by
  simp [lane, BitVec.getLsbD_extractLsb']

@[simp] theorem lane_ofLanes_0 (a b c d : BitVec 32) : lane (ofLanes a b c d) 0 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane, getLsbD_ofLanes]; simp [hi]

@[simp] theorem lane_ofLanes_1 (a b c d : BitVec 32) : lane (ofLanes a b c d) 1 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane, getLsbD_ofLanes]; simp [hi, show 32 + i < 64 by omega]

@[simp] theorem lane_ofLanes_2 (a b c d : BitVec 32) : lane (ofLanes a b c d) 2 = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane, getLsbD_ofLanes]
  simp [hi, show ¬ 64 + i < 32 by omega, show ¬ 64 + i < 64 by omega, show 64 + i < 96 by omega]

@[simp] theorem lane_ofLanes_3 (a b c d : BitVec 32) : lane (ofLanes a b c d) 3 = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane, getLsbD_ofLanes]
  simp [hi, show ¬ 96 + i < 32 by omega, show ¬ 96 + i < 64 by omega, show ¬ 96 + i < 96 by omega]

theorem ofLanes_lane (x : BitVec 128) :
    ofLanes (lane x 0) (lane x 1) (lane x 2) (lane x 3) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_ofLanes, getLsbD_lane]
  by_cases h1 : i < 32
  · simp [h1]
  by_cases h2 : i < 64
  · simp [h1, h2, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show i - 64 < 32 by omega, show 64 + (i - 64) = i by omega]
  · simp [h1, h2, h3, show i - 96 < 32 by omega, show 96 + (i - 96) = i by omega]

/-- The small sigma functions of SHA-256 (FIPS 180-4, §4.1.2). -/
abbrev sigma0 : BitVec 32 → BitVec 32 := Sha2.smallSigma Sha2.sha256.sigma0
abbrev sigma1 : BitVec 32 → BitVec 32 := Sha2.smallSigma Sha2.sha256.sigma1

end Zig.Isa
