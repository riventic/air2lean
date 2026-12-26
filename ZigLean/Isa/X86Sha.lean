import ZigLean.Isa.X86Vector
import ZigLean.Sha2Lemmas

/-!
# The SHA-256 instructions of x86_64 compute SHA-256 (A02)

`sha256rnds2` is two rounds of the compression function of FIPS 180-4 (`ZigLean/Sha2.lean`) on the working
variables in the order `a b e f`, `c d g h` (`sha256rnds2_eq`), and `sha256msg1`, `palignr`, `paddd` and
`sha256msg2` give the next four words of the message schedule from the last sixteen (`sha256_schedule`).
Theorems about the functions of `ZigLean/Isa/X86Vector.lean`; that the CPU computes them is ASM-07.
-/

namespace Zig.Isa.X86

open Zig.Sha2

/-- The working variables `a b e f`, as `sha256rnds2` takes and gives them. -/
def abef (v : Vector (BitVec 32) 8) : BitVec 128 := ofLanes v[5] v[4] v[1] v[0]

/-- The working variables `c d g h`. -/
def cdgh (v : Vector (BitVec 32) 8) : BitVec 128 := ofLanes v[7] v[6] v[3] v[2]

theorem shaRound_eq (k m : BitVec 32) (v : Vector (BitVec 32) 8) :
    shaRound (m + k) v = round sha256 k m v := by
  have t : ch v[4] v[5] v[6] + bigSigma sha256.Sigma1 v[4] + (m + k) + v[7] =
      v[7] + bigSigma sha256.Sigma1 v[4] + ch v[4] v[5] v[6] + k + m := by ac_rfl
  have a : ∀ x, x + maj v[0] v[1] v[2] + bigSigma sha256.Sigma0 v[0] =
      x + (bigSigma sha256.Sigma0 v[0] + maj v[0] v[1] v[2]) := by intro x; ac_rfl
  simp only [shaRound, round, t, a, BitVec.add_comm _ v[3]]

/-- Two rounds move `a b e f` to `c d g h`. -/
theorem cdgh_round (k₀ m₀ k₁ m₁ : BitVec 32) (v : Vector (BitVec 32) 8) :
    cdgh (round sha256 k₁ m₁ (round sha256 k₀ m₀ v)) = abef v := rfl

/-- **`sha256rnds2` is two rounds of SHA-256.** -/
theorem sha256rnds2_eq {k₀ m₀ k₁ m₁ : BitVec 32} {xmm0 : BitVec 128} (h₀ : lane xmm0 0 = m₀ + k₀)
    (h₁ : lane xmm0 1 = m₁ + k₁) (v : Vector (BitVec 32) 8) :
    sha256rnds2 (abef v) (cdgh v) xmm0 = abef (round sha256 k₁ m₁ (round sha256 k₀ m₀ v)) := by
  have e : (#v[v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] : Vector (BitVec 32) 8) = v := by
    ext i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;> rfl
  simp only [sha256rnds2, abef, cdgh, lane_ofLanes_0, lane_ofLanes_1, lane_ofLanes_2, lane_ofLanes_3, h₀, h₁,
    shaRound_eq, e]

/-- Four consecutive words `W_t … W_{t+3}`, the first one in the lowest lane. -/
def words4 (W : Nat → BitVec 32) (t : Nat) : BitVec 128 := ofLanes (W t) (W (t + 1)) (W (t + 2)) (W (t + 3))

/-- `palignr` by one lane. -/
theorem palignr_4 (a b c d e f g h : BitVec 32) :
    palignr 4 (ofLanes a b c d) (ofLanes e f g h) = ofLanes b c d e := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [palignr, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    getLsbD_ofLanes, show 8 * (4 : BitVec 8).toNat = 32 from rfl, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 32
  · simp [h1, show 32 + i < 128 by omega, show 32 + i < 64 by omega]
  by_cases h2 : i < 64
  · simp [h1, h2, show 32 + i < 128 by omega, show ¬ 32 + i < 64 by omega, show 32 + i < 96 by omega,
      show 32 + i - 64 = i - 32 by omega]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show 32 + i < 128 by omega, show ¬ 32 + i < 64 by omega, show ¬ 32 + i < 96 by omega,
      show 32 + i - 96 = i - 64 by omega]
  · simp [h1, h2, h3, show ¬ 32 + i < 128 by omega, show 32 + i - 128 = i - 96 by omega,
      show i - 96 < 32 by omega]

/-- **The message schedule by the instructions**: the next four words from the last sixteen. -/
theorem sha256_schedule (M : Nat → BitVec 32) (t : Nat) :
    let W := words4 (schedule sha256 M)
    sha256msg2 (W (t + 12)) (paddd (sha256msg1 (W (t + 4)) (W t)) (palignr 4 (W (t + 8)) (W (t + 12)))) =
      W (t + 16) := by
  have next : ∀ j, schedule sha256 M (t + 16 + j) = smallSigma sha256.sigma1 (schedule sha256 M (t + 14 + j)) +
      schedule sha256 M (t + 9 + j) + smallSigma sha256.sigma0 (schedule sha256 M (t + 1 + j)) +
      schedule sha256 M (t + j) := by
    intro j
    rw [schedule_ge (by omega)]
    simp only [show t + 16 + j - 2 = t + 14 + j by omega, show t + 16 + j - 7 = t + 9 + j by omega,
      show t + 16 + j - 15 = t + 1 + j by omega, show t + 16 + j - 16 = t + j by omega]
  have n0 := next 0
  have n1 := next 1
  have n2 := next 2
  have n3 := next 3
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at n0 n1 n2 n3
  simp only [words4, sha256msg2, paddd, sha256msg1, palignr_4, lane_ofLanes_0, lane_ofLanes_1, lane_ofLanes_2,
    lane_ofLanes_3, Nat.add_assoc, Nat.reduceAdd]
  have e0 : schedule sha256 M (t + 9) + (schedule sha256 M t + smallSigma sha256.sigma0 (schedule sha256 M (t + 1))) +
      smallSigma sha256.sigma1 (schedule sha256 M (t + 14)) = schedule sha256 M (t + 16) := by rw [n0]; ac_rfl
  have e1 : schedule sha256 M (t + 10) + (schedule sha256 M (t + 1) + smallSigma sha256.sigma0 (schedule sha256 M (t + 2))) +
      smallSigma sha256.sigma1 (schedule sha256 M (t + 15)) = schedule sha256 M (t + 17) := by rw [n1]; ac_rfl
  rw [e0, e1]
  congr 1
  · rw [n2]; ac_rfl
  · rw [n3]; ac_rfl

end Zig.Isa.X86
