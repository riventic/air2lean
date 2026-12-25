import ZigLean.BitCast
import ZigLean.Permutation
import ZigLean.Sha2

/-!
# Laws of the SHA-2 compression function (A02)

For every member of the family: the equations of the message schedule (`schedule_lt`, `schedule_ge`)
and of the rounds (`rounds_succ`), the other forms in which implementations write `Ch` and `Maj`, a rotation
by two shifts (`rotateRight_shifts`), and a big-endian load of a word (`byteSwap_ofLanes`).
-/

namespace Zig.Sha2

variable {w : Nat} {P : Params w}

theorem schedule_lt {M : Nat → BitVec w} {t : Nat} (h : t < 16) : schedule P M t = M t := by
  rw [schedule, ite_eq_left h]

theorem schedule_ge {M : Nat → BitVec w} {t : Nat} (h : 16 ≤ t) :
    schedule P M t = smallSigma P.sigma1 (schedule P M (t - 2)) + schedule P M (t - 7) +
      smallSigma P.sigma0 (schedule P M (t - 15)) + schedule P M (t - 16) := by
  rw [schedule, ite_eq_right (by omega)]

/-- `Ch` with one `and`. -/
theorem ch_eq (x y z : BitVec w) : z ^^^ (x &&& (y ^^^ z)) = ch x y z := by
  ext i hi
  simp only [ch, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

/-- `Maj` with `and` and `or`. -/
theorem maj_eq (x y z : BitVec w) : x &&& (y ||| z) ||| y &&& z = maj x y z := by
  ext i hi
  simp only [maj, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

/-- A rotation by two shifts, as `std.math.rotr` computes it: the count to the left is `1 + ~r`, which is
`w - r` modulo the width, so a count of `0` shifts neither side. -/
theorem rotateRight_shifts {k : Nat} (hw : w = 2 ^ k) (x : BitVec w) (r : BitVec k) :
    x >>> r.toNat ||| x <<< (1 + ~~~r).toNat = x.rotateRight r.toNat := by
  subst hw
  have hr := r.isLt
  have e : (1 + ~~~r).toNat = (2 ^ k - r.toNat) % 2 ^ k := by
    rw [BitVec.toNat_add, BitVec.toNat_not, show (1 : BitVec k) = BitVec.ofNat k 1 from rfl, BitVec.toNat_ofNat, Nat.mod_add_mod]
    congr 1; omega
  rw [e, BitVec.rotateRight_def, Nat.mod_eq_of_lt hr]
  by_cases h : r.toNat = 0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem rounds_zero (W : Nat → BitVec w) (H : Vector (BitVec w) 8) : rounds P W H 0 = H := rfl

theorem rounds_succ (W : Nat → BitVec w) (H : Vector (BitVec w) 8) (t : Nat) :
    rounds P W H (t + 1) = round P (P.K.getD t 0) (W t) (rounds P W H t) := rfl

/-- The byte `j` (from the top) of a big-endian word. -/
theorem getLsbD_word {n : Nat} (bs : List (BitVec 8)) (hw : bs.length * 8 ≤ n) {j k : Nat}
    (hj : j < bs.length) (hk : k < 8) :
    (word n bs).getLsbD (8 * (bs.length - 1 - j) + k) = bs[j].getLsbD k := by
  suffices aux : ∀ (bs : List (BitVec 8)) (acc : BitVec n), bs.length * 8 ≤ n → ∀ i, i < n →
      (bs.foldl (fun (acc : BitVec n) b => acc <<< 8 ||| b.setWidth n) acc).getLsbD i =
        if h : i < 8 * bs.length then (bs[bs.length - 1 - i / 8]'(by omega)).getLsbD (i % 8)
        else acc.getLsbD (i - 8 * bs.length) by
    rw [word, aux bs 0 hw _ (by omega), dite_eq_left (by omega)]
    have e1 : bs.length - 1 - (8 * (bs.length - 1 - j) + k) / 8 = j := by omega
    have e2 : (8 * (bs.length - 1 - j) + k) % 8 = k := by omega
    simp only [e1, e2]
  intro bs
  induction bs with
  | nil => intro acc _ i _; simp
  | cons b bs ih =>
    intro acc h i hi
    simp only [List.length_cons] at h ⊢
    rw [List.foldl_cons, ih _ (by omega) i hi]
    by_cases h1 : i < 8 * bs.length
    · rw [dite_eq_left h1, dite_eq_left (by omega)]
      have e : bs.length + 1 - 1 - i / 8 = (bs.length - 1 - i / 8) + 1 := by omega
      simp only [e, List.getElem_cons_succ]
    · rw [dite_eq_right h1, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      by_cases h2 : i < 8 * (bs.length + 1)
      · have e : bs.length - i / 8 = 0 := by omega
        have e' : i - 8 * bs.length = i % 8 := by omega
        have l : i % 8 < 8 := Nat.mod_lt _ (by decide)
        have l' : i % 8 < n := by omega
        simp [h2, e, e', l, l']
      · rw [dite_eq_right h2, BitVec.getLsbD_of_ge b _ (by omega)]
        have e : i - 8 * bs.length - 8 = i - 8 * (bs.length + 1) := by omega
        simp [show ¬ i - 8 * bs.length < 8 by omega, show i - 8 * bs.length < n by omega, e]

/-- **A big-endian load of a word**, as `std.mem.readInt` computes it: the bytes in memory order as an
integer, swapped. -/
theorem byteSwap_ofLanes {n : Nat} (v : Vector (BitVec 8) n) :
    byteSwap (BitCast.ofLanes v) = word (n * 8) v.toList := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl : v.toList.length = n := v.length_toList
  rw [byteSwap_bit _ _ hi, byteSwapIndex, Nat.mul_div_cancel _ (by decide), Nat.mul_comm (n - 1 - i / 8) 8,
    BitCast.getLsbD_ofLanes _ _ _ (by omega) (Nat.mod_lt _ (by decide))]
  have := getLsbD_word (n := n * 8) v.toList (by omega) (j := n - 1 - i / 8) (k := i % 8) (by omega)
    (Nat.mod_lt _ (by decide))
  rw [show 8 * (v.toList.length - 1 - (n - 1 - i / 8)) + i % 8 = i by omega] at this
  rw [this]; simp

end Zig.Sha2
