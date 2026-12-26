import Proofs.Errors.Inv
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Core.Witness
import ZigLean.Witness

/-!
# Proofs about `examples/errors/errors.zig`

`isDigit c` is the ASCII-digit range check; `digitSum s k` is the sum of the digit values of
the first `k` elements of `s`, as a natural number.
-/

open Errors
open scoped Zig

/-- ASCII digit predicate on a byte, as a `Nat` range check. -/
abbrev isDigit (c : BitVec 8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

/-- Sum of the digit values of the first `k` elements, as a natural number. Only meaningful
where every one of those elements satisfies `isDigit` (elsewhere the subtraction truncates). -/
def digitSum (s : Array (BitVec 8)) (k : Nat) : Nat :=
  ((s.toList.take k).map (fun c => c.toNat - 48)).sum

/-- `digitSum` as the sum of the generated invariant (`Proofs/Errors/Inv.lean`), over the items by index. -/
theorem digitSum_eq (s : Array (BitVec 8)) {k : Nat} (hk : k ≤ s.size) :
    digitSum s k = Zig.tsum k (fun u => s[u]!.toNat - 48) := by
  rw [Zig.tsum_items (fun c => c.toNat - 48) s hk, digitSum]

/-- The number of digits at the front of `s`: the items at which `sumDigits` goes on. -/
abbrev digits (s : Array (BitVec 8)) : Nat := Zig.prefixLen (fun _ y => 48 ≤ y.toNat ∧ y.toNat ≤ 57) s.toList

/-- `k` digits sum to at most `9 * k`. -/
theorem digits_sum_le (s : Array (BitVec 8)) {k : Nat} (hk : k ≤ digits s) :
    Zig.tsum k (fun u => s[u]!.toNat - 48) ≤ k * 9 := by
  refine Zig.tsum_le_mul fun u hu => ?_
  obtain ⟨hl, h⟩ := Zig.le_prefixLen_iff.mp hk
  have hs : u < s.size := by simp at hl; omega
  have := h u (by simpa using hs) hu
  rw [getElem!_pos s u hs]
  simp at this
  omega

/-- The whole of `s` is digits exactly when each item is one. -/
theorem digits_eq_size (s : Array (BitVec 8)) : digits s = s.size ↔ ∀ i < s.size, isDigit s[i]! := by
  have hle := Zig.prefixLen_le_length (fun _ y => 48 ≤ y.toNat ∧ y.toNat ≤ 57) s.toList
  rw [Array.length_toList] at hle
  refine ⟨fun h i hi => ?_, fun h => Nat.le_antisymm hle (Zig.le_prefixLen_iff.mpr ⟨by simp, fun j hj _ => ?_⟩)⟩
  · have := Zig.prefixLen_spec (show i < digits s by omega)
    simpa [getElem!_pos s i hi] using this
  · have hj : j < s.size := by simpa using hj
    simpa [getElem!_pos s j hj] using h j hj

/-- `parseDigit` never panics: it returns the digit value on `'0'..'9'`, else `error.NotDigit`. -/
theorem parseDigit_spec (c : BitVec 8) :
    parseDigit c = pure (if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then
        (.ok (c - 48) : Except Zig.ErrName (BitVec 8)) else .error "NotDigit") := by
  unfold parseDigit
  by_cases hlo : c.toNat < 48
  · have hnd : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by omega
    simp [zig_unfold, hlo, hnd]
  · by_cases hhi : 57 < c.toNat
    · have hnd : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by omega
      simp [zig_unfold, hlo, hhi, hnd]
    · have hd : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by omega
      simp [zig_unfold, hlo, hhi, hd]

/-- `digitOrZero` (`parseDigit` with `catch 0`) never panics. -/
theorem digitOrZero_spec (c : BitVec 8) :
    digitOrZero c = pure (if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then c - 48 else 0) := by
  unfold digitOrZero
  rw [parseDigit_spec]
  by_cases hd : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · simp [zig_unfold, hd, Zig.isNonErr, Zig.isErr, Zig.unwrapPayload]
  · simp [zig_unfold, hd, Zig.isNonErr, Zig.isErr, Zig.unwrapErr]

/-- `sumDigits` in the full-state logic: `fsym` walks the function, with the loop invariant that
`air2lean-invgen` generated (`Proofs/Errors/Inv.lean`: the sum over the digits so far, and the exit with
`parseDigit`'s error at the first other byte); the frame `P` stays outside. -/
theorem sumDigits_total (P : Zig.FAssn) (s : Array (BitVec 8)) (hs : s.size * 9 < 2 ^ 32) :
    Zig.FTotalTriple P (StateT.lift (sumDigits s) : Zig.MemM (Except Zig.ErrName (BitVec 32)))
      (fun r => ⟪match r with
        | .ok v => digits s = s.size ∧ v.toNat = Zig.tsum s.size (fun u => s[u]!.toNat - 48)
        | .error e => digits s < s.size ∧ e = "NotDigit"⟫ ⋆ P) := by
  -- (the sum fits where the loop adds a digit)
  have hfit : ∀ u (h : u < s.size), u < s.size → u < digits s →
      Zig.tsum u (fun u => s[u]!.toNat - 48) + (s[u].toNat - 48) < 2 ^ 32 := fun u h _ hu => by
    have := digits_sum_le s (Nat.succ_le_of_lt hu)
    rw [Zig.tsum_succ, getElem!_pos s u h] at this
    omega
  fsym

/-- For `s.size * 9 < 2^32`, `sumDigits` never panics: it returns the digit sum when every byte
is a digit, and `error.NotDigit` on the first non-digit byte. The bound covers the whole array
because a long run of digits before the first non-digit byte overflows the `u32` total. -/
theorem sumDigits_spec (s : Array (BitVec 8)) (hs : s.size * 9 < 2 ^ 32) :
    sumDigits s = pure (if ∀ i < s.size, isDigit s[i]! then
        (.ok (BitVec.ofNat 32 (digitSum s s.size)) : Except Zig.ErrName (BitVec 32))
      else .error "NotDigit") := by
  obtain ⟨r, hr, h⟩ := Zig.FTotalTriple.result_spec (by
    simpa only [Zig.Auto.sep_emp_eq'] using sumDigits_total .emp s hs)
  rw [hr]
  rcases r with e | v
  · rw [ite_eq_right fun hall => Nat.ne_of_lt h.1 ((digits_eq_size s).mpr hall), h.2]
  · have hv := h.2
    rw [← digitSum_eq s (Nat.le_refl _)] at hv
    rw [ite_eq_left ((digits_eq_size s).mp h.1), ← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Non-vacuity witnesses -/

nonvacuity_witness sumDigits_total :=
  ⟨Zig.FAssn.emp, #[], by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness sumDigits_spec := ⟨#[0x31, 0x32], by decide, trivial⟩
nonvacuity_witness Zig.unwrapPayload.eq_1 := ⟨Unit, (), trivial⟩
