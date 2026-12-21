import Proofs.Basic.Common
import Proofs.Basic.Inv
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.Witness
import ZigLean.Witness

/-!
# Proofs about `examples/basic/basic.zig`

Each theorem is about the generated code in `Gen.lean`, so it holds for the Zig function to the
extent the translation is faithful (see the differential tests in `tests/diff/`).
-/

open Basic
open scoped Zig.Full
open Zig (MemM)
open Zig.Full (FAssn FTotalTriple)

theorem tardiness_spec (a b : BitVec 32) :
    tardiness a b = pure (if b.toNat < a.toNat then a - b else 0) := by
  unfold tardiness
  by_cases h : b.toNat < a.toNat
  · have : ¬ a.toNat < b.toNat := by omega
    simp [zig_unfold, h, this]
  · simp [zig_unfold, h]

theorem scale_spec (a : BitVec 32) (b : BitVec 8) :
    scale a b = if a.toNat * b.toNat ≥ 2 ^ 32 then throw .overflow
                else pure (a * b.setWidth 32) := by
  unfold scale
  have hb : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by have := b.isLt; omega)
  by_cases h : a.toNat * b.toNat ≥ 2 ^ 32
  · have h' : 4294967296 ≤ a.toNat * b.toNat := h
    simp [zig_unfold, hb, h']
  · have h' : ¬ 4294967296 ≤ a.toNat * b.toNat := h
    simp [zig_unfold, hb, h']

theorem classify_le_two (x : BitVec 8) : ∃ r, classify x = pure r ∧ r.toNat ≤ 2 := by
  unfold classify
  by_cases h0 : x = 0
  · exact ⟨0, by simp [zig_unfold, h0], by decide⟩
  · have h0' : ¬ x = 0#8 := h0
    by_cases h9 : x.toNat ≤ 9
    · refine ⟨1, ?_, by decide⟩
      have h1 : 1 ≤ x.toNat := by
        have : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      simp [zig_unfold, h0', Zig.le, BitVec.ule, h1, h9]
    · refine ⟨2, ?_, by decide⟩
      simp [zig_unfold, h0', Zig.le, BitVec.ule, h9]

theorem weightedTardiness_ok (j : Job) (start : BitVec 32)
    (h1 : start.toNat + j.duration.toNat < 2 ^ 32)
    (h2 : (start.toNat + j.duration.toNat - j.due.toNat) * j.weight.toNat < 2 ^ 32) :
    ∃ r, weightedTardiness j start = pure r ∧
      r.toNat = (start.toNat + j.duration.toNat - j.due.toNat) * j.weight.toNat := by
  unfold weightedTardiness
  have hw := j.weight.isLt
  have hwm : j.weight.toNat % 4294967296 = j.weight.toNat := Nat.mod_eq_of_lt (by omega)
  have hadd : ¬ 4294967296 ≤ start.toNat + j.duration.toNat := by omega
  have hsum : (start + j.duration).toNat = start.toNat + j.duration.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h1
  by_cases hlt : j.due.toNat < start.toNat + j.duration.toNat
  · have hsub : (start + j.duration - j.due).toNat = start.toNat + j.duration.toNat - j.due.toNat := by
      rw [BitVec.toNat_sub, hsum]; omega
    have hmul : ¬ 4294967296 ≤ (start + j.duration - j.due).toNat * j.weight.toNat := by
      rw [hsub]; omega
    refine ⟨(start + j.duration - j.due) * j.weight.setWidth 32, ?_, ?_⟩
    · have hmod : (4294967296 - j.due.toNat + (start.toNat + j.duration.toNat)) % 4294967296
          = start.toNat + j.duration.toNat - j.due.toNat := by omega
      have hm : ¬ 4294967296 ≤ (4294967296 - j.due.toNat + (start.toNat + j.duration.toNat)) % 4294967296
          * j.weight.toNat := by rw [hmod]; omega
      simp [zig_unfold, tardiness_spec, hadd, hsum, hlt, hwm, hm]
    · rw [BitVec.toNat_mul, BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (a := j.weight.toNat) (by omega)]
      exact Nat.mod_eq_of_lt h2
  · refine ⟨0, ?_, ?_⟩
    · simp [zig_unfold, tardiness_spec, hadd, hsum, hlt, hwm]
    · have hz : start.toNat + j.duration.toNat - j.due.toNat = 0 := by omega
      simp [zig_unfold, hz]

/-- `sum` in `FTotalTriple`, inlined under `StateT.lift`: `fsym` walks its loop with the invariant
that `air2lean-invgen` generated (`Proofs/Basic/Inv.lean`, a fold over the items), for an input
whose sum fits in `u64`; the frame `P` stays outside. -/
theorem sum_total (P : FAssn) (xs : Array (BitVec 32)) (hs : xs.size < 2 ^ 64)
    (hsum : (xs.toList.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple P (StateT.lift (sum xs) : MemM (BitVec 64))
      (fun r => ⟪r.toNat = (xs.toList.map BitVec.toNat).sum⟫ ⋆ P) := by
  fsym

nonvacuity_witness sum_total :=
  ⟨Zig.Full.FAssn.emp, #[1, 2], by decide, by decide, Zig.Witness.FAdmit.of_emp⟩

/-- `sum` never panics for fewer than 2^32 elements, and returns the exact sum. -/
theorem sum_spec (xs : Array (BitVec 32)) (hs : xs.size < 2 ^ 32) :
    ∃ r, sum xs = pure r ∧ r.toNat = (xs.toList.map BitVec.toNat).sum := by
  have h := list_sum_le xs.toList
  rw [Array.length_toList] at h
  refine FTotalTriple.result_spec ?_
  simpa only [Zig.Full.Auto.sep_emp_eq'] using sum_total .emp xs (by omega) (by omega)
