import Proofs.Variants.Gen
import ZigLean.Witness

/-!
# Specifications over the public module's types: `examples/variants/variants.zig`

The loop `totalArea` sums the areas of a slice of the tagged union `Shape`. Its theorem is stated
over specifications defined on the public module's generated types (`Shape.Defined`, `areaNat`,
`areaSum`) and proved by a hand walk that `fsym` cannot replace yet: the walk of the loop's step
needs the precondition `∀ x ∈ xs.toList, x.Defined` at the item it reads, which no rule
instantiates (ledger #variants-specs-fsym). A golden case's translation has its own copies of
these types, so it is proved over the public translation only; the 0.14.1 translation differs
from it in `scale` alone, which this theorem does not use. The other Variants theorems are walked
by `fsym` in `Proofs/Variants/Proofs.lean`, with per-case instances.
-/

namespace Variants

/-- A shape whose payload is defined: not one that a retag left undefined (`undef_*`, MM-13). -/
def Shape.Defined : Shape → Prop
  | .undef_circle .. | .undef_rect .. | .undef_square .. => False
  | _ => True

/-- The area of a shape as a natural number (`circle`: `3 * r * r`). -/
def areaNat : Shape → Nat
  | .circle r => 3 * r.toNat * r.toNat
  | .rect r => r.w.toNat * r.h.toNat
  | .square a => a.toNat * a.toNat
  | .empty | .undef_circle .. | .undef_rect .. | .undef_square .. => 0

/-- `area` is `areaNat` when it fits in `u64`. -/
theorem area_spec (s : Shape) (hs : s.Defined) (h : areaNat s < 2 ^ 64) :
    area s = pure (BitVec.ofNat 64 (areaNat s)) := by
  unfold area
  cases s with
  | circle r =>
    have hr := r.isLt
    simp only [areaNat] at h
    have h3 : 3 * r.toNat < 2 ^ 64 := by omega
    simp [zig_unfold, Shape.tag, Shape.get_circle, areaNat, Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt (show r.toNat < 2 ^ 64 by omega), Nat.not_le.mpr h3, Nat.not_le.mpr h]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt (show r.toNat < 2 ^ 64 by omega)]
  | rect rc =>
    have hw := rc.w.isLt
    have hh := rc.h.isLt
    simp only [areaNat] at h
    simp [zig_unfold, Shape.tag, Shape.get_rect, areaNat,
      Nat.mod_eq_of_lt (show rc.w.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show rc.h.toNat < 2 ^ 64 by omega), Nat.not_le.mpr h]
    congr 2
  | square a =>
    have ha := a.isLt
    simp only [areaNat] at h
    simp [zig_unfold, Shape.tag, Shape.get_square, areaNat,
      Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega), Nat.not_le.mpr h]
    congr 2
  | empty => rfl
  | undef_circle => cases hs
  | undef_rect => cases hs
  | undef_square => cases hs

/-! ## `totalArea`: a loop over a slice of unions -/

/-- The summed area of the first `k` shapes. -/
def areaSum (xs : Array Shape) (k : Nat) : Nat := ((xs.toList.take k).map areaNat).sum

theorem areaSum_le (xs : Array Shape) (k : Nat) :
    areaSum xs k ≤ (xs.toList.map areaNat).sum := by
  unfold areaSum
  conv => rhs; rw [← List.take_append_drop k xs.toList]
  rw [List.map_append, List.sum_append]
  omega

theorem totalArea_loop_step (xs : Array Shape) (hs : xs.size < 2 ^ 64)
    (hdef : ∀ x ∈ xs.toList, x.Defined) (hsum : (xs.toList.map areaNat).sum < 2 ^ 64) (s : totalAreaLocals)
    (hk : s.local3.toNat ≤ xs.size) (ht : s.total.toNat = areaSum xs s.local3.toNat) :
    ∃ e s', (totalArea.loop7 xs (Zig.len xs)).run s = pure (e, s') ∧
      (if totalArea.again7 e then
          (s'.local3.toNat ≤ xs.size ∧ s'.total.toNat = areaSum xs s'.local3.toNat) ∧
            xs.size - s'.local3.toNat < xs.size - s.local3.toNat
        else e = .br6 ∧ s'.total.toNat = areaSum xs xs.size) := by
  unfold totalArea.loop7
  have hm : xs.size % 18446744073709551616 = xs.size := Nat.mod_eq_of_lt (by omega)
  by_cases hlt : s.local3.toNat < xs.size
  · have hnext : areaSum xs (s.local3.toNat + 1) = areaSum xs s.local3.toNat +
        areaNat xs[s.local3.toNat] := by
      unfold areaSum
      rw [Zig.sum_take_succ _ _ _ (by simpa using hlt)]; simp
    have hle := areaSum_le xs (s.local3.toNat + 1)
    have harea : areaNat xs[s.local3.toNat] < 2 ^ 64 := by omega
    have hadd : ¬ 18446744073709551616 ≤ s.total.toNat + areaNat xs[s.local3.toNat] := by omega
    have hmod : areaNat xs[s.local3.toNat] % 18446744073709551616 = areaNat xs[s.local3.toNat] :=
      Nat.mod_eq_of_lt harea
    have hinc : ¬ 18446744073709551615 ≤ s.local3.toNat := by omega
    refine ⟨.rep7,
      { total := s.total + BitVec.ofNat 64 (areaNat xs[s.local3.toNat])
        local3 := s.local3 + 1 }, ?_, ?_⟩
    · simp [zig_unfold, Zig.len, Zig.index, hlt, hm, area_spec _ (hdef _ (Array.getElem_mem_toList hlt)) harea, hmod, hadd, hinc]
    · have h1 : (s.local3 + 1).toNat = s.local3.toNat + 1 := Zig.toNat_add_one _ (by omega)
      have htot : (s.total + BitVec.ofNat 64 (areaNat xs[s.local3.toNat])).toNat
          = s.total.toNat + areaNat xs[s.local3.toNat] := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmod]; omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [h1]; omega
      · rw [h1, htot, hnext, ht]
      · rw [h1]; omega
  · have heq : s.local3.toNat = xs.size := by omega
    refine ⟨.br6, s, ?_, ?_⟩
    · simp [zig_unfold, Zig.len, hlt, hm]
    · simp only [totalArea.again7, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, heq ▸ ht⟩

/-- `totalArea` returns the summed area of all shapes, and never panics, when the sum fits in
`u64`. -/
theorem totalArea_spec (xs : Array Shape) (hs : xs.size < 2 ^ 64)
    (hdef : ∀ x ∈ xs.toList, x.Defined) (hsum : (xs.toList.map areaNat).sum < 2 ^ 64) :
    ∃ r, totalArea xs = pure r ∧ r.toNat = (xs.toList.map areaNat).sum := by
  obtain ⟨⟨e, s'⟩, hrun, he, hpost⟩ := Zig.loop_spec (totalArea.loop7 xs (Zig.len xs))
    totalArea.again7
    (fun s => s.local3.toNat ≤ xs.size ∧ s.total.toNat = areaSum xs s.local3.toNat)
    (fun s => xs.size - s.local3.toNat)
    (fun r => r.1 = .br6 ∧ r.2.total.toNat = areaSum xs xs.size)
    (fun s h => totalArea_loop_step xs hs hdef hsum s h.1 h.2)
    { total := 0, local3 := 0 } (by simp [areaSum])
  subst he
  refine ⟨s'.total, ?_, ?_⟩
  · unfold totalArea
    change Zig.loop (totalArea.loop7 xs (Zig.len xs)) totalArea.again7 { total := 0, local3 := 0 }
      = some (Except.ok (totalAreaExit.br6, s')) at hrun
    simp only [zig_unfold]
    rw [hrun]
    simp [zig_unfold]
  · rw [hpost, areaSum, List.take_of_length_le (by simp)]



/-! ## Non-vacuity witnesses -/

nonvacuity_witness area_spec := ⟨.square 3, trivial, by decide, trivial⟩

end Variants
