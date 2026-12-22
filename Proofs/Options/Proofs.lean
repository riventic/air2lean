import Proofs.Options.Inv
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.Init
import ZigLean.Sep.Full.Witness
import ZigLean.Witness

/-!
# Proofs about `examples/options/options.zig`

`find` returns the first index of `x` in `xs`, or `none`. `findOr` defaults to `xs.size` when
absent. `firstIndexPlusOne` panics when `x` is absent.
-/

open Options
open scoped Zig.Full
open Zig (MemM)
open Zig.Full (FAssn FTotalTriple prefixLen prefixLen_spec prefixLen_stop prefixLen_le_length)

/-- `find` in `FTotalTriple`, inlined under `StateT.lift`: `fsym` walks its loop with the invariant
`air2lean-invgen` generated (`Proofs/Options/Inv.lean`, a bounded search), over the length of the
longest prefix without `x`. -/
theorem find_total (xs : Array (BitVec 32)) (x : BitVec 32) (hs : xs.size < 2 ^ 64) :
    FTotalTriple FAssn.emp (StateT.lift (find xs x) : MemM (Option (BitVec 64)))
      (fun r => ⟪match r with
        | some i => i.toNat = prefixLen (fun _ v => v ≠ x) xs.toList ∧ i.toNat < xs.size
        | none => prefixLen (fun _ v => v ≠ x) xs.toList = xs.size⟫) := by
  fsym

nonvacuity_witness find_total :=
  ⟨#[1, 2], 2, by decide, Zig.Witness.FAdmit.of_emp⟩

/-- `find` never panics for fewer than `2 ^ 64` elements, and returns the first index of `x`
in `xs`, or `none` iff `x` is absent. -/
theorem find_spec (xs : Array (BitVec 32)) (x : BitVec 32) (hs : xs.size < 2 ^ 64) :
    ∃ r, find xs x = pure r ∧
      (∀ i, r = some i → i.toNat < xs.size ∧ xs[i.toNat]! = x ∧ ∀ j < i.toNat, xs[j]! ≠ x) ∧
      (r = none → ∀ j < xs.size, xs[j]! ≠ x) := by
  obtain ⟨r, hr, hp⟩ := (find_total xs x hs).result_spec
  have below : ∀ j < prefixLen (fun _ v => v ≠ x) xs.toList, xs[j]! ≠ x := fun j hj => by
    have hl : j < xs.size := Nat.lt_of_lt_of_le hj (prefixLen_le_length _ _)
    rw [getElem!_pos xs j hl]
    simpa using prefixLen_spec hj
  refine ⟨r, hr, ?_, ?_⟩
  · rintro i rfl
    obtain ⟨hi, hlt⟩ := hp
    refine ⟨hlt, ?_, fun j hj => below j (hi ▸ hj)⟩
    have hx := prefixLen_stop (P := fun _ v => v ≠ x) (ws := xs.toList) (hi ▸ hlt)
    rw [getElem!_pos xs i.toNat hlt]
    simpa [← hi] using hx
  · rintro rfl j hj
    exact below j (Nat.lt_of_lt_of_eq hj (Eq.symm hp))

/-- `findOr` matches `find`, defaulting to `xs.size` when `x` is absent. -/
theorem findOr_spec (xs : Array (BitVec 32)) (x : BitVec 32) (hs : xs.size < 2 ^ 64) :
    ∃ r, find xs x = pure r ∧
      findOr xs x = pure (match r with | some i => i | none => BitVec.ofNat 64 xs.size) := by
  obtain ⟨r, hr, -, -⟩ := find_spec xs x hs
  refine ⟨r, hr, ?_⟩
  unfold findOr
  simp only [zig_unfold]
  rw [hr]
  cases r with
  | some i => simp [zig_unfold, Zig.optPayload]
  | none => simp [zig_unfold, Zig.len]

/-- `firstIndexPlusOne` panics (`.?` on `null`: `unwrapNull`) when `x` is absent from `xs`. -/
theorem firstIndexPlusOne_absent (xs : Array (BitVec 32)) (x : BitVec 32)
    (hs : xs.size < 2 ^ 64) (h : ∀ j < xs.size, xs[j]! ≠ x) :
    firstIndexPlusOne xs x = throw .panic := by
  obtain ⟨r, hr, hsome, -⟩ := find_spec xs x hs
  have hrn : r = none := by
    cases r with
    | none => rfl
    | some i =>
      exfalso
      obtain ⟨hib, hxi, -⟩ := hsome i rfl
      exact h i.toNat hib hxi
  subst hrn
  unfold firstIndexPlusOne
  simp only [zig_unfold]
  rw [hr]
  simp [zig_unfold]
