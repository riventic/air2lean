import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.Cost

/-!
# The `reverse` loop of `examples/slices/slices.zig`, for every translation

The parts of the Slices proofs that name no translation. `counter` is the global of `bump`, which
a start memory owns (`counter_first`). `Slices.Reverse.loop` is the proof of the in-place reverse loop, stated once over the loop's code:
its locals `L` with the two indices `i` and `j`, its body, and its exits `rep` (again) and `brk`
(done). A translation gives two facts about its own body, each a walk by `fsym`: an iteration with
`i < j` swaps the two items and moves the indices (`Swaps`), and the other iteration exits
(`Exits`). `Proofs/Slices/Sep.lean` (the public translation) and `Proofs/Slices/SepCases.lean`
(each golden case with its own translation) are the instances.
-/

open Zig Zig.Full FAssn

/-- The global `counter` is block 0 of `mem0 σ`. -/
abbrev counter : Ptr := ⟨some 0, 0⟩

/-- A start memory whose first global is a `u32` 0 owns it at `counter`, for every placement `σ`
and whatever globals follow: its address is only known to be 4-aligned. A translation's `mem0` is
such a memory. -/
theorem counter_first (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    ∃ h hF, Heap.Disjoint h hF ∧
      (Mem.ofGlobals σ ((Enc.encode (0 : BitVec 32), 4, .global) :: gs)).heap = h ∪ hF ∧
      pts counter 4 (0 : BitVec 32) h := by
  obtain ⟨A, hb⟩ : ∃ A, (Mem.ofGlobals σ ((Enc.encode (0 : BitVec 32), 4, .global) :: gs)).blocks[0]? =
      some ⟨Enc.encode (0 : BitVec 32), 4, .global, true, A⟩ :=
    ⟨_, by simp [Mem.ofGlobals_getElem?]; rfl⟩
  have hA : A % 4 = 0 := by simpa using Mem.ofGlobals_addr_mod hb (by simp)
  obtain ⟨h, hF, hd, hm, hbytes⟩ := Mem.heap_split hb rfl
  refine ⟨h, hF, hd, hm, A, _, _, _, by simpa using hA, LawfulEnc.size_encode _,
    LawfulEnc.decode_encode _, hbytes, by simp⟩

namespace Slices.Reverse

variable {L E : Type}

/-- The invariant of the `reverse` loop: the items before `i` and after `j` are swapped, the
others are as at the start. -/
def inv (i j : L → BitVec 64) (p : Ptr) (vs : List (BitVec 32)) (s : L) : FAssn :=
  FAssn.ex fun ws : List (BitVec 32) =>
    ⟪ws.length = vs.length ∧ (i s).toNat + (j s).toNat + 1 = vs.length ∧
      ∀ k, k < vs.length →
        ws[k]? = if k < (i s).toNat ∨ (j s).toNat < k then vs[vs.length - 1 - k]? else vs[k]?⟫ ⋆
    (up (arr p ws) ⋆ plain)

/-- The number of iterations that are left. -/
def meas (i j : L → BitVec 64) (s : L) : Nat := (j s).toNat + 1 - (i s).toNat

/-- An iteration with `i < j`: items `i` and `j` of the `n` items at `p` are swapped, `i` goes up
and `j` down, and the loop goes on (`rep`). -/
def Swaps (i j : L → BitVec 64) (body : MM L E) (rep : E) (p : Ptr) (n : Nat) : Prop :=
  ∀ (ws : List (BitVec 32)) (s : L) (_ : (i s).toNat < (j s).toNat) (hj : (j s).toNat < ws.length),
    ws.length = n →
    FTotalTriple (up (arr p ws) ⋆ plain) (body.run s)
      (fun r => ⟪r.1 = rep ∧ (i r.2).toNat = (i s).toNat + 1 ∧ (j r.2).toNat + 1 = (j s).toNat⟫ ⋆
        (up (arr p ((ws.set (i s).toNat ws[(j s).toNat]).set (j s).toNat ws[(i s).toNat])) ⋆ plain))

/-- The iteration with `j ≤ i`: the loop exits (`brk`) with its locals and the memory unchanged. -/
def Exits (i j : L → BitVec 64) (body : MM L E) (brk : E) : Prop :=
  ∀ (R : FAssn) (s : L), ¬ (i s).toNat < (j s).toNat →
    FTotalTriple (R ⋆ plain) (body.run s) (fun r => ⟪r = (brk, s)⟫ ⋆ (R ⋆ plain))

/-- One iteration of the loop keeps the invariant and lowers the measure, or exits with the
items in the other order. -/
theorem step (i j : L → BitVec 64) (body : MM L E) (again : E → Bool) (rep brk : E)
    (hrep : again rep = true) (hbrk : again brk = false) (p : Ptr) (vs : List (BitVec 32))
    (hswap : Swaps i j body rep p vs.length) (hexit : Exits i j body brk) (s : L) :
    FTotalTriple (inv i j p vs s) (body.run s)
      (fun r => if again r.1 then ⟪meas i j r.2 < meas i j s⟫ ⋆ inv i j p vs r.2
        else ⟪r.1 = brk⟫ ⋆ (up (arr p vs.reverse) ⋆ plain)) := by
  refine FTotalTriple.ex fun ws => FTotalTriple.lift fun ⟨hwl, hij, hk⟩ => ?_
  by_cases hlt : (i s).toNat < (j s).toNat
  · have hjn : (j s).toNat < ws.length := by omega
    have hin : (i s).toNat < ws.length := by omega
    refine (hswap ws s hlt hjn hwl).post fun ⟨e, t⟩ _ h => ?_
    obtain ⟨⟨he, hi1, hj1⟩, hw₂⟩ := sep_lift.mp h
    simp only at he hi1 hj1
    subst he
    simp only [hrep, ↓reduceIte]
    refine sep_lift.mpr ⟨by simp only [meas]; omega, _, sep_lift.mpr ⟨⟨by simp [hwl], by omega, ?_⟩, hw₂⟩⟩
    intro k hkn
    simp only [hi1]
    rw [List.getElem?_set, List.getElem?_set]
    by_cases hkj : k = (j s).toNat
    · subst hkj
      simp only [↓reduceIte, List.length_set, hjn]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ← List.getElem?_eq_getElem hin, hk _ (by omega),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show vs.length - 1 - (j s).toNat = (i s).toNat by omega]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hkj))]
      by_cases hki : k = (i s).toNat
      · subst hki
        simp only [↓reduceIte, hin]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ← List.getElem?_eq_getElem hjn, hk _ (by omega),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show vs.length - 1 - (i s).toNat = (j s).toNat by omega]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hki)), hk k hkn]
        have : (k < (i s).toNat + 1 ∨ (j t).toNat < k) ↔ (k < (i s).toNat ∨ (j s).toNat < k) := by omega
        simp only [this]
  · refine (hexit _ s hlt).post fun r _ h => ?_
    obtain ⟨hr, hw'⟩ := sep_lift.mp h
    subst hr
    simp only [hbrk, Bool.false_eq_true, ↓reduceIte]
    have : ws = vs.reverse := by
      apply List.ext_getElem?
      intro k
      by_cases hkn : k < vs.length
      · rw [hk k hkn, List.getElem?_reverse hkn]
        split
        · rfl
        · -- the middle item: `k = n - 1 - k`
          congr 1; omega
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    exact Full.sep_lift.mpr ⟨trivial, this ▸ hw'⟩

/-- The loop, from `i = 0` and `j = n - 1`: it exits with the items in the other order. -/
theorem loop {mb : Lean.Order.MonoBind (MM L)} (i j : L → BitVec 64) (body : MM L E)
    (again : E → Bool) (rep brk : E) (hrep : again rep = true) (hbrk : again brk = false)
    (p : Ptr) (vs : List (BitVec 32))
    (hswap : Swaps i j body rep p vs.length) (hexit : Exits i j body brk)
    (s : L) (hi : (i s).toNat = 0) (hj : (j s).toNat + 1 = vs.length) :
    FTotalTriple (up (arr p vs) ⋆ plain)
      ((@Zig.loop (MM L) _ _ mb _ body again).run s)
      (fun r => FAssn.ex fun t : L => ⟪r = (brk, t)⟫ ⋆ (up (arr p vs.reverse) ⋆ plain)) :=
  (FTotalTriple.loop_measure (inv i j p vs) (meas i j) _
      (step i j body again rep brk hrep hbrk p vs hswap hexit) s).pre
    (fun _ h => ⟨vs, Full.sep_lift.mpr ⟨⟨rfl, by omega, fun k hk => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]⟩, h⟩⟩)
    |>.post fun ⟨e, t⟩ _ h => by
      obtain ⟨he, h⟩ := Full.sep_lift.mp h
      exact ⟨t, Full.sep_lift.mpr ⟨by simp only at he; rw [he], h⟩⟩

end Slices.Reverse
