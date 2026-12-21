import ZigLean.Sep.Full.Dispatch
import ZigLean.Sep.Full.WitnessStart

/-!
# Allocators that refuse a malformed call: the contract's preconditions are necessary

`CAllocSpec` asks the caller of an entry for a nonzero length and, in `resize`, `remap` and
`free`, for the grant's own length and alignment. An allocator may rely on each of them. This
module builds, over **every** allocator that meets the contract, one that does:

* `CVTable.strict vt bad`: `vt`, except that a call with a zero length is `.illegal`, no request
  of `n` bytes at alignment `2 ^ k` with `bad n k` is granted, and a call with a memory of that
  length and alignment is `.illegal` (no grant has it);
* `CAllocSpec.strict`: it meets the contract whenever `vt` does, with `I.strict bad`, whose token
  also says that the grant is not `bad`.

So a client that breaks a precondition has no contract-only specification: with `bad` the length
and alignment of its malformed call, the call is `.illegal` in an allocator that meets the
contract (`tests/roadmap/interfaces/Interfaces/RawNeg.lean`, `GrowNeg.lean`).

`CVTable.sink` is the smallest allocator to start from: it grants nothing and takes back any
memory (`CAllocSpec.sink`), so a grant of it is any global of the program
(`FAllocInv.sink_granted`) and such a refutation runs from the memory at program start.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig
namespace Full

open FAssn

variable {Tgt : Type}

/-- `CAllocSpec` depends only on the entries at the alignments of the contract (`k < 64`). -/
theorem CAllocSpec.congr {vt vt' : CVTable Tgt} {ctx : Ptr} {I : FAllocInv}
    (h : CAllocSpec vt ctx I)
    (ha : ∀ n k ra, k < 64 → vt'.alloc ctx n k ra = vt.alloc ctx n k ra)
    (hr : ∀ s k n ra, k < 64 → vt'.resize ctx s k n ra = vt.resize ctx s k n ra)
    (hm : ∀ s k n ra, k < 64 → vt'.remap ctx s k n ra = vt.remap ctx s k n ra)
    (hf : ∀ s k ra, k < 64 → vt'.free ctx s k ra = vt.free ctx s k ra) :
    CAllocSpec vt' ctx I where
  alloc n k ra φ h1 h2 h3 := ha n k ra h2 ▸ h.alloc n k ra φ h1 h2 h3
  resize s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6 :=
    hr s k n ra h1 ▸ h.resize s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6
  remap s k n ra φ bs h1 h2 h3 h4 h5 := hm s k n ra h1 ▸ h.remap s k n ra φ bs h1 h2 h3 h4 h5
  free s k ra φ bs h1 h2 h3 := hf s k ra h1 ▸ h.free s k ra φ bs h1 h2 h3

/-! ## The strict allocator -/

/-- `vt` with every malformed call refused: a zero length, or a memory whose length and log2
alignment are `bad`, is `.illegal`; a request for a `bad` grant fails. -/
def CVTable.strict (vt : CVTable Tgt) (bad : Nat → Nat → Bool) : CVTable Tgt where
  alloc c n k ra :=
    if n.toNat = 0 then throw .illegal
    else if bad n.toNat k then pure none else vt.alloc c n k ra
  resize c s k n ra :=
    if n.toNat = 0 ∨ s.len.toNat = 0 ∨ bad s.len.toNat k then throw .illegal
    else if bad n.toNat k then pure false else vt.resize c s k n ra
  remap c s k n ra :=
    if n.toNat = 0 ∨ s.len.toNat = 0 ∨ bad s.len.toNat k then throw .illegal
    else if bad n.toNat k then pure none else vt.remap c s k n ra
  free c s k ra :=
    if s.len.toNat = 0 ∨ bad s.len.toNat k then throw .illegal else vt.free c s k ra

/-- `I` whose tokens are never `bad`. -/
def FAllocInv.strict (I : FAllocInv) (bad : Nat → Nat → Bool) : FAllocInv :=
  { I with tok := fun p n k A S K q φ => ⟪bad n k = false⟫ ⋆ I.tok p n k A S K q φ }

variable {I : FAllocInv} {bad : Nat → Nat → Bool}

theorem FAllocInv.strict_granted {p : Ptr} {k : Nat} {φ : Frac} {bs : Array Byte} :
    (I.strict bad).granted p k φ bs = (⟪bad bs.size k = false⟫ ⋆ I.granted p k φ bs) := by
  simp only [granted, strict, sep_ex_eq_right]
  refine congrArg _ (funext fun A => congrArg _ (funext fun S => congrArg _ (funext fun K =>
    congrArg _ (funext fun q => ?_))))
  ac_rfl

theorem FAllocInv.strict_held {p : Ptr} {n k A S : Nat} {K : BlockKind} {q q' φ : Frac} :
    (I.strict bad).held p n k A S K q q' φ =
      (⟪bad n k = false⟫ ⋆ I.held p n k A S K q q' φ) := by
  simp only [held, strict]; ac_rfl

/-- **The strict allocator meets the contract** whenever the allocator under it does. -/
theorem CAllocSpec.strict {vt : CVTable Tgt} {ctx : Ptr} (h : CAllocSpec vt ctx I) :
    CAllocSpec (vt.strict bad) ctx (I.strict bad) where
  alloc n k ra φ h1 h2 h3 := by
    simp only [CVTable.strict, Nat.ne_of_gt h1, ↓reduceIte]
    split
    · exact CTriple.ret' _ fun _ h => h
    · rename_i hb
      refine (h.alloc n k ra φ h1 h2 h3).post fun r x hx => ?_
      cases r with
      | none => exact hx
      | some p =>
        refine sep_mono_right (fun _ ⟨bs, hx⟩ => ⟨bs, ?_⟩) hx
        obtain ⟨hs, hx⟩ := sep_lift.mp hx
        rw [FAllocInv.strict_granted]
        exact sep_lift.mpr ⟨hs, sep_lift.mpr ⟨by simpa [hs] using hb, hx⟩⟩
  resize s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6 := by
    rw [FAllocInv.strict_held]
    refine CTriple.pre (P := ⟪bad s.len.toNat k = false⟫ ⋆ (I.own ⋆ (I.held s.ptr s.len.toNat k A S K q q' φ ⋆
      I.relBytes s.ptr A S K n.toNat s.len.toNat tl))) (CTriple.lift fun hb => ?_)
      fun _ h => ac_cast h (by simp only [FAllocInv.strict, FAllocInv.relBytes]; ac_rfl)
    simp only [CVTable.strict, Nat.ne_of_gt h2, Nat.ne_of_gt h4, hb, false_or, Bool.false_eq_true,
      ↓reduceIte]
    split
    · refine CTriple.ret' _ fun _ h => ?_
      simp only [FAllocInv.rresizePost, FAllocInv.strict_held]
      exact ac_cast (sep_lift.mpr ⟨hb, h⟩)
        (by simp only [FAllocInv.strict, FAllocInv.relBytes]; ac_rfl)
    · rename_i hn
      refine (h.resize s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6).post fun r x hx => ?_
      cases r with
      | false =>
        simp only [FAllocInv.rresizePost, FAllocInv.strict_held]
        exact ac_cast (sep_lift.mpr ⟨hb, hx⟩)
          (by simp only [FAllocInv.strict, FAllocInv.relBytes, FAllocInv.rresizePost]; ac_rfl)
      | true =>
        refine sep_mono_right (fun _ ⟨S', K', hx⟩ => ⟨S', K', ?_⟩) hx
        obtain ⟨hK, hx⟩ := sep_lift.mp hx
        rw [FAllocInv.strict_held]
        exact sep_lift.mpr ⟨hK, sep_mono_left
          (fun _ h => sep_lift.mpr ⟨Bool.eq_false_iff.mpr hn, h⟩) hx⟩
  remap s k n ra φ bs h1 h2 h3 h4 h5 := by
    rw [FAllocInv.strict_granted]
    refine CTriple.pre (P := ⟪bad bs.size k = false⟫ ⋆ (I.own ⋆ I.granted s.ptr k φ bs))
      (CTriple.lift fun hb => ?_) fun _ h => ac_cast h (by simp only [FAllocInv.strict]; ac_rfl)
    simp only [CVTable.strict, Nat.ne_of_gt h2, h4, Nat.ne_of_gt h5, hb, false_or,
      Bool.false_eq_true, ↓reduceIte]
    have old {x : Res} (hx : (I.own ⋆ I.granted s.ptr k φ bs) x) :
        ((I.strict bad).own ⋆ (I.strict bad).granted s.ptr k φ bs) x := by
      rw [FAllocInv.strict_granted]
      exact ac_cast (sep_lift.mpr ⟨hb, hx⟩) (by simp only [FAllocInv.strict]; ac_rfl)
    split
    · exact CTriple.ret' _ fun _ => old
    · rename_i hn
      refine (h.remap s k n ra φ bs h1 h2 h3 h4 h5).post fun r x hx => ?_
      cases r with
      | none => exact old hx
      | some p =>
        refine sep_mono_right (fun _ ⟨bs', hx⟩ => ⟨bs', ?_⟩) hx
        obtain ⟨hs, hx⟩ := sep_lift.mp hx
        rw [FAllocInv.strict_granted]
        exact sep_lift.mpr ⟨hs, sep_lift.mpr ⟨by simpa [hs.1] using hn, hx⟩⟩
  free s k ra φ bs h1 h2 h3 := by
    rw [FAllocInv.strict_granted]
    refine CTriple.pre (P := ⟪bad bs.size k = false⟫ ⋆ (I.own ⋆ I.granted s.ptr k φ bs))
      (CTriple.lift fun hb => ?_) fun _ h => ac_cast h (by simp only [FAllocInv.strict]; ac_rfl)
    simp only [CVTable.strict, h2, Nat.ne_of_gt h3, hb, false_or, Bool.false_eq_true, ↓reduceIte]
    exact h.free s k ra φ bs h1 h2 h3

/-! ## The sink -/

/-- Grants nothing, resizes nothing, and takes back any memory. -/
def CVTable.sink : CVTable Tgt where
  alloc _ _ _ _ := pure none
  resize _ _ _ _ _ := pure false
  remap _ _ _ _ _ := pure none
  free _ _ _ _ := pure ()

/-- The sink's invariant: it may own anything, and the token of a grant is free. -/
def FAllocInv.sink : FAllocInv where
  own := fun _ => True
  tok _ _ _ _ _ _ _ _ := emp

/-- **The sink meets the contract.** -/
theorem CAllocSpec.sink (ctx : Ptr) : CAllocSpec (CVTable.sink (Tgt := Tgt)) ctx FAllocInv.sink where
  alloc _ _ _ _ _ _ _ := CTriple.ret' _ fun _ h => h
  resize _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := CTriple.ret' _ fun _ h => h
  remap _ _ _ _ _ _ _ _ _ _ _ := CTriple.ret' _ fun _ h => h
  free _ _ _ _ _ _ _ _ := CTriple.ret' _ fun _ _ => sep_emp.mpr (sep_emp.mpr trivial)

/-- **Any region with its extent share and claim is a grant of the sink.** -/
theorem FAllocInv.sink_granted {p : Ptr} {k A S : Nat} {K : BlockKind} {q φ : Frac}
    {bs : Array Byte} {r : Res}
    (h : (up (regionIn p A S K (2 ^ k) bs) ⋆ (pshare p q (p.off.toNat + bs.size) ⋆
      pclaim p p.off.toNat (p.off.toNat + bs.size))) r) : FAllocInv.sink.granted p k φ bs r :=
  ⟨A, S, K, q, ac_cast (sep_emp.mpr h) (by simp only [FAllocInv.sink]; ac_rfl)⟩

end Full
end Zig
