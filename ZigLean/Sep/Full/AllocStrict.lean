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

/-! ## The strict sink at program start -/

/-- The function pointers of the sink's vtable. -/
def VTableFns.sink : VTableFns := ⟨⟨none, 4096⟩, ⟨none, 4112⟩, ⟨none, 4128⟩, ⟨none, 4144⟩⟩

/-- The bytes of that vtable. -/
def VTableFns.sinkBytes : Array Byte :=
  Enc.encode VTableFns.sink.alloc ++ Enc.encode VTableFns.sink.resize ++
    Enc.encode VTableFns.sink.remap ++ Enc.encode VTableFns.sink.free

/-- A program with two globals: the sink's vtable (block 0) and a buffer `bs` (block 1). -/
def sinkGlobals (bs : Array Byte) : List (Array Byte × Nat × BlockKind) :=
  [(VTableFns.sinkBytes, 8, .constGlobal), (bs, 8, .global)]

theorem VTableFns.sinkBytes_size : VTableFns.sinkBytes.size = 32 := by decide +kernel

theorem VTableFns.sinkBytes_decode : ∀ i (hi : i < VTableFns.sink.toList.length),
    Enc.decode (VTableFns.sinkBytes.extract (8 * i) (8 * i + 8)) = pure VTableFns.sink.toList[i] := by
  intro i hi
  simp only [VTableFns.toList, List.length_cons, List.length_nil] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [VTableFns.toList, List.getElem_cons_succ, List.getElem_cons_zero]
    exact Witness.result_eq _ (by decide +kernel)

theorem sinkGlobals_fit {bs : Array Byte} (hs : bs.size ≤ 2 ^ 32) :
    Mem.GlobalsFit (sinkGlobals bs) := by
  unfold Mem.GlobalsFit; simp [sinkGlobals, VTableFns.sinkBytes_size]; omega

/-- **At program start the sink has granted the program's buffer**, at every alignment up to 8,
under every placement, and so has every strict allocator over it that admits the grant. -/
theorem FAllocInv.sink_start (σ : Placement) {bs : Array Byte} {k : Nat} (φ : Frac)
    (hpos : 0 < bs.size) (hs : bs.size ≤ 2 ^ 32) (hk : k ≤ 3) (hbad : bad bs.size k = false) :
    Witness.FAdmit.At (Mem.ofGlobals σ (sinkGlobals bs))
      ((FAllocInv.sink.strict bad).own ⋆ ((FAllocInv.sink.strict bad).granted ⟨some 1, 0⟩ k φ bs ⋆
        ((FAllocInv.sink.strict bad).fee φ ⋆ vtR ⟨some 0, 0⟩ VTableFns.sink.toList)) ⋆ plain) := by
  have h := Witness.FAdmit.At.init_claims σ (sinkGlobals bs)
    (by simp [sinkGlobals, BlockKind.mappedLo])
  simp only [globals, Witness.gclaims, sinkGlobals, List.length_cons, List.length_nil, sepN, gblock, gext,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, VTableFns.sinkBytes_size, hpos,
    sep_ex_eq, sep_ex_eq_right] at h
  simp only [Nat.reduceLT, ↓reduceIte, true_implies, sep_emp_eq] at h
  obtain ⟨A0, h⟩ := h.ex
  obtain ⟨A1, h⟩ := h.ex
  refine (h.eupd (Mem.init_fseq _ _ (sinkGlobals_fit hs)) (EUpd.trans (EUpd.of_imp fun r h => ac_cast h
    (Q := ⟪A1 % 8 = 0 ∧ 0 < A1⟫ ⋆ (⟪A0 % 8 = 0 ∧ 0 < A0⟫ ⋆ (bext 1 bs.size .global ⋆
      (up (bytesAt ⟨some 0, 0⟩ A0 32 .constGlobal VTableFns.sinkBytes) ⋆
        (up (bytesAt ⟨some 1, 0⟩ A1 bs.size .global bs) ⋆ (bclaim 1 0 bs.size ⋆ (plain ⋆
          (known 1 A1 ⋆ (known 0 A0 ⋆ (bext 0 32 .constGlobal ⋆ bclaim 0 0 32))))))))))
    (by ac_rfl)) ?_))
  refine EUpd.lift fun ⟨h1, _⟩ => EUpd.lift fun ⟨h0, _⟩ => ?_
  -- half of the buffer's extent is the grant's share; the vtable's bytes are a `const`'s
  have half : 0 < Frac.one.half.val := Frac.half_pos (show (0 : Rat) < 1 by decide)
  rw [show bext 1 bs.size .global = bauth 1 bs.size .global (Frac.one.half.add Frac.one.half) by
    rw [Frac.half_add_half]; rfl]
  refine EUpd.trans (EUpd.frame (EUpd.lend (Nat.le_refl bs.size) half)) ?_
  refine EUpd.trans (EUpd.frameL (EUpd.frame (vtR_intro (fns := VTableFns.sink.toList)
    (by simpa using h0) VTableFns.sinkBytes_size (by decide) VTableFns.sinkBytes_decode))) ?_
  refine EUpd.of_imp fun r h => ?_
  have h := ac_cast h (Q := (bauth 1 bs.size .global Frac.one.half ⋆
      (up (bytesAt ⟨some 0, 0⟩ A0 32 .constGlobal VTableFns.sinkBytes) ⋆ (known 1 A1 ⋆ (known 0 A0 ⋆
        (bext 0 32 .constGlobal ⋆ bclaim 0 0 32))))) ⋆
    ((up (bytesAt ⟨some 1, 0⟩ A1 bs.size .global bs) ⋆ (bshare 1 Frac.one.half bs.size ⋆
      bclaim 1 0 bs.size)) ⋆ (vtR ⟨some 0, 0⟩ VTableFns.sink.toList ⋆ plain))) (by ac_rfl)
  refine ac_cast (P := (FAllocInv.sink.strict bad).own ⋆
    ((FAllocInv.sink.strict bad).granted ⟨some 1, 0⟩ k φ bs ⋆
      ((emp ⋆ vtR ⟨some 0, 0⟩ VTableFns.sink.toList) ⋆ plain))) ?_
    (by simp only [FAllocInv.strict, FAllocInv.sink]; ac_rfl)
  refine sep_mono_left (fun _ _ => trivial) (sep_mono_right (fun _ h => ?_) h)
  rw [emp_sep_eq]
  refine sep_mono_left (fun _ h => ?_) h
  rw [FAllocInv.strict_granted]
  refine sep_lift.mpr ⟨hbad, FAllocInv.sink_granted (A := A1) (S := bs.size) (K := .global)
    (q := Frac.one.half) ?_⟩
  refine sep_mono_left (fun _ h => up_imp (fun _ hb => ⟨?_, by simp, hb⟩) h)
    (sep_mono_right (fun _ h => ?_) h)
  · simpa using Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_of_mod_eq_zero h1))
  · rw [pclaim_eq (b := 1) rfl]
    exact sep_mono_left (fun _ h => (pshare_iff rfl).mpr (by simpa using h))
      (sep_mono_right (fun _ h => by simpa using h) h)

/-- **A client whose run at program start is `.illegal` in the strict sink has no specification
from the contract**: `P` is what the client takes of the start's resources (the rest, `R`, is its
frame). -/
theorem FAllocInv.sink_refute {bs : Array Byte} {k : Nat} (φ : Frac) (hpos : 0 < bs.size)
    (hs : bs.size ≤ 2 ^ 32) (hk : k ≤ 3) (hbad : bad bs.size k = false) {α : Type}
    {x : ConcM Tgt α} {P R : FAssn} {Q : α → FAssn}
    (hP : ((FAllocInv.sink.strict bad).own ⋆ ((FAllocInv.sink.strict bad).granted ⟨some 1, 0⟩ k φ bs ⋆
      ((FAllocInv.sink.strict bad).fee φ ⋆ vtR ⟨some 0, 0⟩ VTableFns.sink.toList)) ⋆ plain) = (P ⋆ R))
    (hr : Witness.illegalNow (x 0 (Mem.ofGlobals Placement.fresh (sinkGlobals bs))) = true) :
    ¬ CTriple P x Q := by
  have h := FAllocInv.sink_start (bad := bad) Placement.fresh φ hpos hs hk hbad
  rw [hP] at h
  exact h.frame.refute (Mem.init_fseq _ _ (sinkGlobals_fit hs)) (Mem.ofGlobals_footprint _ _) 0 hr

end Full
end Zig
