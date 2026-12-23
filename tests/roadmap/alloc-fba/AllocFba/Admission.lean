import AllocFba.Full
import ZigLean.Sep.Core.WitnessStart
import ZigLean.Sep.Mem.Local

/-!
# The creation precondition holds at a program's start

The `FAdmit` companion of `FBA.fallocSpec.creation`: in the start memory of a program with an
initialized `FixedBufferAllocator` struct (global 0: `end_index = 0` and its buffer slice) and a
16-byte buffer (global 1), the precondition `bumpInit` holds, so the creation triple, and with it
the invariant, is not vacuous.
-/

namespace AllocFba.FBA

open Zig Zig.Witness Zig.FAssn Gen

/-- The struct: `end_index = 0` and the buffer, global 1. -/
def struct0 : Array Byte :=
  Enc.encode ({ end_index := 0, buffer := ⟨⟨some 1, 0⟩, 16⟩ } : heap_FixedBufferAllocator)

theorem struct0_size : struct0.size = 24 := by decide +kernel

/-- The program's globals: the struct and its buffer. -/
def startGlobals : List (Array Byte × Nat × BlockKind) :=
  [(struct0, 8, .global), (Array.replicate 16 .undef, 8, .global)]

/-- The buffer (global 1) at the address `A`. -/
abbrev startBuf (A : Nat) : BumpBuf := ⟨⟨some 1, 0⟩, 16, A, 16, .global⟩

/-- What the globals' start resources hold besides the creation precondition. -/
def startRest : FAssn :=
  bauth 1 16 .global Frac.one.half ⋆ (bext 0 24 .global ⋆ bclaim 0 0 24)

/-- The struct's value. -/
abbrev startStruct : heap_FixedBufferAllocator := { end_index := 0, buffer := ⟨⟨some 1, 0⟩, 16⟩ }

attribute [local fsym_facts] MemFacts.bytesAt_bound MemFacts.regionIn_bound in
/-- The start resources of the struct (at the address `A0`) and its buffer (at `A1`) are the
creation precondition, the buffer block's extent half lent, next to `startRest`. -/
theorem start_parts (A0 A1 : Nat) (h0 : A0 % 8 = 0) :
    EUpd ((up (bytesAt ⟨some 0, 0⟩ A0 24 .global struct0) ⋆ (known 0 A0 ⋆ (bext 0 24 .global ⋆ bclaim 0 0 24))) ⋆
        (up (bytesAt ⟨some 1, 0⟩ A1 16 .global (Array.replicate 16 .undef)) ⋆
          (known 1 A1 ⋆ (bext 1 16 .global ⋆ bclaim 1 0 16))))
      (bumpInit (heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A1) 0) (startBuf A1) ⋆ startRest) := by
  have struct : EUpd (up (bytesAt ⟨some 0, 0⟩ A0 24 .global (Enc.encode startStruct)) ⋆ known 0 A0)
      (up (pts ⟨some 0, 0⟩ 8 startStruct) ⋆ known 0 A0) := by fsym_entail
  have hdr : EUpd (up (pts ⟨some 0, 0⟩ 8 startStruct) ⋆ known 0 A0)
      (heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A1) 0) := by fsym_entail
  have buffer : EUpd (up (bytesAt ⟨some 1, 0⟩ A1 16 .global (Array.replicate 16 .undef)) ⋆
        (known 1 A1 ⋆ (bext 1 16 .global ⋆ bclaim 1 0 16)))
      (⟪A1 + 16 ≤ 2 ^ 63⟫ ⋆ (known 1 A1 ⋆ (bshare 1 Frac.one.half 16 ⋆
        (up (regionIn ⟨some 1, 0⟩ A1 16 .global 1 (Array.replicate 16 .undef)) ⋆ (bclaim 1 0 16 ⋆ bauth 1 16 .global Frac.one.half))))) := by
    fsym_entail
  refine EUpd.trans (EUpd.of_imp fun _ h => ac_cast h (Q := ((up (bytesAt ⟨some 0, 0⟩ A0 24 .global
      (Enc.encode startStruct)) ⋆ known 0 A0) ⋆ (up (bytesAt ⟨some 1, 0⟩ A1 16 .global (Array.replicate 16 .undef)) ⋆
      (known 1 A1 ⋆ (bext 1 16 .global ⋆ bclaim 1 0 16)))) ⋆ (bext 0 24 .global ⋆ bclaim 0 0 24))
    (by unfold struct0; ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame (EUpd.trans (EUpd.frame (struct.trans hdr)) (EUpd.frameL buffer))) ?_
  refine EUpd.of_imp fun _ h => ?_
  obtain ⟨hA, h⟩ := sep_lift.mp (ac_cast h (Q := ⟪A1 + 16 ≤ 2 ^ 63⟫ ⋆
    ((heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A1) 0 ⋆ (known 1 A1 ⋆ (bshare 1 Frac.one.half 16 ⋆
      (up (regionIn ⟨some 1, 0⟩ A1 16 .global 1 (Array.replicate 16 .undef)) ⋆ bclaim 1 0 16)))) ⋆ startRest)) (by unfold startRest; ac_rfl))
  refine sep_mono_left (fun _ h => ⟨1, Frac.one.half, Array.replicate 16 .undef, sep_lift.mpr ⟨⟨rfl, Int.le_refl 0, ?_, rfl⟩, ?_⟩⟩) h
  · show A1 + (0 + 16) < 2 ^ 64
    omega
  · rw [show pshare (startBuf A1).ptr Frac.one.half (startBuf A1).fin none = bshare 1 Frac.one.half 16 from
        funext fun _ => propext (pshare_iff rfl),
      show pclaim (startBuf A1).ptr (startBuf A1).ptr.off.toNat (startBuf A1).fin none = bclaim 1 0 16 from
        pclaim_eq rfl]
    exact h

/-- **The creation precondition is admissible**: it holds in the program's start memory. -/
theorem creation_start : ∃ A, FAdmit.Start (bumpInit (heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A) 0)
    (startBuf A)) := by
  have h := FAdmit.Start.init_claims Placement.fresh startGlobals
    (by unfold Mem.GlobalsFit; simp [startGlobals, struct0_size])
    (by simp [startGlobals, BlockKind.mappedLo])
  simp only [globals, gclaims, startGlobals, List.length_cons, List.length_nil, sepN, gblock, gext,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, struct0_size,
    Array.size_replicate, sep_ex_eq, sep_ex_eq_right] at h
  simp only [Nat.reduceLT, ↓reduceIte, true_implies, Zig.sep_emp_eq] at h
  obtain ⟨A0, h⟩ := FAdmit.Start.ex h
  obtain ⟨A1, h⟩ := FAdmit.Start.ex h
  obtain ⟨⟨-, h0⟩, h⟩ := FAdmit.Start.lift (h.mono fun _ h => ac_cast h (Q := ⟪0 < A0 ∧ A0 % 8 = 0⟫ ⋆
    (((up (bytesAt ⟨some 0, 0⟩ A0 24 .global struct0) ⋆ (known 0 A0 ⋆ (bext 0 24 .global ⋆ bclaim 0 0 24))) ⋆
        (up (bytesAt ⟨some 1, 0⟩ A1 16 .global (Array.replicate 16 .undef)) ⋆
          (known 1 A1 ⋆ (bext 1 16 .global ⋆ bclaim 1 0 16)))) ⋆ (⟪0 < A1 ∧ A1 % 8 = 0⟫ ⋆ plain))) (by ac_rfl))
  exact ⟨A1, FAdmit.Start.frame ((h.eupd (EUpd.frame (start_parts A0 A1 h0))).mono fun _ h => sep_assoc h)⟩

nonvacuity_witness fallocSpec.creation :=
  have ⟨A, h⟩ := creation_start
  ⟨⟨some 0, 0⟩, startBuf A, h.toFAdmit⟩

end AllocFba.FBA
