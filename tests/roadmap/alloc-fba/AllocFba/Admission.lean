import AllocFba.Full
import ZigLean.Sep.Iface.StartGlobals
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

/-- The struct's value: `end_index = 0` and the buffer, global 1. -/
abbrev startStruct : heap_FixedBufferAllocator := { end_index := 0, buffer := ⟨⟨some 1, 0⟩, 16⟩ }

/-- The struct's bytes. -/
def struct0 : Array Byte := Enc.encode startStruct

theorem struct0_size : struct0.size = 24 := by decide +kernel

/-- The program's globals: the struct and its buffer. -/
def startGlobals : List (Array Byte × Nat × BlockKind) :=
  [(struct0, 8, .global), (Array.replicate 16 .undef, 8, .global)]

/-- The buffer (global 1) at the address `A`. -/
abbrev startBuf (A : Nat) : BumpBuf := ⟨⟨some 1, 0⟩, 16, A, 16, .global⟩

/-- What the globals' start resources hold besides the creation precondition. -/
def startRest : FAssn :=
  bauth 1 16 .global Frac.one.half ⋆ (bext 0 24 .global ⋆ bclaim 0 0 24)

/-- The start resources of the struct and its buffer (at the address `A`) are the creation precondition, the
buffer block's extent half lent, next to `startRest`. -/
theorem start_parts :
    EUpd ((gblock 0 struct0 8 .global ⋆ bclaim 0 0 24) ⋆
        (gblock 1 (Array.replicate 16 .undef) 8 .global ⋆ bclaim 1 0 16))
      (FAssn.ex fun A => ⟪A % 8 = 0⟫ ⋆
        (bumpInit (heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A) 0) (startBuf A) ⋆ startRest)) := by
  have struct (A : Nat) : EUpd (gblock 0 struct0 8 .global)
      (heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A) 0 ⋆ bext 0 24 .global) := by
    refine EUpd.exAll fun A0 => EUpd.lift fun ⟨_, h0⟩ => ?_
    have h0 := h0 (by decide)
    have words : EUpd (up (bytesAt ⟨some 0, 0⟩ A0 24 .global (Enc.encode startStruct)) ⋆ known 0 A0)
        (up (pts ⟨some 0, 0⟩ 8 startStruct) ⋆ known 0 A0) := by fsym_entail
    have hdr : EUpd (up (pts ⟨some 0, 0⟩ 8 startStruct) ⋆ known 0 A0)
        (heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A) 0) := by fsym_entail
    exact EUpd.trans (EUpd.of_imp fun _ h => by rw [struct0_size] at h; exact sep_assoc' h)
      (EUpd.frame (words.trans hdr))
  refine EUpd.trans (EUpd.frameL (EUpd.frame (gblock_region (a' := 1) (n := 16) (by decide) (by decide)
    (Nat.one_dvd 8) (by simp) (by simp)))) ?_
  rw [sep_ex_eq, sep_ex_eq_right]
  refine EUpd.exAll fun A => EUpd.trans (EUpd.frame (EUpd.frame (struct A))) (EUpd.of_imp fun _ h => ?_)
  simp only [Array.size_replicate] at h
  obtain ⟨⟨-, h1, hA⟩, h⟩ := sep_lift.mp (ac_cast h (Q := ⟪0 < A ∧ A % 8 = 0 ∧ A + 16 ≤ 2 ^ 63⟫ ⋆
    ((heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A) 0 ⋆ (known 1 A ⋆ (bshare 1 Frac.one.half 16 ⋆
      (up (regionIn ⟨some 1, 0⟩ A 16 .global 1 (Array.replicate 16 .undef)) ⋆ bclaim 1 0 16)))) ⋆ startRest))
    (by unfold startRest; ac_rfl))
  refine ⟨A, sep_lift.mpr ⟨h1, sep_mono_left (fun _ h => ⟨1, Frac.one.half, Array.replicate 16 .undef,
    sep_lift.mpr ⟨⟨rfl, Int.le_refl 0, ?_, rfl⟩, ?_⟩⟩) h⟩⟩
  · show A + (0 + 16) < 2 ^ 64
    omega
  · rw [show pshare (startBuf A).ptr Frac.one.half (startBuf A).fin none = bshare 1 Frac.one.half 16 from
        funext fun _ => propext (pshare_iff rfl),
      show pclaim (startBuf A).ptr (startBuf A).ptr.off.toNat (startBuf A).fin none = bclaim 1 0 16 from
        pclaim_eq rfl]
    exact h

/-- **The creation precondition is admissible**: it holds in the program's start memory. -/
theorem creation_start : ∃ A, FAdmit.Start (bumpInit (heap_FixedBufferAllocator.hdr ⟨some 0, 0⟩ (startBuf A) 0)
    (startBuf A)) := by
  have h := FAdmit.Start.init_claims Placement.fresh startGlobals
    (by unfold Mem.GlobalsFit; simp [startGlobals, struct0_size])
    (by simp [startGlobals, BlockKind.mappedLo])
  simp only [globals, gclaims, startGlobals, List.length_cons, List.length_nil, sepN,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, struct0_size,
    Array.size_replicate, Zig.sep_emp_eq] at h
  have h := (h.mono fun _ h => ac_cast h (Q := ((gblock 0 struct0 8 .global ⋆ bclaim 0 0 24) ⋆
    (gblock 1 (Array.replicate 16 .undef) 8 .global ⋆ bclaim 1 0 16)) ⋆ plain) (by ac_rfl)).frame
  obtain ⟨A, h⟩ := FAdmit.Start.ex (h.eupd start_parts)
  exact ⟨A, (FAdmit.Start.lift h).2.frame⟩

nonvacuity_witness fallocSpec.creation :=
  have ⟨A, h⟩ := creation_start
  ⟨⟨some 0, 0⟩, startBuf A, h.toFAdmit⟩

end AllocFba.FBA
