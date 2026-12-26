import AllocArena.Core
import ZigLean.Sep.Iface.AllocStrict

/-!
# The arena's creation precondition holds at a program's start

The `FAdmit` companion of `ArenaSpec.creation` (and of the other translations' `creation`, the same
statement): in the start memory of a program with an initialized `ArenaAllocator` struct (global 1:
the child, both lists empty) over a child whose vtable is a `const` global (global 0; the child is
the library's sink, `FAllocInv.sink`, which meets the child's contract, `CAllocSpec.sink`), the
precondition holds, so the creation triple, and with it the invariant, is not vacuous.
-/

namespace AllocArena.Admission

open Zig Zig.Region Zig.Witness Zig.FAssn AllocArena.Core

/-- The child: the sink with its vtable in global 0. -/
abbrev child : ChildAlloc := { FAllocInv.sink with cctx := ⟨none, 0⟩, vtp := ⟨some 0, 0⟩, fns := VTableFns.sink }

/-- The initialized struct's bytes: the child's `std.mem.Allocator` and two empty lists. -/
def struct0 : Array Byte := child.bytes ++ (Enc.encode (none : Option Ptr) ++ Enc.encode (none : Option Ptr))

theorem struct0_size : struct0.size = 32 := by
  simp only [struct0, Array.size_append, ChildAlloc.bytes_size, LawfulEnc.size_encode]; rfl

/-- The program's globals: the child's vtable and the struct. -/
def startGlobals : List (Array Byte × Nat × BlockKind) :=
  [(VTableFns.sinkBytes, 8, .constGlobal), (struct0, 8, .global)]

/-- **The creation precondition is admissible next to the plain mode**: it holds in the program's start memory. -/
theorem creation_start_plain : FAdmit.Start ((mem child ⟨some 1, 0⟩ none none ⋆
    (child.cown ⋆ vtR child.vtp child.fns.toList)) ⋆ plain) := by
  have hfit : Mem.GlobalsFit startGlobals := by
    unfold Mem.GlobalsFit; simp [startGlobals, struct0_size, VTableFns.sinkBytes_size]
  refine ⟨Mem.ofGlobals .fresh startGlobals, ⟨Mem.init_fseq _ _ hfit, Mem.ofGlobals_footprint _ _⟩, ?_⟩
  have hs := Mem.init_fseq Placement.fresh _ hfit
  have h := FAdmit.At.init_claims Placement.fresh startGlobals (by simp [startGlobals, BlockKind.mappedLo])
  simp only [globals, gclaims, startGlobals, List.length_cons, List.length_nil, sepN, gblock, gext,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, VTableFns.sinkBytes_size, struct0_size,
    sep_ex_eq, sep_ex_eq_right] at h
  simp only [Nat.reduceLT, ↓reduceIte, true_implies, Zig.sep_emp_eq] at h
  obtain ⟨A0, h⟩ := h.ex
  obtain ⟨A1, h⟩ := h.ex
  obtain ⟨⟨h0, -⟩, h⟩ := (h.mono fun _ h => ac_cast h (Q := ⟪A0 % 8 = 0 ∧ 0 < A0⟫ ⋆ (⟪A1 % 8 = 0 ∧ 0 < A1⟫ ⋆
    (up (bytesAt ⟨some 0, 0⟩ A0 32 .constGlobal VTableFns.sinkBytes) ⋆
      (up (bytesAt ⟨some 1, 0⟩ A1 32 .global struct0) ⋆ ((known 0 A0 ⋆ (bext 0 32 .constGlobal ⋆ bclaim 0 0 32)) ⋆
        ((known 1 A1 ⋆ (bext 1 32 .global ⋆ bclaim 1 0 32)) ⋆ plain)))))) (by ac_rfl)).lift
  obtain ⟨⟨h1, -⟩, h⟩ := h.lift
  -- the child's vtable is known
  have h := h.eupd hs (EUpd.frame (vtR_intro (vtp := ⟨some 0, 0⟩) (fns := VTableFns.sink.toList) (by simpa using h0)
    VTableFns.sinkBytes_size (by decide) VTableFns.sinkBytes_decode))
  -- the struct is the child's bytes and two words
  have split : ∀ r, up (bytesAt ⟨some 1, 0⟩ A1 32 .global struct0) r →
      (up (bytesAt ⟨some 1, 0⟩ A1 32 .global child.bytes) ⋆
        (up (bytesAt ⟨some 1, 16⟩ A1 32 .global (Enc.encode (none : Option Ptr))) ⋆
          up (bytesAt ⟨some 1, 24⟩ A1 32 .global (Enc.encode (none : Option Ptr))))) r := fun r h => by
    have h := up_sep ⟨bytesAt_append.mpr h.1, h.2⟩
    rw [ChildAlloc.bytes_size] at h
    refine sep_mono_right (fun r h => ?_) h
    have h := up_sep ⟨bytesAt_append.mpr h.1, h.2⟩
    rwa [LawfulEnc.size_encode] at h
  let R := (up (bytesAt ⟨some 0, 0⟩ A0 32 .constGlobal VTableFns.sinkBytes) ⋆ vtR ⟨some 0, 0⟩ VTableFns.sink.toList) ⋆
    ((known 0 A0 ⋆ (bext 0 32 .constGlobal ⋆ bclaim 0 0 32)) ⋆ ((known 1 A1 ⋆ (bext 1 32 .global ⋆ bclaim 1 0 32)) ⋆ plain))
  have h := FAdmit.At.mono h fun _ h => ac_cast (sep_mono_left split (ac_cast h (Q :=
    up (bytesAt ⟨some 1, 0⟩ A1 32 .global struct0) ⋆ R) (by simp only [R]; ac_rfl)))
    (Q := up (bytesAt ⟨some 1, 16⟩ A1 32 .global (Enc.encode (none : Option Ptr))) ⋆
      (up (bytesAt ⟨some 1, 24⟩ A1 32 .global (Enc.encode (none : Option Ptr))) ⋆
        (up (bytesAt ⟨some 1, 0⟩ A1 32 .global child.bytes) ⋆ R))) (by ac_rfl)
  have h := h.aptsE (v := (none : Option Ptr)) rfl (by show (A1 + 16) % 8 = 0; omega) (by decide)
    (LawfulEnc.size_encode _) (LawfulEnc.decode_encode _)
  have h := FAdmit.At.mono h fun _ h => ac_cast h (Q :=
    up (bytesAt ⟨some 1, 24⟩ A1 32 .global (Enc.encode (none : Option Ptr))) ⋆
      (aptsE ⟨some 1, 16⟩ (none : Option Ptr) ⋆ (up (bytesAt ⟨some 1, 0⟩ A1 32 .global child.bytes) ⋆ R))) (by ac_rfl)
  have h := h.aptsE (v := (none : Option Ptr)) rfl (by show (A1 + 24) % 8 = 0; omega) (by decide)
    (LawfulEnc.size_encode _) (LawfulEnc.decode_encode _)
  -- the rest goes to the child, which owns anything
  refine FAdmit.At.mono h fun _ h => ?_
  have h := ac_cast h (Q := ((up (bytesAt ⟨some 1, 0⟩ A1 32 .global child.bytes) ⋆
      (aptsE ⟨some 1, 16⟩ (none : Option Ptr) ⋆ aptsE ⟨some 1, 24⟩ (none : Option Ptr))) ⋆
        ((up (bytesAt ⟨some 0, 0⟩ A0 32 .constGlobal VTableFns.sinkBytes) ⋆
          ((known 0 A0 ⋆ (bext 0 32 .constGlobal ⋆ bclaim 0 0 32)) ⋆
            (known 1 A1 ⋆ (bext 1 32 .global ⋆ bclaim 1 0 32)))) ⋆ vtR ⟨some 0, 0⟩ VTableFns.sink.toList)) ⋆ plain)
    (by simp only [R]; ac_rfl)
  refine sep_mono_left (fun _ h => sep_mono_left (fun _ h => ?_)
    (sep_mono_right (fun _ h => sep_mono_left (fun _ _ => ?_) h) h)) h
  · refine sep_mono_left (P := up (bytesAt ⟨some 1, 0⟩ A1 32 .global child.bytes))
      (fun _ h => ⟨A1, 32, .global, ⟨by show (A1 + 0) % 8 = 0; omega, by decide, h.1⟩, h.2⟩) ?_
    -- Both lists are empty: either order of the two heads (the mutant `arena-inv-lists-swapped` is `Entries`').
    first | exact h | exact sep_mono_right (fun _ h => sep_comm h) h
  · exact sep_comm (sep_mono_left (P := emp) (fun _ h => ⟨Frac.one, sep_lift.mpr ⟨by decide, h⟩⟩) (sep_comm (sep_emp.mpr trivial)))

/-- **The creation precondition is admissible**: it holds in the program's start memory. -/
theorem creation_start : FAdmit.Start (mem child ⟨some 1, 0⟩ none none ⋆
    (child.cown ⋆ vtR child.vtp child.fns.toList)) := creation_start_plain.frame

end AllocArena.Admission
