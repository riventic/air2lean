import Air2Lean.Sem
import ZigLean.EndianLemmas
import ZigLean.Mem.WidthLemmas

/-!
# The interpreter's memory dictionaries (V01)

`Sem.encOf` is one definition over the target's profile: the pointer width (`Sem.ptrWidth?`), the byte order
(`Sem.byteOrder`), the alignment caps and the padding rule. This module states what its scalar
dictionaries are at each profile, as ZigLean's own (`Zig.ptrEnc`, `Zig.sliceEncOf`, …), so that a theorem over
all targets does not split on them again: `_of` gives the dictionary of a profile, `_some` what a dictionary
can be.
-/

namespace Air2Lean.Sem

open Zig

/-! ## Pointers -/

/-- What holds of `k` at ZigLean's pointer dictionary of either width, and of the default, holds of
`withPtrEnc`. -/
theorem withPtrEnc_ind {α : Type} {motive : α → Prop} {f : Func} {d : α} {k : Zig.Enc Zig.Ptr → α}
    (hd : motive d) (hk : ∀ w, motive (k (Zig.ptrEnc w))) : motive (withPtrEnc f d k) := by
  unfold withPtrEnc
  split
  · rw [← ptrEnc_w64]; exact hk .w64
  · exact hk .w32
  · exact hd

theorem ptrValEnc_of {f : Func} {w : PtrWidth} (h : ptrWidth? f = some w) :
    ptrValEnc f = some (encVia (Zig.ptrEnc w) .ptr ptrOf?) := by
  unfold ptrValEnc withPtrEnc
  rw [h]
  cases w
  · rfl
  · rw [ptrEnc_w64]

theorem nullPtrEnc_of {f : Func} {w : PtrWidth} (h : ptrWidth? f = some w) :
    nullPtrEnc f = some (encVia (Zig.nullablePtrEncOf w) .ptr ptrOf?) := by
  unfold nullPtrEnc
  rw [h]
  cases w
  · rfl
  · rw [nullablePtrEncOf_w64]

theorem optPtrEnc_of {f : Func} {w : PtrWidth} (h : ptrWidth? f = some w) :
    optPtrEnc f = some (encVia (Zig.optPtrEnc w) (Value.ofOpt .ptr) (optProj ptrOf?)) := by
  unfold optPtrEnc
  rw [h]
  cases w
  · rfl
  · rw [optPtrEnc_w64]

theorem ptrValEnc_some {f : Func} {e : Zig.Enc Value} (h : ptrValEnc f = some e) :
    ∃ w, e = encVia (Zig.ptrEnc w) .ptr ptrOf? := by
  cases hw : ptrWidth? f with
  | none => simp [ptrValEnc, withPtrEnc, hw] at h
  | some w => exact ⟨w, (Option.some.inj ((ptrValEnc_of hw).symm.trans h)).symm⟩

theorem nullPtrEnc_some {f : Func} {e : Zig.Enc Value} (h : nullPtrEnc f = some e) :
    ∃ w, e = encVia (Zig.nullablePtrEncOf w) .ptr ptrOf? := by
  cases hw : ptrWidth? f with
  | none => simp [nullPtrEnc, hw] at h
  | some w => exact ⟨w, (Option.some.inj ((nullPtrEnc_of hw).symm.trans h)).symm⟩

theorem optPtrEnc_some {f : Func} {e : Zig.Enc Value} (h : optPtrEnc f = some e) :
    ∃ w, e = encVia (Zig.optPtrEnc w) (Value.ofOpt .ptr) (optProj ptrOf?) := by
  cases hw : ptrWidth? f with
  | none => simp [optPtrEnc, hw] at h
  | some w => exact ⟨w, (Option.some.inj ((optPtrEnc_of hw).symm.trans h)).symm⟩

/-! ## Slices -/

/-- What `narrowSlice` gives, widened, is the slice. -/
theorem narrowSlice_wide {s : Zig.Slice} (h : s.len.toNat < 2 ^ 32) :
    ∃ s', narrowSlice s = some s' ∧ wideSlice s' = s := by
  refine ⟨_, if_pos h, ?_⟩
  obtain ⟨p, l⟩ := s
  simp only [wideSlice, Zig.Slice.mk.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth] at h ⊢
  rw [Nat.mod_eq_of_lt (a := l.toNat) h]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem narrowSlice_wideSlice (s : Zig.Slice32) : narrowSlice (wideSlice s) = some s := by
  obtain ⟨p, l⟩ := s
  have h : (l.setWidth 64).toNat = l.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans l.isLt (by decide))
  unfold narrowSlice wideSlice
  rw [if_pos (by rw [h]; exact l.isLt)]
  simp only [Option.some.injEq, Zig.SliceOf.mk.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, h]
  exact Nat.mod_eq_of_lt l.isLt

/-- A slice's dictionary is the 64-bit one of a byte order or the 32-bit little-endian one. -/
theorem sliceEncBy_some {f : Func} {e64 : Zig.ByteOrder → Zig.Enc Zig.Slice} {e32 : Zig.Enc Zig.Slice32}
    {e : Zig.Enc Value} (h : sliceEncBy f e64 e32 = some e) :
    (∃ o, e = encVia (e64 o) .slice sliceOf?) ∨
      e = encVia e32 (fun s => .slice (wideSlice s)) fun v => (sliceOf? v).bind narrowSlice := by
  unfold sliceEncBy at h
  split at h <;> cases h
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

theorem optSliceEnc_some {f : Func} {e : Zig.Enc Value} (h : optSliceEnc f = some e) :
    (∃ o, e = encVia (Zig.optSliceEncOf o) (Value.ofOpt .slice) (optProj sliceOf?)) ∨
      e = encVia (Zig.optSliceEnc .w32) (Value.ofOpt fun s => .slice (wideSlice s))
        (optProj fun v => (sliceOf? v).bind narrowSlice) := by
  unfold optSliceEnc at h
  split at h <;> cases h
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

end Air2Lean.Sem
