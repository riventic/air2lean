import Air2Lean.Sem
import ZigLean.EndianLemmas
import ZigLean.Mem.WidthLemmas

/-!
# The interpreter's memory dictionaries (V01)

`Sem.encOf` is one definition over the target's profile: the pointer width (`Sem.ptrWidth?`), the byte order
(`Sem.byteOrder`), the alignment caps and the padding rule. This module states what its scalar
dictionaries are at each profile, as ZigLean's own (`Zig.ptrEnc`, `Zig.sliceEncOf`, …), so that a theorem over
all targets does not split on them again.
-/

namespace Air2Lean.Sem

open Zig

/-! ## Which dictionary a profile has -/

/-- What holds of `k` at ZigLean's pointer dictionary of either width, and of the default, holds of
`withPtrEnc`. -/
theorem withPtrEnc_ind {α : Type} {motive : α → Prop} {f : Func} {d : α} {k : Zig.Enc Zig.Ptr → α}
    (hd : motive d) (hk : ∀ w, motive (k (Zig.ptrEnc w))) : motive (withPtrEnc f d k) := by
  unfold withPtrEnc
  split
  · rw [← ptrEnc_w64]; exact hk .w64
  · exact hk .w32
  · exact hd

theorem ptrValEnc_some {f : Func} {e : Zig.Enc Value} (h : ptrValEnc f = some e) :
    ∃ w, e = encVia (Zig.ptrEnc w) .ptr ptrOf? := by
  revert h
  unfold ptrValEnc
  refine withPtrEnc_ind (motive := fun o => o = some e → _) (fun h => by cases h) fun w h => ?_
  cases h
  exact ⟨w, rfl⟩

theorem nullPtrEnc_some {f : Func} {e : Zig.Enc Value} (h : nullPtrEnc f = some e) :
    ∃ w, e = encVia (Zig.nullablePtrEncOf w) .ptr ptrOf? := by
  unfold nullPtrEnc at h
  split at h <;> cases h
  · exact ⟨.w64, by rw [nullablePtrEncOf_w64]⟩
  · exact ⟨.w32, rfl⟩

theorem optPtrEnc_some {f : Func} {e : Zig.Enc Value} (h : optPtrEnc f = some e) :
    ∃ w, e = encVia (Zig.optPtrEnc w) (optInj .ptr) (optProj ptrOf?) := by
  unfold optPtrEnc at h
  split at h <;> cases h
  · exact ⟨.w64, by rw [optPtrEnc_w64]⟩
  · exact ⟨.w32, rfl⟩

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
    (∃ o, e = encVia (Zig.optSliceEncOf o) (optInj .slice) (optProj sliceOf?)) ∨
      e = encVia (Zig.optSliceEnc .w32) (optInj fun s => .slice (wideSlice s))
        (optProj fun v => (sliceOf? v).bind narrowSlice) := by
  unfold optSliceEnc at h
  split at h <;> cases h
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

end Air2Lean.Sem
