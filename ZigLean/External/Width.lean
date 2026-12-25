import ZigLean.External
import ZigLean.Mem.Width

/-!
# Registry models at the target's pointer width (E01, E03)

A registry row with `"pointer_width": "target"` gives its implementation, contract and evidence as
families over `PtrWidth`; the generated obligation takes them at the profile's width
(`docs/external-models.md` §Pointer width). In a family a `usize` is `BitVec w.bits`, a pointer in
memory is encoded by `ptrEnc w`, and a slice parameter is a `SliceAt w`.
-/

namespace Zig.External

/-- The block of a slice argument whose length is a `usize` of `n` bits (`Slice32`). -/
instance {n : Nat} : Region (SliceOf n) := ⟨fun s => s.ptr.block⟩

/-- The slice type of generated code at pointer width `w` (`Slice` is no `SliceOf 64`). -/
abbrev SliceAt : PtrWidth → Type
  | .w32 => Slice32
  | .w64 => Slice

/-- The pointer of a slice of either width. -/
abbrev SliceAt.ptr : {w : PtrWidth} → SliceAt w → Ptr
  | .w32, s => Zig.SliceOf.ptr s
  | .w64, s => Zig.Slice.ptr s

/-- The item count of a slice of either width. -/
abbrev SliceAt.len : {w : PtrWidth} → SliceAt w → BitVec w.bits
  | .w32, s => Zig.SliceOf.len s
  | .w64, s => Zig.Slice.len s

/-- The block of a slice argument of either width: at `.w32` and `.w64` it is `Region Slice32` and
`Region Slice` by `rfl`. -/
instance {w : PtrWidth} : Region (SliceAt w) := ⟨fun s => s.ptr.block⟩

end Zig.External
