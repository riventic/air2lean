import Air2Lean.SemStruct
import Air2Lean.SemWidth

/-!
# Slices of a 32-bit target in typed values

The law of `Air2Lean/SemStruct.lean` for the slice type of a target with 32-bit pointers, as a parameter, a field, an
item or a payload. Its facts in memory are `Stored.slice32`, `Stored.nullSlice32` and `Stored.optSlice32`.

docs/air-semantics.md §Pointer width.
-/

namespace Air2Lean.Sem

/-- A slice at 32-bit pointers: its length is a `u32` (`sliceFits`). -/
theorem Typed.slice32 {f : Func} {n : Nat} {t : TyId} {c : Bool} {u : TyId}
    (h : f.types[t]? = some (.ptr "slice" c u)) (hw : f.dialect.ptrBytes = 4 := by rfl) :
    Typed f (n + 1) t (fun s => Value.slice (wideSlice s)) Value.toSlice32 where
  ok_of {v} hv := by
    rw [← hv]
    simp only [valOkIn, h, sliceFits, hw, valOk, wideSlice_len, toNat_wide32, Bool.and_true, Bool.or_eq_true,
      decide_eq_true_eq]
    exact .inr v.toSlice32.len.isLt
  inv _ hv := valOk_slice32 hv h hw

end Air2Lean.Sem
