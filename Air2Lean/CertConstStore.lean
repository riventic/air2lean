import Air2Lean.Sem

/-!
# Stores of constants by their bytes, in certificates

A constant with an `undefined` part or a NaN has no value whose encoding is what the generated code stores, so both
sides store its bytes: the interpreter those of `Sem.constBytes`, the generated code the encoding of the constant with
filler in the undefined parts, over which it writes the undefined bytes and bits and the bits of the NaNs
(`FCtx.constStore?`). Both are closed terms. One rule for every type, nesting, version and target: the kernel evaluates
the two to the same array.
-/

namespace Air2Lean.Sem.Cert

/-- A store of the constant `v` of the type `t` by its bytes, which are `bs`. -/
theorem storeConst_bytes {f : Func} {v : Val} {t : TyId} {bs : Array Zig.Byte}
    (h : constBytes f.noBody (globalBlock f) true t v = some bs) (p : Zig.Ptr) (al : Nat) :
    storeConst f (some t) p al v = Zig.storeBytes p al bs := by
  rw [storeConst, Option.bind_some, h]

end Air2Lean.Sem.Cert
