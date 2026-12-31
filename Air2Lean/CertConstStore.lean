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

/-- A store of a constant with an `undefined` part or a NaN is a store of its bytes `bs`. -/
theorem storeAs_const {f : Func} {v : Val} {t : TyId} {bs : Array Zig.Byte}
    (hi : (undefIn v || nanIn f.noBody v) = true) (hu : v.isUndef = false) (ht : v.constTy? = some t)
    (hb : constBytes f.noBody (globalBlock f) true t v = some bs) (env : Env) (p : Zig.Ptr) (al : Nat) :
    storeAs f env p al v = Zig.storeBytes p al bs := by
  have ho : operandTy env v = some t := by cases v <;> first | exact ht | cases ht
  have hs : storeAs f env p al v = storeConst f (operandTy env v) p al v := by
    cases v <;> first | exact ite_eq_left hi | cases hu
  rw [hs, storeConst, ho, Option.bind_some, hb]

end Air2Lean.Sem.Cert
