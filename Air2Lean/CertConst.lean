import Air2Lean.Emit
import Air2Lean.Sem

/-!
# Constants in certificates

A constant operand is in the certificate fragment when its type is and the interpreter has a value for it
(`constOk`): one rule for the constants with parts (an optional, an error union), the pointers into globals or to a
comptime address, and the slices of both, at any depth and in every position of an operand. The interpreter evaluates
all of them by `Sem.constAgg`, whose equations are in the certificates' simp set, and the generated code writes the
same term (`FCtx.resolveVal`; `ptrTerm?` for the pointers and slices).

A constant with an `undefined` part or a NaN that is stored to memory needs no value: both sides store its bytes
(`constStored`, `Air2Lean/CertConstStore.lean`).

Without a value, so outside as another operand: a constant with an `undefined` part, a pointer into a global without a block, and a
pointer that the exporter does not describe (`Val.ptrOther`).
-/

namespace Air2Lean.Certificate

/-- Is `v` a constant of the fragment? `valueTy`: the types with a rule for their values (`scalar?`). -/
def constOk (f : Func) (valueTy : TyId → Bool) (v : Val) : Bool :=
  v.constTy?.any valueTy && (Sem.constAgg f.noBody v).run matches some (.ok _)

/-- Does a store of the constant `v` write its bytes (`Sem.storeConst`), and has it bytes? It has an `undefined` part or
a NaN then. -/
def constStored (f : Func) (v : Val) : Bool :=
  !v.isUndef && (Sem.undefIn v || Sem.nanIn f.noBody v) &&
    v.constTy?.any fun t => (Sem.constBytes f.noBody (Sem.globalBlock f) true t v).isSome

/-- The generated code's term of a pointer or slice constant that has a value (`FCtx.resolveVal`). -/
def ptrTerm? (f : Func) : Val → Option String
  | .ptrConst _ g off => ((f.globals[g]?).bind Global.block).map fun b => s!"(⟨some {b}, {off}⟩ : Zig.Ptr)"
  | .ptrNull _ => some "Zig.Ptr.null"
  | .ptrInt _ addr => some s!"(⟨none, {addr}⟩ : Zig.Ptr)"
  | .sliceConst _ p (.int _ n) => (ptrTerm? f p).map fun q =>
    let bits := 8 * f.dialect.ptrBytes
    s!"(⟨{q}, {tagLit bits n}⟩ : {sliceTyName bits})"
  | _ => none

end Air2Lean.Certificate
