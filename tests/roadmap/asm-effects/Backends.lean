import Air2Lean.AsmBackends

/-!
# The backend rule rejects the self-hosted backend's two miscompiles (A02, ASM-08 row)

`checkAsmIsaBackend` (`Air2Lean/AsmBackends.lean`) accepts a decoded instruction only in a shape
the assemble-and-disassemble probe qualified for the program's backend. The probe found two
spellings that the self-hosted x86_64 backend (`stage2_x86_64`) assembles into another
instruction in every supported version, where LLVM assembles them as written:

- pin width (`docs/upstream/x86_64-stage2-asm-pin-width.md`): `add $1, %[x]` with a `u8`
  operand pinned `{rdi}` is `addq $1, %rdi`;
- shared register (`docs/upstream/x86_64-stage2-asm-shared-register.md`): in
  `xchgl %[x], %[y]` with `x` an `r` operand and `y` pinned `{eax}`, `x` gets `eax` too.

Each block below is rejected for `stage2_x86_64` and accepted for `stage2_llvm`, in every
version. Each mutant is the rule without one arm of the shape; the companion check shows that
the mutant accepts the miscompiled block, because the shape it would see is qualified:

- `"suffix-unchecked"`: the rule ignores whether the size suffix is written. `addb $1, %[x]` with
  the same operand is qualified for `stage2_x86_64`, so the mutant accepts `add $1, %[x]`.
- `"pin-unchecked"`: the rule reads a pinned operand as an `r` operand. `add $1, %[x]` and
  `xchgl %[x], %[y]` with `r` operands only are qualified for `stage2_x86_64`, so the mutant
  accepts both miscompiled blocks.
-/

open Air2Lean

namespace AsmBackendsTest

def dialect (backend : String) (version : ZigVersion) : Dialect :=
  { version, arch := "x86_64", backend, buildMode := "ReleaseSafe" }

/-- An operand: its name, constraint and bits. -/
abbrev Op := String × String × Nat

def asOperands (ops : List Op) : Array AsmOperand :=
  (ops.map fun (name, constraint, _) => ({ constraint, name, ref := none } : AsmOperand)).toArray

/-- Decode the block and apply the rule, as `Check.lean` does. -/
def verdict (backend : String) (version : ZigVersion) (source : String)
    (outputs inputs : List Op) : Bool :=
  match asmIsaBlock "x86_64" source (asOperands outputs) (asOperands inputs)
      (outputs.map (·.2.2)).toArray (inputs.map (·.2.2)).toArray #[] [] with
  | .error _ => false
  | .ok block =>
    (checkAsmIsaBackend (some (dialect backend version)) "x86_64" source (asOperands outputs)
      (asOperands inputs) block).toBool

def stage2Rejects (source : String) (outputs inputs : List Op) : Bool :=
  ZigVersion.all.all fun v =>
    !verdict "stage2_x86_64" v source outputs inputs && verdict "stage2_llvm" v source outputs inputs

def stage2Accepts (source : String) (outputs inputs : List Op) : Bool :=
  ZigVersion.all.all fun v => verdict "stage2_x86_64" v source outputs inputs

/-! ## Pin width -/

#guard stage2Rejects "add $1, %[x]" [("x", "+{rdi}", 8)] []
-- `"suffix-unchecked"`: the suffixed spelling of the same block is qualified.
#guard stage2Accepts "addb $1, %[x]" [("x", "+{rdi}", 8)] []
-- `"pin-unchecked"`: the same block with an `r` operand is qualified.
#guard stage2Accepts "add $1, %[x]" [("x", "+r", 8)] []

/-! ## Shared register -/

#guard stage2Rejects "xchgl %[x], %[y]" [("x", "+r", 32), ("y", "+{eax}", 32)] []
-- `"pin-unchecked"`: the same block with `r` operands only is qualified.
#guard stage2Accepts "xchgl %[x], %[y]" [("x", "+r", 32), ("y", "+r", 32)] []

end AsmBackendsTest
