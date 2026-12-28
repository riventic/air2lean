import Lean.Elab.Command

/-!
# The `air2lean` executable links no transcendental functions

`Zig.Float.libm` is opaque to the logic, and its compiled code calls the C symbols
`air2lean_libm_<op>_<format>` (`ZigLean/Float/Libm.lean`), which the archive of `tests/diff/libm` defines
for the programs that compute with it. The interpreter `Sem` names the function
(`Air2Lean/Sem.lean`, `libmScalar`), so the translator links the module of these calls, and it never runs
one: it reads tables of `Sem` and prints certificates. This module defines the symbols for it, each a
panic. Only `Air2Lean/Main.lean` imports it: a program that runs the interpreter links the archive.
-/

open Lean Elab Command in
run_cmd
  for op in ["sin", "cos", "tan", "exp", "exp2", "log", "log2", "log10"] do
    let stub (suffix : String) (ty : TSyntax `term) : CommandElabM Unit := do
      let name := mkIdent (.mkSimple s!"air2lean_libm_{op}_{suffix}")
      elabCommand (← `(@[export $name] def $(mkIdent (`Air2Lean.LibmLink ++ name.getId)) : $ty :=
        panic! $(quote s!"{name.getId}: the translator computes no transcendental function")))
    for fmt in ["f16", "f32", "f64"] do stub fmt (← `(UInt64 → UInt64))
    for fmt in ["f80_hi", "f80_lo", "f128_hi", "f128_lo"] do stub fmt (← `(UInt64 → UInt64 → UInt64))
