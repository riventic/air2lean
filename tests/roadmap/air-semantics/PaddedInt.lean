import Air2Lean.Sem

/-! An integer with padding bits in memory: the interpreter follows the dialect's rule
(docs/architecture-audit/padded-int-interpreter.md).

`fn f(x: u7) u8 { var l = x; return @as(*u8, @ptrCast(&l)).*; }` with `x = 127`: the store of the
`u7` and the load of its byte, through the interpreter's own `storeAs` and `loadAs`, and through
the dictionary of the generated code at a dialect that stores such an integer extended
(`Zig.intEncExt`: LLVM from Zig 0.17.0). Before the fix the interpreter stored with the plain
dictionary at every dialect, so `interpreter_extended` was `.unspecified` against the model's 127.
Run from the repository root: `lake env lean tests/roadmap/air-semantics/PaddedInt.lean`.
-/

open Air2Lean Air2Lean.Sem

namespace PaddedInt

/-- A function of the dialect `d` with the types `u7` (0) and `u8` (1). -/
def fn (d : Dialect) : Func :=
  { dialect := d, name := "f", params := #[], ret := 1, types := #[.int false 7, .int false 8],
    layouts := #[{ size := some 1, align := some 1 }, { size := some 1, align := some 1 }],
    globals := #[], body := #[] }

def llvm (v : ZigVersion) : Dialect := { Dialect.ofVersion v with backend := Target.llvmBackend }

/-- The interpreter: store the `u7` value 127 through a pointer, load the byte as a `u8`. -/
def interpreter (d : Dialect) : Zig.MemM Value := do
  let p ← Zig.allocStack 1 1
  storeAs (fn d) (fun _ => some (0, .int false 7 127)) p 1 (.inst 0)
  loadAs (fn d) 1 p 1

/-- The generated code at a dialect that stores extended: `Zig.intEncExt`. -/
def model : Zig.MemM Value := do
  let p ← Zig.allocStack 1 1
  @Zig.store _ (Zig.intEncExt .little false 7) 1 p (127 : BitVec 7)
  pure (.int false 8 (← Zig.load (BitVec 8) 1 p))

theorem model_extended : (model.run' {}).run = some (.ok (.int false 8 127)) := by decide +kernel

/-- Zig 0.17.1 with the LLVM backend: the byte is the zero-extended value, as in the model. -/
theorem interpreter_extended :
    ((interpreter (llvm .v0_17_1)).run' {}).run = some (.ok (.int false 8 127)) := by decide +kernel

/-- Zig 0.16.0 with the LLVM backend: the padding bit is unspecified. -/
theorem interpreter_loose :
    ((interpreter (llvm .v0_16_0)).run' {}).run = some (.error .unspecified) := by decide +kernel

/-- A backend whose rule is unknown: no meaning (stuck), as `Check.lean` rejects it. -/
theorem interpreter_unknown :
    ((interpreter (.ofVersion .v0_17_1)).run' {}).run = none := by decide +kernel

end PaddedInt
