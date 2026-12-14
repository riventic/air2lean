import PointerWidth.VectorsRuntime.V0_15_2.Wasm32.Gen

/-! T02: the model of `vectors_runtime.zig` on `vectors_runtime_native.zig`'s inputs, one line per
case in its format, from the translation of one export
(`PointerWidth.VectorsRuntime.V0_15_2.Wasm32.Gen`). It is written for Zig 0.15.2 on
wasm32-freestanding; the module of 0.14.1 and of the other targets (wasm32-wasi, x86_64-linux) is
this one with the version and target renamed (`check.sh`, `scripts/fixtures.py instance`). Each
case runs from the translation's initial memory. -/

open Zig PointerWidth.VectorsRuntime.V0_15_2.Wasm32

namespace PointerWidth.VectorsRuntime.V0_15_2.Wasm32.Lines

/-- The line of `x` run from `mem0`: its value or the model's outcome. -/
def run {n : Nat} (x : MemM (BitVec n)) : String :=
  match (x.run' (mem0 .fresh)).run with
  | some (.ok v) => toString v.toNat
  | some (.error e) => s!"error {repr e}"
  | none => "none"

end PointerWidth.VectorsRuntime.V0_15_2.Wasm32.Lines

open PointerWidth.VectorsRuntime.V0_15_2.Wasm32.Lines in
/-- The lines (`lean --run`, `check.sh`). -/
def main : IO Unit := do
  let line (name s : String) : IO Unit := IO.println s!"{name}: {s}"
  line "u9At0" (run (u9At 0 0x1aa))
  line "u9At2" (run (u9At 2 0x0ff))
  line "boolAt0" (run (boolAt 0))
  line "boolAt7" (run (boolAt 7))
