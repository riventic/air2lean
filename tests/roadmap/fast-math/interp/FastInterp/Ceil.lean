import FastInterp.Run
import FastInterp.Gen.Ceil

/-! ceil.zig: a flagged `@divCeil` (Run.lean). -/

namespace FastInterp.Ceil

def main : IO Unit := do
  compare (← dirOf "FAST_CEIL") (Gen.Ceil.mem0 .fresh) (pure ()) fun _ =>
    operands.flatMap fun a => operands.map fun b =>
      ⟨"ceil.run", [.float .f64 a, .float .f64 b], .float .f64 <$> Gen.Ceil.run a b⟩

end FastInterp.Ceil
