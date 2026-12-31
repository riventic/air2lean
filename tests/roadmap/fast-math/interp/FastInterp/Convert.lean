import FastInterp.Run
import FastInterp.Gen.Convert

/-! `regions.convert`: a flagged `@intFromFloat` with its range check (Run.lean). -/

namespace FastInterp.Convert

def main : IO Unit := do
  compare (← dirOf "FAST_CONVERT") (Gen.Convert.mem0 .fresh) (pure ())
    (fun _ => operands.map fun a =>
      ⟨"regions.convert.toInt", [.float .f64 a], .int true 32 <$> Gen.Convert.toInt a⟩) ["regions.convert.toInt"]

end FastInterp.Convert
