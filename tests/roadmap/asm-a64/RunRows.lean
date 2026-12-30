import Rows
import Limbs.Gen
import Env.Gen

/-! The generated functions of `limbs.zig` and `env.zig` on `rows.txt` (`tests/roadmap/asm-semantics/Rows.lean`). -/

def main : IO UInt32 := Rows.main [
  ("add256", Rows.Fn.run Limbs.add256), ("rem32", Rows.Fn.run Limbs.rem32), ("mul128", Rows.Fn.run Limbs.mul128),
  ("rgb565", Rows.Fn.run Limbs.rgb565), ("between", Rows.Fn.run Limbs.between),
  ("ticks", Rows.Fn.run Env.ticks), ("elapsed", Rows.Fn.run Env.elapsed),
  ("threadPointer", Rows.Fn.run Env.threadPointer), ("isaFeatures", Rows.Fn.run Env.isaFeatures),
  ("pauseThen", Rows.Fn.run Env.pauseThen)] "tests/roadmap/asm-a64/rows.txt"
