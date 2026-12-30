import Rows
import AsmEffects.Gen
import AsmEnv.Gen

/-! The generated functions of both fixtures on `rows.txt` (`tests/roadmap/asm-semantics/Rows.lean`). -/

def main : IO UInt32 := Rows.main [
  ("addr", Rows.Fn.run AsmEffects.addr), ("barrier", Rows.Fn.run AsmEffects.barrier),
  ("incLocal", Rows.Fn.run AsmEffects.incLocal), ("incm", Rows.Fn.run AsmEffects.incm),
  ("setm", Rows.Fn.run AsmEffects.setm), ("swapm", Rows.Fn.run AsmEffects.swapm),
  ("ticks", Rows.Fn.run AsmEnv.ticks), ("elapsed", Rows.Fn.run AsmEnv.elapsed),
  ("random", Rows.Fn.run AsmEnv.random), ("rand64", Rows.Fn.run AsmEnv.rand64),
  ("loadm", Rows.Fn.run AsmEnv.loadm), ("fill", Rows.Fn.run AsmEnv.fill), ("copy", Rows.Fn.run AsmEnv.copy)]
  "tests/roadmap/asm-effects/rows.txt"
