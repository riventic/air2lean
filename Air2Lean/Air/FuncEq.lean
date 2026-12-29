import Air2Lean.Air.Op

/-! The complete structural comparison of functions: every operation and every field of `Func` (`Global`'s is in
`Air2Lean/Air/Op.lean`). A module of its own, so the names of the derived instances do not depend on the module that
uses them. -/

namespace Air2Lean

deriving instance BEq for Op, SwitchCase, Inst, Func

/-- Are the two functions the same in every field? -/
def Func.same (f g : Func) : Bool := f == g

end Air2Lean
