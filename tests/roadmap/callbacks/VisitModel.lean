import CallbackModel

/-! An implementation of `CallbackModel.contract` that runs, for the comparison of Interp.lean: the opaque
`CallbackModel.visit` shows neither its arguments nor an effect. -/

namespace VisitModel
open Zig

/-- One `u32` store to the context, of a value that both arguments and the old one decide. -/
def visit : Ptr × BitVec 32 → MemM Bool := fun (ctx, x) => do
  store 4 ctx ((← load (BitVec 32) 4 ctx) * 2 + x)
  pure true

end VisitModel
