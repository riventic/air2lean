import ZigLean.Float.FastOps
import Air2Lean.Air.Op

/-!
# Flagged float operations in the AIR semantics

What an operation under `@setFloatMode(.optimized)` computes on the expressions of its operands, for the
interpreter `Air2Lean/Sem.lean` (its arms add the values, the types and the lanes). The operations are
ZigLean's (`ZigLean/Float/FastOps.lean`), as in the generated code.

The interpreter runs the program that `FastMath.lower` (`Air2Lean/FastMath.lean`) makes, where a flagged
region computes an expression (`Zig.FExpr`), a float enters it by `FastUn.leaf` and each use outside reads
one permitted float by `FastUn.observe`. So the lowering and its rejections are a part of the meaning of a
program with flagged operations, trusted with the interpreter (docs/air-semantics.md §Flagged floats). A
flagged operation on floats, which no lowering made, is stuck.
-/

namespace Air2Lean.Sem

open Zig (MemM FloatFmt FExpr)

/-- What a flagged operation on two operands gives: an expression, or the answer of a comparison. -/
inductive FastRes (fmt : FloatFmt) where
  | expr (e : FExpr fmt)
  | bool (b : Bool)

/-- A flagged operation on two scalars; `cmp` is the strict comparison of each operator. -/
def fastBin {fmt : FloatFmt} (cmp : CmpOp → Zig.Float fmt → Zig.Float fmt → Bool) (op : FastBin)
    (a b : FExpr fmt) : MemM (FastRes fmt) :=
  match op with
  | .arith .add => do pure (.expr (← Zig.Float.fastAdd a b))
  | .arith .sub => do pure (.expr (← Zig.Float.fastSub a b))
  | .arith .mul => do pure (.expr (← Zig.Float.fastMul a b))
  | .quot => do pure (.expr (← Zig.Float.fastDiv a b))
  | .div .divTrunc => do pure (.expr (← Zig.Float.fastDivTrunc a b))
  | .div .divFloor => do pure (.expr (← Zig.Float.fastDivFloor a b))
  | .div .divCeil => do pure (.expr (← Zig.Float.fastDivCeil a b))
  | .div .divExact => do pure (.expr (← Zig.Float.fastDivExact a b))
  | .div .rem => do pure (.expr (← Zig.Float.fastRem a b))
  | .div .mod => do pure (.expr (← Zig.Float.fastMod a b))
  -- A program with one is rejected (`CheckCtx.checkExactDivisionCall`).
  | .div .divExactSafe => StateT.lift (ExceptT.mk none)
  | .cmp op => do pure (.bool (← Zig.Float.fastCmp (cmp op) a b))

/-- A flagged `@reduce` of the lanes `e :: es`; `none` for a bitwise one, which no float has. -/
def fastReduce? {fmt : FloatFmt} (op : ReduceOp) (e : FExpr fmt) (es : List (FExpr fmt)) :
    Option (MemM (FExpr fmt)) :=
  match op with
  | .add => some (do Zig.Float.fastReduceAdd e es)
  | .mul => some (do Zig.Float.fastReduceMul e es)
  | .min => some (Zig.Float.fastReduceMin e es)
  | .max => some (Zig.Float.fastReduceMax e es)
  | .and | .or | .xor => none

end Air2Lean.Sem
