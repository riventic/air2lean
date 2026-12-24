import ZigLean.Float.Libm
import ZigLean.Mem.Basic

/-!
# A call of a transcendental function

Two dynamic calls of one transcendental function on one operand can give different results: the
compiler folds one of them, or joins it with another call, and the program's routine computes the
other (docs/architecture-audit/2026-12-08-libm-fold.md, docs/research/F02.md §Result relation). So a
call is a step of the memory monad: the next word of the explicit oracle `Mem.arbitrary` picks the
implementation. The result is one value, however often the program uses it.

`FTotalTriple.libmCall` (ZigLean/Sep/Alloc/Wrappers.lean) and `ThreadLocal.libmCall`
(ZigLean/Sep/Fsym/AutoThread.lean) are its rules: the result is that of *some* implementation that the
profile uses. A client therefore assumes the contract of all of them (`LibmMeets`).
-/

namespace Zig

variable {fmt : FloatFmt}

/-- `@sin`, …, `@log10` at `x` in the profile `impl`. -/
def Float.libmCall (impl : LibmImpl) (op : LibmOp) (x : Float fmt) : MemM (Float fmt) := do
  pure (Float.libm impl op (impl.pick (← arbitraryWord)) x)

theorem Float.libmCall_run (impl : LibmImpl) (op : LibmOp) (x : Float fmt) (m : Mem) :
    (Float.libmCall impl op x).run m =
      pure (Float.libm impl op (impl.pick (m.arbitrary.getD m.arbitraryNext 0)) x,
        { m with arbitraryNext := m.arbitraryNext + 1 }) := rfl

end Zig
