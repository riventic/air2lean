import ZigLean.Float.LibmContract

/-!
# The platform's libm (premise MTH-08)

Some Zig versions link the platform's transcendental routines into a program with libc
(`docs/floats.md`). These are not translated, so their contract is an assumption. It is separate
from the contract itself: a proof about a program that uses compiler_rt never sees it.
-/

namespace Zig

/-- **Premise MTH-08**: the platform's `f32` and `f64` routines of the profile `impl` have the
contract. A theorem takes this as a hypothesis; nothing proves it, and `scripts/premises.py`
accepts it only over a translation that records `--assume-platform-libm`. The other formats are
not covered: their `f128` routines miss the contract natively. -/
structure PlatformLibm (impl : LibmImpl) : Prop where
  f32 : ∀ op, LibmContract op .f32 (Float.libm impl op)
  f64 : ∀ op, LibmContract op .f64 (Float.libm impl op)

end Zig
