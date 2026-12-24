import ZigLean.Float.LibmContract

/-!
# The platform's libm (premise MTH-08)

Some Zig versions link the platform's transcendental routines into a program with libc
(`docs/floats.md`). These are not translated, so their contract is an assumption. It is separate
from the contract itself: a proof about a program that uses compiler_rt never sees it.
-/

namespace Zig

/-- **Premise MTH-08**: every `f32` and `f64` routine of the platform that a program of the profile
`impl` is linked to has the contract, also one that the compiler calls in place of the routine that
the operation names (`__sincosf_stret`). It says nothing about a result that the compiler computes
itself, so it gives `LibmMeets` only where the profile does not fold (`LibmMeets.of_linked`). A theorem takes this as a hypothesis; nothing proves it, and `scripts/premises.py`
accepts it only over a translation that records `--assume-platform-libm`. The other formats are
not covered: their `f128` routines miss the contract natively. -/
structure PlatformLibm (impl : LibmImpl) : Prop where
  f32 : ∀ op k, LibmContract op .f32 (Float.libm impl op (.linked k))
  f64 : ∀ op k, LibmContract op .f64 (Float.libm impl op (.linked k))

end Zig
