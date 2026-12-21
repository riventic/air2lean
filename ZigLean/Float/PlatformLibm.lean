import ZigLean.Float.LibmContract

/-!
# The platform's libm (premise MTH-08)

A program that links libc calls the platform's transcendental routines, which are not translated.
Their contract is an assumption. It is separate from the contract itself, so a proof about a
program without libc never sees it.
-/

namespace Zig

/-- **Premise MTH-08**: the platform's `f32` and `f64` routines of the profile `impl` have the
contract. A theorem takes this as a hypothesis; nothing proves it, and `scripts/premises.py`
accepts it only over a translation that records `--assume-platform-libm`.

`log10` is not covered: glibc documents an error of 2 units in the last place for it. The other
formats are not covered either: which routine serves them differs by target and version. -/
structure PlatformLibm (impl : LibmImpl) : Prop where
  f32 : ∀ op, op ≠ .log10 → LibmContract op .f32 (Float.libm impl op)
  f64 : ∀ op, op ≠ .log10 → LibmContract op .f64 (Float.libm impl op)

end Zig
