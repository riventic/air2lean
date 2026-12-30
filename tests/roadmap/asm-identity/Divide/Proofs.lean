import Divide.Gen

/-!
# Two x86_64 blocks that differ only in the names of their operands

`Divide/Gen.lean` is the translation of `divide.zig`: `quotient` divides by its second argument,
`quotientSelf` by its first one, with the same template and constraints.
-/

open Zig

namespace Divide

theorem quotient_spec (a b : BitVec 32) (hb : b ≠ 0) : quotient a b = pure (a / b) := by
  simp [quotient, show ¬b = 0#32 from hb, zig_unfold]

theorem quotient_zero (a : BitVec 32) : quotient a 0 = throw .trap := by
  simp [quotient, zig_unfold]

theorem quotientSelf_spec (a b : BitVec 32) (ha : a ≠ 0) : quotientSelf a b = pure (a / a) := by
  simp [quotientSelf, show ¬a = 0#32 from ha, zig_unfold]

/-- `quotientSelf` faults for a zero `a`, whatever `b` is. -/
theorem quotientSelf_zero (b : BitVec 32) : quotientSelf 0 b = throw .trap := by
  simp [quotientSelf, zig_unfold]

end Divide
