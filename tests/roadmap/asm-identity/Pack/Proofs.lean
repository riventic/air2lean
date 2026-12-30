import Pack.Gen

/-!
# Two aarch64 blocks that differ only in the names of their operands

`Pack/Gen.lean` is the translation of `pack.zig`. Each function calls the definition of its own
block, so their values differ (`rgb565_ne_bgr565`).
-/

open Zig Zig.Isa.A64

namespace Pack

/-- `rgb565` puts `r` in the highest bits. -/
theorem rgb565_spec (r g b : BitVec 8) :
    rgb565 r g b = pure ((b >>> 3).setWidth 32 ||| (g >>> 2).setWidth 32 <<< 5 |||
      (r >>> 3).setWidth 32 <<< 11) := by
  simp [rgb565, zig_unfold]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- `bgr565` puts `b` in the highest bits. -/
theorem bgr565_spec (r g b : BitVec 8) :
    bgr565 r g b = pure ((r >>> 3).setWidth 32 ||| (g >>> 2).setWidth 32 <<< 5 |||
      (b >>> 3).setWidth 32 <<< 11) := by
  simp [bgr565, zig_unfold]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- A red pixel: the two functions are not the same one. -/
theorem rgb565_ne_bgr565 : rgb565 255 0 0 = pure 0xF800 ∧ bgr565 255 0 0 = pure 0x1F := by
  rw [rgb565_spec, bgr565_spec]
  exact ⟨rfl, rfl⟩

end Pack
