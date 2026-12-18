import Proofs.Lists.Growth
import Proofs.Lists.Open.V0_15_2.H_6c696e7578.Gen
import Proofs.Lists.Open.V0_16_0.H_6c696e7578.Gen
import Proofs.Lists.Open.V0_17_1.H_6c696e7578.Gen

/-!
# Exact growth on a full list for each translated allocator client

The 0.15.2 loop returns after one step on these inputs. The later translations compute
the same saturating arithmetic directly on the requested length.
-/

namespace Lists.Append.Growth

open Zig

private theorem value (x : BitVec 64) :
    Zig.addSat false x (x / 2#64 + 32#64) = BitVec.ofNat 64 (fromLength.growTo x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [step_value, BitVec.toNat_ofNat]
  change _ = Min.min (x.toNat + (x.toNat / 2 + 32)) (2 ^ 64 - 1) % (2 ^ 64)
  rw [Nat.mod_eq_of_lt (by omega)]

open Lists.Open.V0_15_2.H_6c696e7578 in
def linux0152 : Code where
  toGrowth := ofCall array_list_Aligned_u32_null_growCapacity
  call := array_list_Aligned_u32_null_growCapacity
  run c n hn := by
    let next := Zig.addSat false c (c / 2#64 + 32#64)
    have hle : n.ule next = true := by
      have := n.isLt
      unfold next
      simp [BitVec.ule, step_value]
      omega
    have body : (array_list_Aligned_u32_null_growCapacity.loop4 n).run ⟨c⟩ =
        pure (.ret next, ⟨next⟩) := by
      unfold next at *
      simp [array_list_Aligned_u32_null_growCapacity.loop4, Zig.divTrunc, Zig.add,
        bump_safe, Zig.ge, Zig.le, hle]
    have hloop := Zig.loop_run (array_list_Aligned_u32_null_growCapacity.loop4 n)
      array_list_Aligned_u32_null_growCapacity.again4 ⟨c⟩
    rw [body] at hloop
    simp [array_list_Aligned_u32_null_growCapacity.again4] at hloop
    have eq : next = BitVec.ofNat 64 (fromCapacity.growTo n.toNat) := by
      rw [hn]
      exact value c
    unfold array_list_Aligned_u32_null_growCapacity
    simp [hloop, eq]
    rfl

open Lists.Open.V0_16_0.H_6c696e7578 in
def linux0160 : Code where
  toGrowth := ofCall array_list_Aligned_u32_null_growCapacity
  call _ := array_list_Aligned_u32_null_growCapacity
  run _ n _ := by
    simp [array_list_Aligned_u32_null_growCapacity, Zig.divTrunc, Zig.add, bump_safe, value]
    rfl

open Lists.Open.V0_17_1.H_6c696e7578 in
def linux0171 : Code where
  toGrowth := ofCall array_list_Aligned_u32_null_growCapacity
  call _ := array_list_Aligned_u32_null_growCapacity
  run _ n _ := by
    simp [array_list_Aligned_u32_null_growCapacity, Zig.divTrunc, Zig.add, bump_safe, value]
    rfl

end Lists.Append.Growth
