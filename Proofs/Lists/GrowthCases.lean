import Proofs.Lists.Growth
import Proofs.Lists.Open.V0_14_1.H_6c696e7578.Gen
import Proofs.Lists.Open.V0_15_2.H_6c696e7578.Gen
import Proofs.Lists.Open.V0_16_0.H_6c696e7578.Gen
import Proofs.Lists.Open.V0_17_1.H_6c696e7578.Gen

/-!
# Exact growth on a full list for each translated allocator client

The 0.14.1 and 0.15.2 loops return after one step on these inputs (`loop_step`). The later
translations compute the same saturating arithmetic directly on the requested length.
-/

namespace Lists.Append.Growth

open Zig

open Lists.Open.V0_14_1.H_6c696e7578 in
def linux0141 : Code where
  toGrowth := ofCall array_list_ArrayListAlignedUnmanaged_u32_null_growCapacity
  call := array_list_ArrayListAlignedUnmanaged_u32_null_growCapacity
  run c n hn := by
    have hloop := loop_step array_list_ArrayListAlignedUnmanaged_u32_null_growCapacityLocals.mk
      array_list_ArrayListAlignedUnmanaged_u32_null_growCapacityExit.ret hn
      (body := array_list_ArrayListAlignedUnmanaged_u32_null_growCapacity.loop4 n)
      (again := array_list_ArrayListAlignedUnmanaged_u32_null_growCapacity.again4)
      (fun h => by
        simp [array_list_ArrayListAlignedUnmanaged_u32_null_growCapacity.loop4, Zig.divTrunc,
          Zig.add, bump_safe, Zig.ge, Zig.le, h])
      fun _ => rfl
    unfold array_list_ArrayListAlignedUnmanaged_u32_null_growCapacity
    simp [hloop]
    rfl

open Lists.Open.V0_15_2.H_6c696e7578 in
def linux0152 : Code where
  toGrowth := ofCall array_list_Aligned_u32_null_growCapacity
  call := array_list_Aligned_u32_null_growCapacity
  run c n hn := by
    have hloop := loop_step array_list_Aligned_u32_null_growCapacityLocals.mk
      array_list_Aligned_u32_null_growCapacityExit.ret hn
      (body := array_list_Aligned_u32_null_growCapacity.loop4 n)
      (again := array_list_Aligned_u32_null_growCapacity.again4)
      (fun h => by
        simp [array_list_Aligned_u32_null_growCapacity.loop4, Zig.divTrunc, Zig.add, bump_safe,
          Zig.ge, Zig.le, h])
      fun _ => rfl
    unfold array_list_Aligned_u32_null_growCapacity
    simp [hloop]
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
