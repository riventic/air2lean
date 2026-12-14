import StridedAvx.Gen

/-! The results of `strided_avx_main.zig` on the self-hosted x86_64 backend
(`strided-avx-x86_64-linux-x86_64_v4.txt`), as kernel-checked runs of the functions translated from
`strided_avx.zig`'s AIR (`strided_mem_checks.py` writes this file). -/

/-- The result of `r` run from the program's start memory (its globals). -/
private def memoryValue {α : Type} (r : Zig.MemM α) : Option α :=
  ((r.run (StridedAvx.mem0 .fresh)).run.bind Except.toOption).map Prod.fst

theorem native_0_f80x5Second : (memoryValue (StridedAvx.f80x5Second (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 128 := by
  decide +kernel
theorem native_1_f80x5Second : (memoryValue (StridedAvx.f80x5Second (Zig.Float.ofBits (0x3ff8000000000000 : BitVec 64)))).map BitVec.toNat = some 13835058055282163840 := by
  decide +kernel
theorem native_2_f80x5Second : (memoryValue (StridedAvx.f80x5Second (Zig.Float.ofBits (0xd4cb6e83b85f253b : BitVec 64)))).map BitVec.toNat = some 15813296914845784192 := by
  decide +kernel
theorem native_3_u64x5Second : (memoryValue (StridedAvx.u64x5Second (0x0 : BitVec 64))).map BitVec.toNat = some 64 := by
  decide +kernel
theorem native_4_u64x5Second : (memoryValue (StridedAvx.u64x5Second (0xdeadbeef01234567 : BitVec 64))).map BitVec.toNat = some 13644637888523438862 := by
  decide +kernel
theorem native_5_bool300Second : (memoryValue (StridedAvx.bool300Second (0x0 : BitVec 64))).map BitVec.toNat = some 258708618364 := by
  decide +kernel
theorem native_6_bool300Second : (memoryValue (StridedAvx.bool300Second (0xffff000012345678 : BitVec 64))).map BitVec.toNat = some 18446462857203182212 := by
  decide +kernel
theorem native_7_bool520Second : (memoryValue (StridedAvx.bool520Second (0x0 : BitVec 64))).map BitVec.toNat = some 7566047373982433408 := by
  decide +kernel
theorem native_8_bool520Second : (memoryValue (StridedAvx.bool520Second (0x8000000000000001 : BitVec 64))).map BitVec.toNat = some 16789419410837209217 := by
  decide +kernel
theorem native_9_u64x5Lanes : (memoryValue (StridedAvx.u64x5Lanes (0x0 : BitVec 64))).map BitVec.toNat = some 71 := by
  decide +kernel
theorem native_10_u64x5Lanes : (memoryValue (StridedAvx.u64x5Lanes (0xdeadbeef01234567 : BitVec 64))).map BitVec.toNat = some 8842531703337326051 := by
  decide +kernel
theorem native_11_f80x5Lanes : (memoryValue (StridedAvx.f80x5Lanes (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 128 := by
  decide +kernel
theorem native_12_f80x5Lanes : (memoryValue (StridedAvx.f80x5Lanes (Zig.Float.ofBits (0xd4cb6e83b85f253b : BitVec 64)))).map BitVec.toNat = some 15813296914845784192 := by
  decide +kernel
theorem native_13_bool300Lanes : (memoryValue (StridedAvx.bool300Lanes (0x0 : BitVec 64))).map BitVec.toNat = some 18446742974197923912 := by
  decide +kernel
theorem native_14_bool300Lanes : (memoryValue (StridedAvx.bool300Lanes (0x1 : BitVec 64))).map BitVec.toNat = some 18446739675663040584 := by
  decide +kernel
theorem native_15_bool300Lanes : (memoryValue (StridedAvx.bool300Lanes (0x2 : BitVec 64))).map BitVec.toNat = some 18446742974197923904 := by
  decide +kernel
theorem native_16_bool300Lanes : (memoryValue (StridedAvx.bool300Lanes (0x3 : BitVec 64))).map BitVec.toNat = some 18446739675663040576 := by
  decide +kernel
