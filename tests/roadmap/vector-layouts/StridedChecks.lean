import StridedMem.Gen

/-! The results of `strided_mem_main.zig` on the self-hosted x86_64 backend
(`strided-mem-x86_64-linux.txt`), as kernel-checked runs of the functions translated from
`strided_mem.zig`'s AIR (`strided_mem_checks.py` writes this file). -/

/-- The result of `r` run from the program's start memory (its globals). -/
private def memoryValue {α : Type} (r : Zig.MemM α) : Option α :=
  ((r.run (StridedMem.mem0 .fresh)).run.bind Except.toOption).map Prod.fst

theorem native_0_u9Image : (memoryValue (StridedMem.u9Image (0x0 : BitVec 16) (0x0 : BitVec 16) (0x0 : BitVec 16))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_1_u9Image : (memoryValue (StridedMem.u9Image (0x1ff : BitVec 16) (0x100 : BitVec 16) (0xab : BitVec 16))).map BitVec.toNat = some 734456185343 := by
  decide +kernel
theorem native_2_u9Image : (memoryValue (StridedMem.u9Image (0xffff : BitVec 16) (0x1234 : BitVec 16) (0x8001 : BitVec 16))).map BitVec.toNat = some 4298375679 := by
  decide +kernel
theorem native_3_i9Image : (memoryValue (StridedMem.i9Image (0x0 : BitVec 16) (0x0 : BitVec 16))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_4_i9Image : (memoryValue (StridedMem.i9Image (0xffff : BitVec 16) (0xff : BitVec 16))).map BitVec.toNat = some 16777215 := by
  decide +kernel
theorem native_5_i9Image : (memoryValue (StridedMem.i9Image (0xff00 : BitVec 16) (0x7fff : BitVec 16))).map BitVec.toNat = some 4294967040 := by
  decide +kernel
theorem native_6_i24Image : (memoryValue (StridedMem.i24Image (0x0 : BitVec 32) (0x0 : BitVec 32))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_7_i24Image : (memoryValue (StridedMem.i24Image (0xffffffff : BitVec 32) (0x7fffff : BitVec 32))).map BitVec.toNat = some 36028797018963967 := by
  decide +kernel
theorem native_8_i24Image : (memoryValue (StridedMem.i24Image (0xff800000 : BitVec 32) (0x12345678 : BitVec 32))).map BitVec.toNat = some 14731776471597056 := by
  decide +kernel
theorem native_9_u8Pair : (memoryValue (StridedMem.u8Pair (0x0 : BitVec 8) (0x0 : BitVec 8))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_10_u8Pair : (memoryValue (StridedMem.u8Pair (0x1 : BitVec 8) (0xff : BitVec 8))).map BitVec.toNat = some 65281 := by
  decide +kernel
theorem native_11_u32Last : (memoryValue (StridedMem.u32Last (0x0 : BitVec 32))).map BitVec.toNat = some 4294967295 := by
  decide +kernel
theorem native_12_u32Last : (memoryValue (StridedMem.u32Last (0xdeadbeef : BitVec 32))).map BitVec.toNat = some 559038736 := by
  decide +kernel
theorem native_13_f80Image : (memoryValue (StridedMem.f80Image (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_14_f80Image : (memoryValue (StridedMem.f80Image (Zig.Float.ofBits (0x3ff8000000000000 : BitVec 64)))).map BitVec.toNat = some 13835058055282163712 := by
  decide +kernel
theorem native_15_f80Image : (memoryValue (StridedMem.f80Image (Zig.Float.ofBits (0xd4cb6e83b85f253b : BitVec 64)))).map BitVec.toNat = some 15813296914845784064 := by
  decide +kernel
theorem native_16_bool70 : (memoryValue (StridedMem.bool70 (0x0 : BitVec 64) (0x0 : BitVec 8))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_17_bool70 : (memoryValue (StridedMem.bool70 (0x0 : BitVec 64) (0x21 : BitVec 8))).map BitVec.toNat = some 3 := by
  decide +kernel
theorem native_18_bool70 : (memoryValue (StridedMem.bool70 (0x8000000000000001 : BitVec 64) (0x0 : BitVec 8))).map BitVec.toNat = some 9223372036854775809 := by
  decide +kernel
theorem native_19_bool70 : (memoryValue (StridedMem.bool70 (0x8000000000000001 : BitVec 64) (0x21 : BitVec 8))).map BitVec.toNat = some 9223372036854775812 := by
  decide +kernel
theorem native_20_bool70 : (memoryValue (StridedMem.bool70 (0xdeadbeef01234567 : BitVec 64) (0x0 : BitVec 8))).map BitVec.toNat = some 16045690981116495207 := by
  decide +kernel
theorem native_21_bool70 : (memoryValue (StridedMem.bool70 (0xdeadbeef01234567 : BitVec 64) (0x21 : BitVec 8))).map BitVec.toNat = some 16045690981116495210 := by
  decide +kernel
theorem native_22_u24Load : (memoryValue (StridedMem.u24Load (0x0 : BitVec 64))).map BitVec.toNat = some 90 := by
  decide +kernel
theorem native_23_u24Load : (memoryValue (StridedMem.u24Load (0xffffffffffff : BitVec 64))).map BitVec.toNat = some 90 := by
  decide +kernel
theorem native_24_u24Load : (memoryValue (StridedMem.u24Load (0x123456789abc : BitVec 64))).map BitVec.toNat = some 6991684 := by
  decide +kernel
theorem native_25_fields : (memoryValue (StridedMem.fields (0x0 : BitVec 16) (0x0 : BitVec 16))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_26_fields : (memoryValue (StridedMem.fields (0x1ff : BitVec 16) (0xabcd : BitVec 16))).map BitVec.toNat = some 2194758500863 := by
  decide +kernel
