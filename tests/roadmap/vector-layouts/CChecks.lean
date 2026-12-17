import CMem.Gen

/-! The results of `c_mem_main.zig` on the C backend
(`c-mem-x86_64-linux.txt`), as kernel-checked runs of the functions translated from
`c_mem.zig`'s AIR (`strided_mem_checks.py` writes this file). -/

/-- The result of `r` run from the program's start memory (its globals). -/
private def memoryValue {α : Type} (r : Zig.MemM α) : Option α :=
  ((r.run (CMem.mem0 .fresh)).run.bind Except.toOption).map Prod.fst

theorem native_0_u8Pair : (memoryValue (CMem.u8Pair (0x0 : BitVec 8) (0x0 : BitVec 8))).map BitVec.toNat = some 4294967296 := by
  decide +kernel
theorem native_1_u8Pair : (memoryValue (CMem.u8Pair (0x1 : BitVec 8) (0xff : BitVec 8))).map BitVec.toNat = some 1108101496577 := by
  decide +kernel
theorem native_2_u8Pair : (memoryValue (CMem.u8Pair (0x5a : BitVec 8) (0xa5 : BitVec 8))).map BitVec.toNat = some 98963126461786 := by
  decide +kernel
theorem native_3_u32Second : (memoryValue (CMem.u32Second (0x0 : BitVec 32))).map BitVec.toNat = some 30064771072 := by
  decide +kernel
theorem native_4_u32Second : (memoryValue (CMem.u32Second (0xdeadbeef : BitVec 32))).map BitVec.toNat = some 30531762141 := by
  decide +kernel
theorem native_5_f80Image : (memoryValue (CMem.f80Image (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_6_f80Image : (memoryValue (CMem.f80Image (Zig.Float.ofBits (0x3ff8000000000000 : BitVec 64)))).map BitVec.toNat = some 13835058055282163712 := by
  decide +kernel
theorem native_7_f80Image : (memoryValue (CMem.f80Image (Zig.Float.ofBits (0xd4cb6e83b85f253b : BitVec 64)))).map BitVec.toNat = some 15813296914845784064 := by
  decide +kernel
theorem native_8_f64Second : (memoryValue (CMem.f64Second (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_9_f64Second : (memoryValue (CMem.f64Second (Zig.Float.ofBits (0x3ff8000000000000 : BitVec 64)))).map BitVec.toNat = some 4613937818241073152 := by
  decide +kernel
theorem native_10_f64Second : (memoryValue (CMem.f64Second (Zig.Float.ofBits (0xd4cb6e83b85f253b : BitVec 64)))).map BitVec.toNat = some 15337974467953370427 := by
  decide +kernel
theorem native_11_bool5Pair : (memoryValue (CMem.bool5Pair (0x0 : BitVec 8))).map BitVec.toNat = some 72340172838010880 := by
  decide +kernel
theorem native_12_bool5Pair : (memoryValue (CMem.bool5Pair (0x15 : BitVec 8))).map BitVec.toNat = some 281479271743489 := by
  decide +kernel
theorem native_13_bool5Pair : (memoryValue (CMem.bool5Pair (0xff : BitVec 8))).map BitVec.toNat = some 65793 := by
  decide +kernel
theorem native_14_boolLoad : (memoryValue (CMem.boolLoad (0x0 : BitVec 64))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_15_boolLoad : (memoryValue (CMem.boolLoad (0x100000100010100 : BitVec 64))).map BitVec.toNat = some 150 := by
  decide +kernel
theorem native_16_boolLoad : (memoryValue (CMem.boolLoad (0x101010101010101 : BitVec 64))).map BitVec.toNat = some 255 := by
  decide +kernel
theorem native_17_u16Load : (memoryValue (CMem.u16Load (0x0 : BitVec 64))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_18_u16Load : (memoryValue (CMem.u16Load (0xffffffffffff : BitVec 64))).map BitVec.toNat = some 65535 := by
  decide +kernel
theorem native_19_u16Load : (memoryValue (CMem.u16Load (0x123456789abc : BitVec 64))).map BitVec.toNat = some 57080 := by
  decide +kernel
theorem native_20_fields : (memoryValue (CMem.fields (0x0 : BitVec 16) (0x0 : BitVec 16))).map BitVec.toNat = some 8796093022208 := by
  decide +kernel
theorem native_21_fields : (memoryValue (CMem.fields (0x1ff : BitVec 16) (0xabcd : BitVec 16))).map BitVec.toNat = some 8798975361535 := by
  decide +kernel
