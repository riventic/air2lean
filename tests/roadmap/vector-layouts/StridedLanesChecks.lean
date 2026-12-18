import StridedLanes.Gen

/-! The results of `strided_lanes_main.zig` on the self-hosted x86_64 backend
(`strided-lanes-x86_64-linux.txt`), as kernel-checked runs of the functions translated from
`strided_lanes.zig`'s AIR (`strided_mem_checks.py` writes this file). -/

/-- The result of `r` run from the program's start memory (its globals). -/
private def memoryValue {α : Type} (r : Zig.MemM α) : Option α :=
  ((r.run (StridedLanes.mem0 .fresh)).run.bind Except.toOption).map Prod.fst

theorem native_0_u9Lanes : (memoryValue (StridedLanes.u9Lanes (0x0 : BitVec 16) (0x0 : BitVec 16) (0x0 : BitVec 16))).map BitVec.toNat = some 118502773376417792 := by
  decide +kernel
theorem native_1_u9Lanes : (memoryValue (StridedLanes.u9Lanes (0x1ff : BitVec 16) (0x100 : BitVec 16) (0xab : BitVec 16))).map BitVec.toNat = some 118502773387624959 := by
  decide +kernel
theorem native_2_u9Lanes : (memoryValue (StridedLanes.u9Lanes (0xffff : BitVec 16) (0x1234 : BitVec 16) (0x8001 : BitVec 16))).map BitVec.toNat = some 118502773376483839 := by
  decide +kernel
theorem native_3_i9Lanes : (memoryValue (StridedLanes.i9Lanes (0x0 : BitVec 16) (0x0 : BitVec 16))).map BitVec.toNat = some 4294770688 := by
  decide +kernel
theorem native_4_i9Lanes : (memoryValue (StridedLanes.i9Lanes (0xffff : BitVec 16) (0xff : BitVec 16))).map BitVec.toNat = some 18446463698244337663 := by
  decide +kernel
theorem native_5_i9Lanes : (memoryValue (StridedLanes.i9Lanes (0xff00 : BitVec 16) (0x7fff : BitVec 16))).map BitVec.toNat = some 18374967954648203008 := by
  decide +kernel
theorem native_6_i24Lanes : (memoryValue (StridedLanes.i24Lanes (0x0 : BitVec 32) (0x0 : BitVec 32))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_7_i24Lanes : (memoryValue (StridedLanes.i24Lanes (0xffffffff : BitVec 32) (0x7fffff : BitVec 32))).map BitVec.toNat = some 36028797027352574 := by
  decide +kernel
theorem native_8_i24Lanes : (memoryValue (StridedLanes.i24Lanes (0xff800000 : BitVec 32) (0x12345678 : BitVec 32))).map BitVec.toNat = some 14731776475027064 := by
  decide +kernel
theorem native_9_u24Lanes : (memoryValue (StridedLanes.u24Lanes (0x0 : BitVec 32) (0x0 : BitVec 32))).map BitVec.toNat = some 8589934592 := by
  decide +kernel
theorem native_10_u24Lanes : (memoryValue (StridedLanes.u24Lanes (0xffffff : BitVec 32) (0x123456 : BitVec 32))).map BitVec.toNat = some 5124084979466239 := by
  decide +kernel
theorem native_11_u24Lanes : (memoryValue (StridedLanes.u24Lanes (0xdeadbeef : BitVec 32) (0x1020304 : BitVec 32))).map BitVec.toNat = some 566274269495023 := by
  decide +kernel
theorem native_12_u1Lanes : (memoryValue (StridedLanes.u1Lanes (0x0 : BitVec 8) (0x0 : BitVec 8))).map BitVec.toNat = some 281479271743488 := by
  decide +kernel
theorem native_13_u1Lanes : (memoryValue (StridedLanes.u1Lanes (0x1 : BitVec 8) (0xff : BitVec 8))).map BitVec.toNat = some 72057598332960769 := by
  decide +kernel
theorem native_14_u1Lanes : (memoryValue (StridedLanes.u1Lanes (0xfe : BitVec 8) (0x3 : BitVec 8))).map BitVec.toNat = some 72057598332960768 := by
  decide +kernel
theorem native_15_u8Lanes : (memoryValue (StridedLanes.u8Lanes (0x0 : BitVec 8) (0x0 : BitVec 8))).map BitVec.toNat = some 4415226511616 := by
  decide +kernel
theorem native_16_u8Lanes : (memoryValue (StridedLanes.u8Lanes (0xfd : BitVec 8) (0x80 : BitVec 8))).map BitVec.toNat = some 1105970855677 := by
  decide +kernel
theorem native_17_i16Lanes : (memoryValue (StridedLanes.i16Lanes (0x0 : BitVec 16) (0x0 : BitVec 16))).map BitVec.toNat = some 281444911939584 := by
  decide +kernel
theorem native_18_i16Lanes : (memoryValue (StridedLanes.i16Lanes (0xffff : BitVec 16) (0xfed4 : BitVec 16))).map BitVec.toNat = some 18362583029883666431 := by
  decide +kernel
theorem native_19_i16Lanes : (memoryValue (StridedLanes.i16Lanes (0x7fff : BitVec 16) (0x8000 : BitVec 16))).map BitVec.toNat = some 9223653483914231807 := by
  decide +kernel
theorem native_20_u32Lanes : (memoryValue (StridedLanes.u32Lanes (0x0 : BitVec 32) (0x0 : BitVec 32))).map BitVec.toNat = some 281470681743360 := by
  decide +kernel
theorem native_21_u32Lanes : (memoryValue (StridedLanes.u32Lanes (0xdeadbeef : BitVec 32) (0x1234567 : BitVec 32))).map BitVec.toNat = some 16045552584385316199 := by
  decide +kernel
theorem native_22_u64Lanes : (memoryValue (StridedLanes.u64Lanes (0x0 : BitVec 64) (0x0 : BitVec 64))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_23_u64Lanes : (memoryValue (StridedLanes.u64Lanes (0xdeadbeef01234567 : BitVec 64) (0xffffffffffffffff : BitVec 64))).map BitVec.toNat = some 2401053092593056409 := by
  decide +kernel
theorem native_24_u65Lanes : (memoryValue (StridedLanes.u65Lanes (0x0 : BitVec 64) (0x0 : BitVec 64))).map BitVec.toNat = some 9295429630892703744 := by
  decide +kernel
theorem native_25_u65Lanes : (memoryValue (StridedLanes.u65Lanes (0xdeadbeef01234567 : BitVec 64) (0x8000000000000001 : BitVec 64))).map BitVec.toNat = some 4683743612465315841 := by
  decide +kernel
theorem native_26_u128Lanes : (memoryValue (StridedLanes.u128Lanes (0x0 : BitVec 64) (0x0 : BitVec 64))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_27_u128Lanes : (memoryValue (StridedLanes.u128Lanes (0xdeadbeef01234567 : BitVec 64) (0x8000000000000001 : BitVec 64))).map BitVec.toNat = some 6822318944261719396 := by
  decide +kernel
theorem native_28_f16Lanes : (memoryValue (StridedLanes.f16Lanes (0x0 : BitVec 16) (0x0 : BitVec 16))).map BitVec.toNat = some 13835269161514696704 := by
  decide +kernel
theorem native_29_f16Lanes : (memoryValue (StridedLanes.f16Lanes (0x3c00 : BitVec 16) (0xb800 : BitVec 16))).map BitVec.toNat = some 13835269164601719808 := by
  decide +kernel
theorem native_30_f16Lanes : (memoryValue (StridedLanes.f16Lanes (0x7c00 : BitVec 16) (0x1 : BitVec 16))).map BitVec.toNat = some 13835269161514793984 := by
  decide +kernel
theorem native_31_f32Lanes : (memoryValue (StridedLanes.f32Lanes (0x0 : BitVec 32) (0x0 : BitVec 32))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_32_f32Lanes : (memoryValue (StridedLanes.f32Lanes (0x3f800000 : BitVec 32) (0xbf000000 : BitVec 32))).map BitVec.toNat = some 4575657224612872192 := by
  decide +kernel
theorem native_33_f32Lanes : (memoryValue (StridedLanes.f32Lanes (0x7f800000 : BitVec 32) (0x1 : BitVec 32))).map BitVec.toNat = some 9187343239835811841 := by
  decide +kernel
theorem native_34_f64Lanes : (memoryValue (StridedLanes.f64Lanes (0x0 : BitVec 64) (0x0 : BitVec 64))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_35_f64Lanes : (memoryValue (StridedLanes.f64Lanes (0x3ff0000000000000 : BitVec 64) (0xbfe0000000000000 : BitVec 64))).map BitVec.toNat = some 9227875636482146304 := by
  decide +kernel
theorem native_36_f64Lanes : (memoryValue (StridedLanes.f64Lanes (0x7ff0000000000000 : BitVec 64) (0x1 : BitVec 64))).map BitVec.toNat = some 9218868437227405313 := by
  decide +kernel
theorem native_37_f80Lanes : (memoryValue (StridedLanes.f80Lanes (Zig.Float.ofBits (0x0 : BitVec 64)) (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_38_f80Lanes : (memoryValue (StridedLanes.f80Lanes (Zig.Float.ofBits (0x3ff8000000000000 : BitVec 64)) (Zig.Float.ofBits (0xbfe0000000000000 : BitVec 64)))).map BitVec.toNat = some 4611123068473966592 := by
  decide +kernel
theorem native_39_f80Lanes : (memoryValue (StridedLanes.f80Lanes (Zig.Float.ofBits (0xd4cb6e83b85f253b : BitVec 64)) (Zig.Float.ofBits (0x401c000000000000 : BitVec 64)))).map BitVec.toNat = some 11529496521045180416 := by
  decide +kernel
theorem native_40_f128Lanes : (memoryValue (StridedLanes.f128Lanes (Zig.Float.ofBits (0x0 : BitVec 64)) (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_41_f128Lanes : (memoryValue (StridedLanes.f128Lanes (Zig.Float.ofBits (0x3ff8000000000000 : BitVec 64)) (Zig.Float.ofBits (0xbfe0000000000000 : BitVec 64)))).map BitVec.toNat = some 13835621005235585024 := by
  decide +kernel
theorem native_42_f128Lanes : (memoryValue (StridedLanes.f128Lanes (Zig.Float.ofBits (0xd4cb6e83b85f253b : BitVec 64)) (Zig.Float.ofBits (0x401c000000000000 : BitVec 64)))).map BitVec.toNat = some 13835691373979762688 := by
  decide +kernel
theorem native_43_bool5Lanes : (memoryValue (StridedLanes.bool5Lanes false false)).map BitVec.toNat = some 2 := by
  decide +kernel
theorem native_44_bool5Lanes : (memoryValue (StridedLanes.bool5Lanes true true)).map BitVec.toNat = some 267 := by
  decide +kernel
theorem native_45_bool5Lanes : (memoryValue (StridedLanes.bool5Lanes true false)).map BitVec.toNat = some 3 := by
  decide +kernel
theorem native_46_bool17Lanes : (memoryValue (StridedLanes.bool17Lanes false false)).map BitVec.toNat = some 2863311530 := by
  decide +kernel
theorem native_47_bool17Lanes : (memoryValue (StridedLanes.bool17Lanes true true)).map BitVec.toNat = some 3305693227691 := by
  decide +kernel
theorem native_48_bool17Lanes : (memoryValue (StridedLanes.bool17Lanes false true)).map BitVec.toNat = some 1106669906602 := by
  decide +kernel
theorem native_49_bool40Lanes : (memoryValue (StridedLanes.bool40Lanes (0x0 : BitVec 64) false)).map BitVec.toNat = some 0 := by
  decide +kernel
theorem native_50_bool40Lanes : (memoryValue (StridedLanes.bool40Lanes (0x0 : BitVec 64) true)).map BitVec.toNat = some 1108101562368 := by
  decide +kernel
theorem native_51_bool40Lanes : (memoryValue (StridedLanes.bool40Lanes (0xffffffffff : BitVec 64) false)).map BitVec.toNat = some 1090921693183 := by
  decide +kernel
theorem native_52_bool40Lanes : (memoryValue (StridedLanes.bool40Lanes (0xffffffffff : BitVec 64) true)).map BitVec.toNat = some 2199023255551 := by
  decide +kernel
theorem native_53_bool40Lanes : (memoryValue (StridedLanes.bool40Lanes (0x123456789a : BitVec 64) false)).map BitVec.toNat = some 69597558938 := by
  decide +kernel
theorem native_54_bool40Lanes : (memoryValue (StridedLanes.bool40Lanes (0x123456789a : BitVec 64) true)).map BitVec.toNat = some 1177699121306 := by
  decide +kernel
theorem native_55_globalLane : (memoryValue (StridedLanes.globalLane (0x0 : BitVec 32))).map BitVec.toNat = some 2236962 := by
  decide +kernel
theorem native_56_globalLane : (memoryValue (StridedLanes.globalLane (0xabcdef : BitVec 32))).map BitVec.toNat = some 12350597438004929058 := by
  decide +kernel
theorem native_57_globalLane : (memoryValue (StridedLanes.globalLane (0xffffffff : BitVec 32))).map BitVec.toNat = some 18374687574890521122 := by
  decide +kernel
