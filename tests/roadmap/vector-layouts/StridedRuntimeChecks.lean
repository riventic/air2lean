import StridedRuntime.Gen

/-! The results of `strided_runtime_main.zig` on the self-hosted x86_64 backend
(`strided-runtime-x86_64-linux.txt`), as kernel-checked runs of the functions translated from
`strided_runtime.zig`'s AIR (`strided_mem_checks.py` writes this file). -/

/-- The result of `r` run from the program's start memory (its globals). -/
private def memoryValue {α : Type} (r : Zig.MemM α) : Option α :=
  ((r.run (StridedRuntime.mem0 .fresh)).run.bind Except.toOption).map Prod.fst

theorem native_0_u9At : (memoryValue (StridedRuntime.u9At (0x0 : BitVec 64) (0x0 : BitVec 16))).map BitVec.toNat = some 73184606358208512 := by
  decide +kernel
theorem native_1_u9At : (memoryValue (StridedRuntime.u9At (0x0 : BitVec 64) (0x1ff : BitVec 16))).map BitVec.toNat = some 73184606358209023 := by
  decide +kernel
theorem native_2_u9At : (memoryValue (StridedRuntime.u9At (0x0 : BitVec 64) (0xabcd : BitVec 16))).map BitVec.toNat = some 73184606358208973 := by
  decide +kernel
theorem native_3_u9At : (memoryValue (StridedRuntime.u9At (0x1 : BitVec 64) (0x0 : BitVec 16))).map BitVec.toNat = some 73184606341300481 := by
  decide +kernel
theorem native_4_u9At : (memoryValue (StridedRuntime.u9At (0x1 : BitVec 64) (0x1ff : BitVec 16))).map BitVec.toNat = some 73184606374789377 := by
  decide +kernel
theorem native_5_u9At : (memoryValue (StridedRuntime.u9At (0x1 : BitVec 64) (0xabcd : BitVec 16))).map BitVec.toNat = some 73184606371512577 := by
  decide +kernel
theorem native_6_u9At : (memoryValue (StridedRuntime.u9At (0x3 : BitVec 64) (0x0 : BitVec 16))).map BitVec.toNat = some 1112413438209 := by
  decide +kernel
theorem native_7_u9At : (memoryValue (StridedRuntime.u9At (0x3 : BitVec 64) (0x1ff : BitVec 16))).map BitVec.toNat = some 143834825512583425 := by
  decide +kernel
theorem native_8_u9At : (memoryValue (StridedRuntime.u9At (0x3 : BitVec 64) (0xabcd : BitVec 16))).map BitVec.toNat = some 129761076677050625 := by
  decide +kernel
theorem native_9_i24At : (memoryValue (StridedRuntime.i24At (0x0 : BitVec 64) (0x0 : BitVec 32))).map BitVec.toNat = some 18446744060824649730 := by
  decide +kernel
theorem native_10_i24At : (memoryValue (StridedRuntime.i24At (0x0 : BitVec 64) (0xffffffff : BitVec 32))).map BitVec.toNat = some 18446744060824649730 := by
  decide +kernel
theorem native_11_i24At : (memoryValue (StridedRuntime.i24At (0x0 : BitVec 64) (0x7fffff : BitVec 32))).map BitVec.toNat = some 18446744060824649730 := by
  decide +kernel
theorem native_12_i24At : (memoryValue (StridedRuntime.i24At (0x1 : BitVec 64) (0x0 : BitVec 32))).map BitVec.toNat = some 18446744060824649728 := by
  decide +kernel
theorem native_13_i24At : (memoryValue (StridedRuntime.i24At (0x1 : BitVec 64) (0xffffffff : BitVec 32))).map BitVec.toNat = some 18446744065119617023 := by
  decide +kernel
theorem native_14_i24At : (memoryValue (StridedRuntime.i24At (0x1 : BitVec 64) (0x7fffff : BitVec 32))).map BitVec.toNat = some 18446744060833038335 := by
  decide +kernel
theorem native_15_i24At : (memoryValue (StridedRuntime.i24At (0x2 : BitVec 64) (0x0 : BitVec 32))).map BitVec.toNat = some 2 := by
  decide +kernel
theorem native_16_i24At : (memoryValue (StridedRuntime.i24At (0x2 : BitVec 64) (0xffffffff : BitVec 32))).map BitVec.toNat = some 18446744069414584322 := by
  decide +kernel
theorem native_17_i24At : (memoryValue (StridedRuntime.i24At (0x2 : BitVec 64) (0x7fffff : BitVec 32))).map BitVec.toNat = some 36028792723996674 := by
  decide +kernel
theorem native_18_f80At : (memoryValue (StridedRuntime.f80At (0x0 : BitVec 64) (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 4611686018427387904 := by
  decide +kernel
theorem native_19_f80At : (memoryValue (StridedRuntime.f80At (0x0 : BitVec 64) (Zig.Float.ofBits (0xbfe0000000000000 : BitVec 64)))).map BitVec.toNat = some 13835058055282163712 := by
  decide +kernel
theorem native_20_f80At : (memoryValue (StridedRuntime.f80At (0x0 : BitVec 64) (Zig.Float.ofBits (0x54cb6e83b85f253b : BitVec 64)))).map BitVec.toNat = some 11201610896418396160 := by
  decide +kernel
theorem native_21_f80At : (memoryValue (StridedRuntime.f80At (0x1 : BitVec 64) (Zig.Float.ofBits (0x0 : BitVec 64)))).map BitVec.toNat = some 9223372036854775808 := by
  decide +kernel
theorem native_22_f80At : (memoryValue (StridedRuntime.f80At (0x1 : BitVec 64) (Zig.Float.ofBits (0xbfe0000000000000 : BitVec 64)))).map BitVec.toNat = some 13835058055282163712 := by
  decide +kernel
theorem native_23_f80At : (memoryValue (StridedRuntime.f80At (0x1 : BitVec 64) (Zig.Float.ofBits (0x54cb6e83b85f253b : BitVec 64)))).map BitVec.toNat = some 17130020494277667840 := by
  decide +kernel
theorem native_24_boolAt : (memoryValue (StridedRuntime.boolAt (0x0 : BitVec 64) false)).map BitVec.toNat = some 1364 := by
  decide +kernel
theorem native_25_boolAt : (memoryValue (StridedRuntime.boolAt (0x0 : BitVec 64) true)).map BitVec.toNat = some 1365 := by
  decide +kernel
theorem native_26_boolAt : (memoryValue (StridedRuntime.boolAt (0x1 : BitVec 64) false)).map BitVec.toNat = some 1365 := by
  decide +kernel
theorem native_27_boolAt : (memoryValue (StridedRuntime.boolAt (0x1 : BitVec 64) true)).map BitVec.toNat = some 1367 := by
  decide +kernel
theorem native_28_boolAt : (memoryValue (StridedRuntime.boolAt (0xb : BitVec 64) false)).map BitVec.toNat = some 1365 := by
  decide +kernel
theorem native_29_boolAt : (memoryValue (StridedRuntime.boolAt (0xb : BitVec 64) true)).map BitVec.toNat = some 3413 := by
  decide +kernel
