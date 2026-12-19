-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"znver4","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","adx","aes","allow_light_256_bit","avx","avx2","avx512bf16","avx512bitalg","avx512bw","avx512cd","avx512dq","avx512f","avx512ifma","avx512vbmi","avx512vbmi2","avx512vl","avx512vnni","avx512vpopcntdq","bmi","bmi2","branchfusion","clflushopt","clwb","clzero","cmov","crc32","cx16","cx8","evex512","f16c","fast_15bytenop","fast_bextr","fast_dpwssd","fast_imm16","fast_lzcnt","fast_movbe","fast_scalar_fsqrt","fast_scalar_shift_masks","fast_variable_perlane_shuffle","fast_vector_fsqrt","fma","fsgsbase","fsrm","fxsr","gfni","idivq_to_divl","invpcid","lzcnt","macrofusion","mmx","movbe","mwaitx","nopl","pclmul","pku","popcnt","prfchw","rdpid","rdpru","rdrnd","rdseed","sahf","sbb_dep_breaking","sha","shstk","slow_shld","smap","smep","sse","sse2","sse3","sse4_1","sse4_2","sse4a","ssse3","vaes","vpclmulqdq","vzeroupper","wbnoinvd","x87","xsave","xsavec","xsaveopt","xsaves"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-gnu.2.31","zig_version":"0.15.2"}}
import ZigLean


namespace Floatconv.Gen.V0_15_2.H_6c696e7578

structure bits32Locals where
  deriving Inhabited

inductive bits32Exit where
  | ret (v : BitVec 32)

def bits32 (p0 : Zig.F32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.Float.toBits? p0
    pure (.ret i1)) : Zig.M bits32Locals bits32Exit).run' (default : bits32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] bits32

structure f16ToF128Locals where
  deriving Inhabited

inductive f16ToF128Exit where
  | ret (v : Zig.F128)

def f16ToF128 (p0 : Zig.F16) : Zig.Result (Zig.F128) := do
  let e ← ((do
    let i1 ← Zig.Float.convChk .f128 p0
    pure (.ret i1)) : Zig.M f16ToF128Locals f16ToF128Exit).run' (default : f16ToF128Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] f16ToF128

structure f64ToF16Locals where
  deriving Inhabited

inductive f64ToF16Exit where
  | ret (v : Zig.F16)

def f64ToF16 (p0 : Zig.F64) : Zig.Result (Zig.F16) := do
  let e ← ((do
    let i1 ← Zig.Float.convChk .f16 p0
    pure (.ret i1)) : Zig.M f64ToF16Locals f64ToF16Exit).run' (default : f64ToF16Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64ToF16

structure f80ToF64Locals where
  deriving Inhabited

inductive f80ToF64Exit where
  | ret (v : Zig.F64)

def f80ToF64 (p0 : Zig.F80) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i1 ← Zig.Float.convChk .f64 p0
    pure (.ret i1)) : Zig.M f80ToF64Locals f80ToF64Exit).run' (default : f80ToF64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] f80ToF64

structure fromI64Locals where
  deriving Inhabited

inductive fromI64Exit where
  | ret (v : Zig.F32)

def fromI64 (p0 : BitVec 64) : Zig.Result (Zig.F32) := do
  let e ← ((do
    let i1 ← pure (Zig.Float.ofInt .f32 true p0)
    pure (.ret i1)) : Zig.M fromI64Locals fromI64Exit).run' (default : fromI64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] fromI64

structure fromU128Locals where
  deriving Inhabited

inductive fromU128Exit where
  | ret (v : Zig.F64)

def fromU128 (p0 : BitVec 128) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i1 ← pure (Zig.Float.ofInt .f64 false p0)
    pure (.ret i1)) : Zig.M fromU128Locals fromU128Exit).run' (default : fromU128Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] fromU128

structure ofBits64Locals where
  deriving Inhabited

inductive ofBits64Exit where
  | ret (v : Zig.F64)

def ofBits64 (p0 : BitVec 64) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i1 ← pure ((Zig.Float.ofBits p0) : Zig.F64)
    pure (.ret i1)) : Zig.M ofBits64Locals ofBits64Exit).run' (default : ofBits64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] ofBits64

structure toByteLocals where
  deriving Inhabited

inductive toByteExit where
  | ret (v : BitVec 8)

def toByte (p0 : Zig.F32) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← Zig.Float.toInt false 8 true p0
    pure (.ret i1)) : Zig.M toByteLocals toByteExit).run' (default : toByteLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] toByte

structure toI32Locals where
  deriving Inhabited

inductive toI32Exit where
  | ret (v : BitVec 32)

def toI32 (p0 : Zig.F64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.Float.toInt true 32 true p0
    pure (.ret i1)) : Zig.M toI32Locals toI32Exit).run' (default : toI32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] toI32

structure toU64Locals where
  deriving Inhabited

inductive toU64Exit where
  | ret (v : BitVec 64)

def toU64 (p0 : Zig.F32) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.Float.toInt false 64 true p0
    pure (.ret i1)) : Zig.M toU64Locals toU64Exit).run' (default : toU64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] toU64

end Floatconv.Gen.V0_15_2.H_6c696e7578