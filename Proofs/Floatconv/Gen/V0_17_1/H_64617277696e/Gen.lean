-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"apple_m5","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["aes","alternate_sextload_cvt_f32_pattern","altnzcv","am","amvs","arith_bcc_fusion","arith_cbz_fusion","bf16","bti","ccdp","ccidx","ccpp","complxnum","contextidr_el2","crc","cssc","disable_latency_sched_heuristic","dit","dotprod","ecv","el2vmsa","el3","fgt","flagm","fp16fml","fp_armv8","fpac","fptoint","fullfp16","fuse_address","fuse_adrp_add","fuse_aes","fuse_arith_logic","fuse_crypto_eor","fuse_csel","fuse_literals","hbc","hcx","i8mm","jsconv","lor","lse","lse2","max_interleave_factor_4","mpam","mte","neon","no_zcz_fpr64","nv","pan","pan_rwv","pauth","perfmon","predres","ras","rcpc","rcpc_immo","rdm","sb","sel2","sha2","sha3","sme","sme2","sme2p1","sme_b16b16","sme_f16f16","sme_f64f64","sme_i16i64","spe_eef","specres2","specrestrict","ssbs","sve_b16b16","tlb_rmi","tracev8_4","uaops","v8_1a","v8_2a","v8_3a","v8_4a","v8_5a","v8_6a","v8_7a","v8a","vh","wfxt","xs","zcm_fpr128","zcm_gpr64","zcz_fpr128","zcz_gpr32","zcz_gpr64"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-macos.27.0.1...27.0.1-none","zig_version":"0.17.1"}}
import ZigLean


namespace Floatconv.Gen.V0_17_1.H_64617277696e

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
    let i1 ← Zig.Float.softF80Chk [p0] (Zig.Float.convChk .f64 p0)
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

end Floatconv.Gen.V0_17_1.H_64617277696e