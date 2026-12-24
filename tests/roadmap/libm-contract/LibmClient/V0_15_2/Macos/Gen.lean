-- air2lean-profile: {"admission":"unqualified-build-mode,platform-libm","correspondence":"model","float_semantics":"ieee","platform_libm":"libsystem","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"Debug","cpu":"apple_m1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["aes","aggressive_fma","alternate_sextload_cvt_f32_pattern","altnzcv","am","arith_bcc_fusion","arith_cbz_fusion","ccdp","ccidx","ccpp","complxnum","contextidr_el2","crc","disable_latency_sched_heuristic","dit","dotprod","el2vmsa","el3","flagm","fp16fml","fp_armv8","fptoint","fullfp16","fuse_address","fuse_aes","fuse_arith_logic","fuse_crypto_eor","fuse_csel","fuse_literals","jsconv","lor","lse","lse2","mpam","neon","nv","pan","pan_rwv","pauth","perfmon","predres","ras","rcpc","rcpc_immo","rdm","sb","sel2","sha2","sha3","specrestrict","ssbs","store_pair_suppress","tlb_rmi","tracev8_4","uaops","v8_1a","v8_2a","v8_3a","v8_4a","v8a","vh","zcm","zcz","zcz_gp"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-macos.13.0...15.6-none","zig_version":"0.15.2"}}
import ZigLean


namespace LibmClient.V0_15_2.Macos

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- What computes this profile's transcendental calls (premise MTH-02). -/
def libmImpl : Zig.LibmImpl := { key := "[\"0.15.2\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm\",\"zcz\",\"zcz_gp\"],\"Debug\",\"stage2_llvm\",true,\"static\"]", folds := false }

structure logistic__anon_22215c4607a4Locals where
  deriving Inhabited

inductive logistic__anon_22215c4607a4Exit where
  | ret (v : Zig.F32)
  | br1

def logistic__anon_22215c4607a4 (p0 : Zig.F32) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (Zig.Float.ge p0 (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32))
      if i2 then (do
        let i4 ← pure (Zig.Float.neg p0)
        let i5 ← Zig.callM (Zig.Float.libmCall libmImpl .exp i4)
        let i6 ← pure (Zig.Float.add (Zig.Float.ofBits (1065353216 : BitVec 32) : Zig.F32) i5)
        let i7 ← pure (Zig.Float.div (Zig.Float.ofBits (1065353216 : BitVec 32) : Zig.F32) i6)
        pure (.ret i7))
      else (do
        pure .br1)) : Zig.MM logistic__anon_22215c4607a4Locals logistic__anon_22215c4607a4Exit) with
    | .br1 => (do
      let i10 ← Zig.callM (Zig.Float.libmCall libmImpl .exp p0)
      let i11 ← pure (Zig.Float.add (Zig.Float.ofBits (1065353216 : BitVec 32) : Zig.F32) i10)
      let i12 ← pure (Zig.Float.div i10 i11)
      pure (.ret i12))
    | e => pure e) : Zig.MM logistic__anon_22215c4607a4Locals logistic__anon_22215c4607a4Exit).run' (default : logistic__anon_22215c4607a4Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] logistic__anon_22215c4607a4

structure logistic32Locals where
  deriving Inhabited

inductive logistic32Exit where
  | ret (v : Zig.F32)

def logistic32 (p0 : Zig.F32) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    let i1 ← Zig.callM (logistic__anon_22215c4607a4 p0)
    pure (.ret i1)) : Zig.MM logistic32Locals logistic32Exit).run' (default : logistic32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] logistic32

structure logistic__anon_f8849952c54cLocals where
  deriving Inhabited

inductive logistic__anon_f8849952c54cExit where
  | ret (v : Zig.F64)
  | br1

def logistic__anon_f8849952c54c (p0 : Zig.F64) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (Zig.Float.ge p0 (Zig.Float.ofBits (0 : BitVec 64) : Zig.F64))
      if i2 then (do
        let i4 ← pure (Zig.Float.neg p0)
        let i5 ← Zig.callM (Zig.Float.libmCall libmImpl .exp i4)
        let i6 ← pure (Zig.Float.add (Zig.Float.ofBits (4607182418800017408 : BitVec 64) : Zig.F64) i5)
        let i7 ← pure (Zig.Float.div (Zig.Float.ofBits (4607182418800017408 : BitVec 64) : Zig.F64) i6)
        pure (.ret i7))
      else (do
        pure .br1)) : Zig.MM logistic__anon_f8849952c54cLocals logistic__anon_f8849952c54cExit) with
    | .br1 => (do
      let i10 ← Zig.callM (Zig.Float.libmCall libmImpl .exp p0)
      let i11 ← pure (Zig.Float.add (Zig.Float.ofBits (4607182418800017408 : BitVec 64) : Zig.F64) i10)
      let i12 ← pure (Zig.Float.div i10 i11)
      pure (.ret i12))
    | e => pure e) : Zig.MM logistic__anon_f8849952c54cLocals logistic__anon_f8849952c54cExit).run' (default : logistic__anon_f8849952c54cLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] logistic__anon_f8849952c54c

structure logistic64Locals where
  deriving Inhabited

inductive logistic64Exit where
  | ret (v : Zig.F64)

def logistic64 (p0 : Zig.F64) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    let i1 ← Zig.callM (logistic__anon_f8849952c54c p0)
    pure (.ret i1)) : Zig.MM logistic64Locals logistic64Exit).run' (default : logistic64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] logistic64

end LibmClient.V0_15_2.Macos