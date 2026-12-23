-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"znver4","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","adx","aes","allow_light_256_bit","avx","avx2","avx512bf16","avx512bitalg","avx512bw","avx512cd","avx512dq","avx512f","avx512ifma","avx512vbmi","avx512vbmi2","avx512vl","avx512vnni","avx512vpopcntdq","bmi","bmi2","branchfusion","clflushopt","clwb","clzero","cmov","crc32","cx16","cx8","evex512","f16c","fast_15bytenop","fast_bextr","fast_dpwssd","fast_imm16","fast_lzcnt","fast_movbe","fast_scalar_fsqrt","fast_scalar_shift_masks","fast_variable_perlane_shuffle","fast_vector_fsqrt","fma","fsgsbase","fsrm","fxsr","gfni","idivq_to_divl","invpcid","lzcnt","macrofusion","mmx","movbe","mwaitx","nopl","pclmul","pku","popcnt","prfchw","rdpid","rdpru","rdrnd","rdseed","sahf","sbb_dep_breaking","sha","shstk","slow_shld","smap","smep","sse","sse2","sse3","sse4_1","sse4_2","sse4a","ssse3","vaes","vpclmulqdq","vzeroupper","wbnoinvd","x87","xsave","xsavec","xsaveopt","xsaves"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-gnu.2.28","zig_version":"0.14.1"}}
import ZigLean


namespace Options.Gen.V0_14_1.H_6c696e7578

structure findLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive findExit where
  | ret (v : Option (BitVec 64))
  | br14
  | br8
  | br5
  | rep6

def find.again6 : findExit → Bool
  | .rep6 => true
  | _ => false

def find.loop6 (p0 : Array (BitVec 32)) (p1 : BitVec 32) (i4 : BitVec 64) : Zig.M findLocals findExit := do
  let i7 ← pure ((← get).local2)
  match ← ((do
    let i9 ← pure (i7)
    let i10 ← pure (i4)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      let i13 ← Zig.call (Zig.index p0 i7)
      match ← ((do
        let i15 ← pure (i13 == p1)
        if i15 then (do
          let i17 ← pure (some i7)
          pure (.ret i17))
        else (do
          pure .br14)) : Zig.M findLocals findExit) with
      | .br14 => (do
        pure .br8)
      | e => pure e)
    else (do
      pure .br5)) : Zig.M findLocals findExit) with
  | .br8 => (do
    let i22 ← Zig.add false i7 (1 : BitVec 64) (safe := false)
    let _i23 ← modify (fun s => { s with local2 := i22 })
    pure .rep6)
  | e => pure e

def find (p0 : Array (BitVec 32)) (p1 : BitVec 32) : Zig.Result (Option (BitVec 64)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    let i4 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (find.loop6 p0 p1 i4) find.again6) : Zig.M findLocals findExit) with
    | .br5 => (do
      pure (.ret none))
    | e => pure e) : Zig.M findLocals findExit).run' (default : findLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] find.loop6 find

structure findOrLocals where
  deriving Inhabited

inductive findOrExit where
  | ret (v : BitVec 64)
  | br2 (v : BitVec 64)

def findOr (p0 : Array (BitVec 32)) (p1 : BitVec 32) : Zig.Result (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.call (find p0 p1)
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        pure (.br2 i6))
      else (do
        let i8 ← pure (Zig.len p0)
        pure (.br2 i8))) : Zig.M findOrLocals findOrExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M findOrLocals findOrExit).run' (default : findOrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] findOr

structure firstIndexPlusOneLocals where
  deriving Inhabited

inductive firstIndexPlusOneExit where
  | ret (v : BitVec 64)
  | br4

def firstIndexPlusOne (p0 : Array (BitVec 32)) (p1 : BitVec 32) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.call (find p0 p1)
    let i3 ← pure ((i2).isSome)
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site firstIndexPlusOneLocals 7 .panic))) : Zig.M firstIndexPlusOneLocals firstIndexPlusOneExit) with
    | .br4 => (do
      let i9 ← Zig.optPayload i2
      let i10 ← Zig.add false i9 (1 : BitVec 64)
      pure (.ret i10))
    | e => pure e) : Zig.M firstIndexPlusOneLocals firstIndexPlusOneExit).run' (default : firstIndexPlusOneLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] firstIndexPlusOne

end Options.Gen.V0_14_1.H_6c696e7578