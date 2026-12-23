-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"znver4","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","adx","aes","allow_light_256_bit","avx","avx2","avx512bf16","avx512bitalg","avx512bw","avx512cd","avx512dq","avx512f","avx512ifma","avx512vbmi","avx512vbmi2","avx512vl","avx512vnni","avx512vpopcntdq","bmi","bmi2","branchfusion","clflushopt","clwb","clzero","cmov","crc32","cx16","cx8","evex512","f16c","fast_15bytenop","fast_bextr","fast_dpwssd","fast_imm16","fast_lzcnt","fast_movbe","fast_scalar_fsqrt","fast_scalar_shift_masks","fast_variable_perlane_shuffle","fast_vector_fsqrt","fma","fsgsbase","fsrm","fxsr","gfni","idivq_to_divl","invpcid","lzcnt","macrofusion","mmx","movbe","mwaitx","nopl","pclmul","pku","popcnt","prfchw","rdpid","rdpru","rdrnd","rdseed","sahf","sbb_dep_breaking","sha","shstk","slow_shld","smap","smep","sse","sse2","sse3","sse4_1","sse4_2","sse4a","ssse3","vaes","vpclmulqdq","vzeroupper","wbnoinvd","x87","xsave","xsavec","xsaveopt","xsaves"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-gnu.2.28","zig_version":"0.14.1"}}
import ZigLean


namespace Recursion.Gen.V0_14_1.H_6c696e7578

structure factLocals where
  deriving Inhabited

inductive factExit where
  | ret (v : BitVec 32)
  | br1

mutual

def fact (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == (0 : BitVec 32))
      if i2 then (do
        pure (.ret (1 : BitVec 32)))
      else (do
        pure .br1)) : Zig.M factLocals factExit) with
    | .br1 => (do
      let i6 ← Zig.sub false p0 (1 : BitVec 32)
      let i7 ← Zig.call (fact i6)
      let i8 ← Zig.mul false p0 i7
      pure (.ret i8))
    | e => pure e) : Zig.M factLocals factExit).run' (default : factLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

end

attribute [zig_run] fact.eq_def

structure gcdLocals where
  deriving Inhabited

inductive gcdExit where
  | ret (v : BitVec 32)
  | br2
  | br8

mutual

def gcd (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure (p1 == (0 : BitVec 32))
      if i3 then (do
        pure (.ret p0))
      else (do
        pure .br2)) : Zig.M gcdLocals gcdExit) with
    | .br2 => (do
      let i7 ← pure (p1 != (0 : BitVec 32))
      match ← ((do
        if i7 then (do
          pure .br8)
        else (do
          throw (.site gcdLocals 11 .divByZero))) : Zig.M gcdLocals gcdExit) with
      | .br8 => (do
        let i13 ← Zig.rem false p0 p1
        let i14 ← Zig.call (gcd p1 i13)
        pure (.ret i14))
      | e => pure e)
    | e => pure e) : Zig.M gcdLocals gcdExit).run' (default : gcdLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

end

attribute [zig_run] gcd.eq_def

structure isOddLocals where
  deriving Inhabited

inductive isOddExit where
  | ret (v : Bool)
  | br1

structure isEvenLocals where
  deriving Inhabited

inductive isEvenExit where
  | ret (v : Bool)
  | br1

mutual

def isEven (p0 : BitVec 32) : Zig.Result (Bool) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == (0 : BitVec 32))
      if i2 then (do
        pure (.ret true))
      else (do
        pure .br1)) : Zig.M isEvenLocals isEvenExit) with
    | .br1 => (do
      let i6 ← Zig.sub false p0 (1 : BitVec 32)
      let i7 ← Zig.call (isOdd i6)
      pure (.ret i7))
    | e => pure e) : Zig.M isEvenLocals isEvenExit).run' (default : isEvenLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def isOdd (p0 : BitVec 32) : Zig.Result (Bool) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == (0 : BitVec 32))
      if i2 then (do
        pure (.ret false))
      else (do
        pure .br1)) : Zig.M isOddLocals isOddExit) with
    | .br1 => (do
      let i6 ← Zig.sub false p0 (1 : BitVec 32)
      let i7 ← Zig.call (isEven i6)
      pure (.ret i7))
    | e => pure e) : Zig.M isOddLocals isOddExit).run' (default : isOddLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

end

attribute [zig_run] isEven.eq_def isOdd.eq_def

end Recursion.Gen.V0_14_1.H_6c696e7578