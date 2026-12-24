-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace LibmClient.V0_14_1.Hann

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- What computes this profile's transcendental calls (premise MTH-02). -/
def libmImpl : Zig.LibmImpl := { key := "[\"0.14.1\",\"x86_64-linux.4.19...6.13.4-musl\",\"musl\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]", folds := true }

structure hann__anon_8bffd0ba8459Locals where
  deriving Inhabited

inductive hann__anon_8bffd0ba8459Exit where
  | ret (v : Zig.F32)

def hann__anon_8bffd0ba8459 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.ofInt .f32 false p0)
    let i3 ← pure (Zig.Float.ofInt .f32 false p1)
    let i4 ← pure (Zig.Float.div i2 i3)
    let i5 ← pure (Zig.Float.mul (Zig.Float.ofBits (1086918619 : BitVec 32) : Zig.F32) i4)
    let i6 ← Zig.callM (Zig.Float.libmCall libmImpl .cos i5)
    let i7 ← pure (Zig.Float.sub (Zig.Float.ofBits (1065353216 : BitVec 32) : Zig.F32) i6)
    let i8 ← pure (Zig.Float.mul (Zig.Float.ofBits (1056964608 : BitVec 32) : Zig.F32) i7)
    pure (.ret i8)) : Zig.MM hann__anon_8bffd0ba8459Locals hann__anon_8bffd0ba8459Exit).run' (default : hann__anon_8bffd0ba8459Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] hann__anon_8bffd0ba8459

structure hann32Locals where
  deriving Inhabited

inductive hann32Exit where
  | ret (v : Zig.F32)

def hann32 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    let i2 ← Zig.callM (hann__anon_8bffd0ba8459 p0 p1)
    pure (.ret i2)) : Zig.MM hann32Locals hann32Exit).run' (default : hann32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] hann32

structure hann__anon_c1f6620b764dLocals where
  deriving Inhabited

inductive hann__anon_c1f6620b764dExit where
  | ret (v : Zig.F64)

def hann__anon_c1f6620b764d (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.ofInt .f64 false p0)
    let i3 ← pure (Zig.Float.ofInt .f64 false p1)
    let i4 ← pure (Zig.Float.div i2 i3)
    let i5 ← pure (Zig.Float.mul (Zig.Float.ofBits (4618760256179416344 : BitVec 64) : Zig.F64) i4)
    let i6 ← Zig.callM (Zig.Float.libmCall libmImpl .cos i5)
    let i7 ← pure (Zig.Float.sub (Zig.Float.ofBits (4607182418800017408 : BitVec 64) : Zig.F64) i6)
    let i8 ← pure (Zig.Float.mul (Zig.Float.ofBits (4602678819172646912 : BitVec 64) : Zig.F64) i7)
    pure (.ret i8)) : Zig.MM hann__anon_c1f6620b764dLocals hann__anon_c1f6620b764dExit).run' (default : hann__anon_c1f6620b764dLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] hann__anon_c1f6620b764d

structure hann64Locals where
  deriving Inhabited

inductive hann64Exit where
  | ret (v : Zig.F64)

def hann64 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    let i2 ← Zig.callM (hann__anon_c1f6620b764d p0 p1)
    pure (.ret i2)) : Zig.MM hann64Locals hann64Exit).run' (default : hann64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] hann64

end LibmClient.V0_14_1.Hann