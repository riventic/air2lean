-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"lime1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["bulk_memory_opt","call_indirect_overlong","extended_const","multivalue","mutable_globals","nontrapping_fptoint","sign_ext"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":32,"schema":12,"target_triple":"wasm32-freestanding-none","zig_version":"0.16.0"}}
import ZigLean


namespace PointerWidth.CChar.V0_16_0.Wasm32

open scoped Zig.Wasm32

structure cmpFirstLocals where
  deriving Inhabited

inductive cmpFirstExit where
  | ret (v : BitVec 32)
  | br7 (v : BitVec 2)

def cmpFirst (p0 : BitVec 8) (p1 : BitVec 8) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (p0)
    let i3 ← Zig.intCast true true 32 i2 (safe := false)
    let i4 ← pure (p1)
    let i5 ← Zig.intCast true true 32 i4 (safe := false)
    let i6 ← Zig.sub true i3 i5
    match ← ((do
      let i8 ← pure (i6)
      let i9 ← pure (Zig.gt true i8 (0 : BitVec 32))
      let i10 ← pure (if i9 then 1 else 0 : BitVec 1)
      let i11 ← Zig.intCast false true 2 i10
      let i12 ← pure (i6)
      let i13 ← pure (Zig.lt true i12 (0 : BitVec 32))
      let i14 ← pure (if i13 then 1 else 0 : BitVec 1)
      let i15 ← Zig.intCast false true 2 i14
      let i16 ← Zig.sub true i11 i15
      pure (.br7 i16)) : Zig.M cmpFirstLocals cmpFirstExit) with
    | .br7 v7 => (do
      let i18 ← Zig.intCast true true 32 v7 (safe := false)
      pure (.ret i18))
    | e => pure e) : Zig.M cmpFirstLocals cmpFirstExit).run' (default : cmpFirstLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cmpFirst

structure fromByteLocals where
  deriving Inhabited

inductive fromByteExit where
  | ret (v : BitVec 32)

def fromByte (p0 : BitVec 8) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.intCast true true 32 i1 (safe := false)
    pure (.ret i2)) : Zig.M fromByteLocals fromByteExit).run' (default : fromByteLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] fromByte

structure lessLocals where
  deriving Inhabited

inductive lessExit where
  | ret (v : Bool)

def less (p0 : BitVec 8) (p1 : BitVec 8) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure (p0)
    let i3 ← pure (p1)
    let i4 ← pure (i2)
    let i5 ← pure (i3)
    let i6 ← pure (Zig.lt true i4 i5)
    pure (.ret i6)) : Zig.M lessLocals lessExit).run' (default : lessLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] less

structure rangeLocals where
  deriving Inhabited

inductive rangeExit where
  | ret (v : BitVec 32)

def range  : Zig.Result (BitVec 32) := do
  let e ← ((do
    pure (.ret (126872 : BitVec 32))) : Zig.M rangeLocals rangeExit).run' (default : rangeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] range

structure shrLocals where
  deriving Inhabited

inductive shrExit where
  | ret (v : BitVec 8)

def shr (p0 : BitVec 8) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.shr true i1 (1 : BitVec 3))
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.M shrLocals shrExit).run' (default : shrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] shr

structure succLocals where
  deriving Inhabited

inductive succExit where
  | ret (v : BitVec 8)

def succ (p0 : BitVec 8) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.add true i1 (1 : BitVec 8)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.M succLocals succExit).run' (default : succLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] succ

structure succMaxLocals where
  c : BitVec 8
  deriving Inhabited

inductive succMaxExit where
  | ret (v : BitVec 8)

def succMax  : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with c := (127 : BitVec 8) })
    let i2 ← pure ((← get).c)
    let i3 ← Zig.add true i2 (1 : BitVec 8)
    pure (.ret i3)) : Zig.M succMaxLocals succMaxExit).run' (default : succMaxLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] succMax

structure wrapSuccLocals where
  deriving Inhabited

inductive wrapSuccExit where
  | ret (v : BitVec 8)

def wrapSucc (p0 : BitVec 8) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.addWrap i1 (1 : BitVec 8))
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.M wrapSuccLocals wrapSuccExit).run' (default : wrapSuccLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wrapSucc

end PointerWidth.CChar.V0_16_0.Wasm32