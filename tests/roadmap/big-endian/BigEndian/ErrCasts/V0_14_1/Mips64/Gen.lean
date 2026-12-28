-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"muslabi64","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"mips64r2","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["fp64","gp64","mips1","mips2","mips3","mips32","mips32r2","mips3_32","mips3_32r2","mips4","mips4_32","mips4_32r2","mips5","mips5_32r2","mips64","mips64r2"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"mips64-linux.4.19...6.13.4-muslabi64","zig_version":"0.14.1"}}
import ZigLean


namespace BigEndian.ErrCasts.V0_14_1.Mips64

open scoped Zig.BigEndian

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["A", "B"]

structure firstIsHighLocals where
  deriving Inhabited

inductive firstIsHighExit where
  | ret (v : Bool)
  | br8 (v : Bool)

def firstIsHigh (p0 : Vector (Zig.ErrName) 2) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Zig.ErrName) 2) := Zig.Enc.vectorWith 2 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (o := .big)); Zig.reprCast (BitVec 32) (p0 : Vector (Zig.ErrName) 2))
    let i2 ← pure (Zig.shr false i1 (16 : BitVec 5))
    let i3 ← Zig.call (Zig.vindex p0 (0 : BitVec 64))
    let i4 ← pure (i3)
    let i5 ← Zig.call (Zig.intFromErrorIn 16 errorTable i4)
    let i6 ← Zig.intCast false false 32 i5 (safe := false)
    let i7 ← pure (i2 == i6)
    match ← ((do
      if i7 then (do
        let i10 ← pure (i1 &&& (65535 : BitVec 32))
        let i11 ← Zig.call (Zig.vindex p0 (1 : BitVec 64))
        let i12 ← pure (i11)
        let i13 ← Zig.call (Zig.intFromErrorIn 16 errorTable i12)
        let i14 ← Zig.intCast false false 32 i13 (safe := false)
        let i15 ← pure (i10 == i14)
        pure (.br8 i15))
      else (do
        pure (.br8 false))) : Zig.M firstIsHighLocals firstIsHighExit) with
    | .br8 v8 => (do
      pure (.ret v8))
    | e => pure e) : Zig.M firstIsHighLocals firstIsHighExit).run' (default : firstIsHighLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] firstIsHigh

structure highIsFirstLocals where
  deriving Inhabited

inductive highIsFirstExit where
  | ret (v : Bool)

def highIsFirst (p0 : Zig.ErrName) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.call (Zig.intFromErrorIn 16 errorTable i1)
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    let i4 ← pure (Zig.shl i3 (16 : BitVec 5))
    let i5 ← pure (i4 ||| (1 : BitVec 32))
    let i6 ← (letI : Zig.Enc (Vector (Zig.ErrName) 2) := Zig.Enc.vectorWith 2 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (o := .big)); Zig.reprCast (Vector (Zig.ErrName) 2) (i5 : BitVec 32))
    let i7 ← Zig.call (Zig.vindex i6 (0 : BitVec 64))
    let i8 ← pure (i7 == p0)
    pure (.ret i8)) : Zig.M highIsFirstLocals highIsFirstExit).run' (default : highIsFirstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] highIsFirst

structure highNullLocals where
  deriving Inhabited

inductive highNullExit where
  | ret (v : Bool)

def highNull (p0 : Zig.ErrName) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.call (Zig.intFromErrorIn 16 errorTable i1)
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    let i4 ← (letI : Zig.Enc (Vector (Option (Zig.ErrName)) 2) := Zig.Enc.vectorWith 2 (Zig.optionalErrorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (o := .big)); Zig.reprCast (Vector (Option (Zig.ErrName)) 2) (i3 : BitVec 32))
    let i5 ← Zig.call (Zig.vindex i4 (0 : BitVec 64))
    let i6 ← pure ((i5).isNone)
    pure (.ret i6)) : Zig.M highNullLocals highNullExit).run' (default : highNullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] highNull

structure unionHighLocals where
  deriving Inhabited

inductive unionHighExit where
  | ret (v : BitVec 16)

def unionHigh (p0 : BitVec 16) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← pure ((.ok p0) : Except Zig.ErrName (BitVec 16))
    let i2 ← pure (#v[i1] : Vector (Except Zig.ErrName (BitVec 16)) 1)
    let i3 ← (letI : Zig.Enc (Vector (Except Zig.ErrName (BitVec 16)) 1) := Zig.Enc.vectorWith 1 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (o := .big) ((inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (BitVec 32) (i2 : Vector (Except Zig.ErrName (BitVec 16)) 1))
    let i4 ← pure (Zig.shr false i3 (16 : BitVec 5))
    let i5 ← pure (Zig.trunc 16 i4)
    pure (.ret i5)) : Zig.M unionHighLocals unionHighExit).run' (default : unionHighLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionHigh

end BigEndian.ErrCasts.V0_14_1.Mips64