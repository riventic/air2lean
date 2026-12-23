-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace FloatBits

structure Bits_f128_u128_floatLessLocals where
  deriving Inhabited

inductive Bits_f128_u128_floatLessExit where
  | ret (v : Bool)

def Bits_f128_u128_floatLess (p0 : BitVec 128) (p1 : BitVec 128) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F128)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F128)
    let i4 ← pure (Zig.Float.lt i2 i3)
    pure (.ret i4)) : Zig.M Bits_f128_u128_floatLessLocals Bits_f128_u128_floatLessExit).run' (default : Bits_f128_u128_floatLessLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f128_u128_floatLess

structure Bits_f128_u128_floatOpsLocals where
  deriving Inhabited

inductive Bits_f128_u128_floatOpsExit where
  | ret (v : Zig.F128)

def Bits_f128_u128_floatOps (p0 : BitVec 128) (p1 : BitVec 128) : Zig.Result (Zig.F128) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F128)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F128)
    let i4 ← pure (Zig.Float.add i2 i3)
    let i5 ← pure (Zig.Float.mul i4 i2)
    let i6 ← pure (Zig.Float.sub i2 i3)
    let i7 ← pure (Zig.Float.div i3 i6)
    let i8 ← pure (Zig.Float.sub i5 i7)
    pure (.ret i8)) : Zig.M Bits_f128_u128_floatOpsLocals Bits_f128_u128_floatOpsExit).run' (default : Bits_f128_u128_floatOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f128_u128_floatOps

structure Bits_f128_u128_intOpsLocals where
  r : BitVec 128
  deriving Inhabited

inductive Bits_f128_u128_intOpsExit where
  | ret (v : BitVec 128)

def Bits_f128_u128_intOps (p0 : BitVec 128) (p1 : Zig.F128) : Zig.Result (BitVec 128) := do
  let e ← ((do
    let i2 ← Zig.Float.toBits? p1
    let i4 ← pure (p0 ^^^ i2)
    let _i5 ← modify (fun s => { s with r := i4 })
    let i6 ← pure ((← get).r)
    let i7 ← pure (Zig.shr false p0 (1 : BitVec 7))
    let i8 ← pure (i2 &&& i7)
    let i9 ← pure (Zig.addWrap i6 i8)
    let _i10 ← modify (fun s => { s with r := i9 })
    let i11 ← pure ((← get).r)
    let i12 ← pure (Zig.shl p0 (3 : BitVec 7))
    let i13 ← pure (i12 ||| i2)
    let i14 ← pure (i11 ^^^ i13)
    let _i15 ← modify (fun s => { s with r := i14 })
    let i16 ← pure ((← get).r)
    let i17 ← pure (Zig.shr false i2 (5 : BitVec 7))
    let i18 ← pure (Zig.shl i2 (7 : BitVec 7))
    let i19 ← pure (i17 ^^^ i18)
    let i20 ← pure (Zig.addWrap i16 i19)
    let _i21 ← modify (fun s => { s with r := i20 })
    let i22 ← pure ((← get).r)
    let i23 ← pure (Zig.lt false i2 p0)
    let i24 ← pure (if i23 then 1 else 0 : BitVec 1)
    let i25 ← Zig.intCast false false 128 i24 (safe := false)
    let i26 ← pure (i2 == p0)
    let i27 ← pure (if i26 then 1 else 0 : BitVec 1)
    let i28 ← Zig.intCast false false 128 i27 (safe := false)
    let i29 ← pure (Zig.shl i28 (1 : BitVec 7))
    let i30 ← pure (i25 ||| i29)
    let i31 ← pure (Zig.ge false p0 i2)
    let i32 ← pure (if i31 then 1 else 0 : BitVec 1)
    let i33 ← Zig.intCast false false 128 i32 (safe := false)
    let i34 ← pure (Zig.shl i33 (2 : BitVec 7))
    let i35 ← pure (i30 ||| i34)
    let i36 ← pure (i22 ^^^ i35)
    let _i37 ← modify (fun s => { s with r := i36 })
    let i38 ← pure ((← get).r)
    pure (.ret i38)) : Zig.M Bits_f128_u128_intOpsLocals Bits_f128_u128_intOpsExit).run' (default : Bits_f128_u128_intOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f128_u128_intOps

structure Bits_f16_u16_floatLessLocals where
  deriving Inhabited

inductive Bits_f16_u16_floatLessExit where
  | ret (v : Bool)

def Bits_f16_u16_floatLess (p0 : BitVec 16) (p1 : BitVec 16) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F16)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F16)
    let i4 ← pure (Zig.Float.lt i2 i3)
    pure (.ret i4)) : Zig.M Bits_f16_u16_floatLessLocals Bits_f16_u16_floatLessExit).run' (default : Bits_f16_u16_floatLessLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f16_u16_floatLess

structure Bits_f16_u16_floatOpsLocals where
  deriving Inhabited

inductive Bits_f16_u16_floatOpsExit where
  | ret (v : Zig.F16)

def Bits_f16_u16_floatOps (p0 : BitVec 16) (p1 : BitVec 16) : Zig.Result (Zig.F16) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F16)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F16)
    let i4 ← pure (Zig.Float.add i2 i3)
    let i5 ← pure (Zig.Float.mul i4 i2)
    let i6 ← pure (Zig.Float.sub i2 i3)
    let i7 ← pure (Zig.Float.div i3 i6)
    let i8 ← pure (Zig.Float.sub i5 i7)
    pure (.ret i8)) : Zig.M Bits_f16_u16_floatOpsLocals Bits_f16_u16_floatOpsExit).run' (default : Bits_f16_u16_floatOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f16_u16_floatOps

structure Bits_f16_u16_intOpsLocals where
  r : BitVec 16
  deriving Inhabited

inductive Bits_f16_u16_intOpsExit where
  | ret (v : BitVec 16)

def Bits_f16_u16_intOps (p0 : BitVec 16) (p1 : Zig.F16) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i2 ← Zig.Float.toBits? p1
    let i4 ← pure (p0 ^^^ i2)
    let _i5 ← modify (fun s => { s with r := i4 })
    let i6 ← pure ((← get).r)
    let i7 ← pure (Zig.shr false p0 (1 : BitVec 4))
    let i8 ← pure (i2 &&& i7)
    let i9 ← pure (Zig.addWrap i6 i8)
    let _i10 ← modify (fun s => { s with r := i9 })
    let i11 ← pure ((← get).r)
    let i12 ← pure (Zig.shl p0 (3 : BitVec 4))
    let i13 ← pure (i12 ||| i2)
    let i14 ← pure (i11 ^^^ i13)
    let _i15 ← modify (fun s => { s with r := i14 })
    let i16 ← pure ((← get).r)
    let i17 ← pure (Zig.shr false i2 (5 : BitVec 4))
    let i18 ← pure (Zig.shl i2 (7 : BitVec 4))
    let i19 ← pure (i17 ^^^ i18)
    let i20 ← pure (Zig.addWrap i16 i19)
    let _i21 ← modify (fun s => { s with r := i20 })
    let i22 ← pure ((← get).r)
    let i23 ← pure (Zig.lt false i2 p0)
    let i24 ← pure (if i23 then 1 else 0 : BitVec 1)
    let i25 ← Zig.intCast false false 16 i24 (safe := false)
    let i26 ← pure (i2 == p0)
    let i27 ← pure (if i26 then 1 else 0 : BitVec 1)
    let i28 ← Zig.intCast false false 16 i27 (safe := false)
    let i29 ← pure (Zig.shl i28 (1 : BitVec 4))
    let i30 ← pure (i25 ||| i29)
    let i31 ← pure (Zig.ge false p0 i2)
    let i32 ← pure (if i31 then 1 else 0 : BitVec 1)
    let i33 ← Zig.intCast false false 16 i32 (safe := false)
    let i34 ← pure (Zig.shl i33 (2 : BitVec 4))
    let i35 ← pure (i30 ||| i34)
    let i36 ← pure (i22 ^^^ i35)
    let _i37 ← modify (fun s => { s with r := i36 })
    let i38 ← pure ((← get).r)
    pure (.ret i38)) : Zig.M Bits_f16_u16_intOpsLocals Bits_f16_u16_intOpsExit).run' (default : Bits_f16_u16_intOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f16_u16_intOps

structure Bits_f32_u32_floatLessLocals where
  deriving Inhabited

inductive Bits_f32_u32_floatLessExit where
  | ret (v : Bool)

def Bits_f32_u32_floatLess (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F32)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F32)
    let i4 ← pure (Zig.Float.lt i2 i3)
    pure (.ret i4)) : Zig.M Bits_f32_u32_floatLessLocals Bits_f32_u32_floatLessExit).run' (default : Bits_f32_u32_floatLessLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f32_u32_floatLess

structure Bits_f32_u32_floatOpsLocals where
  deriving Inhabited

inductive Bits_f32_u32_floatOpsExit where
  | ret (v : Zig.F32)

def Bits_f32_u32_floatOps (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (Zig.F32) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F32)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F32)
    let i4 ← pure (Zig.Float.add i2 i3)
    let i5 ← pure (Zig.Float.mul i4 i2)
    let i6 ← pure (Zig.Float.sub i2 i3)
    let i7 ← pure (Zig.Float.div i3 i6)
    let i8 ← pure (Zig.Float.sub i5 i7)
    pure (.ret i8)) : Zig.M Bits_f32_u32_floatOpsLocals Bits_f32_u32_floatOpsExit).run' (default : Bits_f32_u32_floatOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f32_u32_floatOps

structure Bits_f32_u32_intOpsLocals where
  r : BitVec 32
  deriving Inhabited

inductive Bits_f32_u32_intOpsExit where
  | ret (v : BitVec 32)

def Bits_f32_u32_intOps (p0 : BitVec 32) (p1 : Zig.F32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.Float.toBits? p1
    let i4 ← pure (p0 ^^^ i2)
    let _i5 ← modify (fun s => { s with r := i4 })
    let i6 ← pure ((← get).r)
    let i7 ← pure (Zig.shr false p0 (1 : BitVec 5))
    let i8 ← pure (i2 &&& i7)
    let i9 ← pure (Zig.addWrap i6 i8)
    let _i10 ← modify (fun s => { s with r := i9 })
    let i11 ← pure ((← get).r)
    let i12 ← pure (Zig.shl p0 (3 : BitVec 5))
    let i13 ← pure (i12 ||| i2)
    let i14 ← pure (i11 ^^^ i13)
    let _i15 ← modify (fun s => { s with r := i14 })
    let i16 ← pure ((← get).r)
    let i17 ← pure (Zig.shr false i2 (5 : BitVec 5))
    let i18 ← pure (Zig.shl i2 (7 : BitVec 5))
    let i19 ← pure (i17 ^^^ i18)
    let i20 ← pure (Zig.addWrap i16 i19)
    let _i21 ← modify (fun s => { s with r := i20 })
    let i22 ← pure ((← get).r)
    let i23 ← pure (Zig.lt false i2 p0)
    let i24 ← pure (if i23 then 1 else 0 : BitVec 1)
    let i25 ← Zig.intCast false false 32 i24 (safe := false)
    let i26 ← pure (i2 == p0)
    let i27 ← pure (if i26 then 1 else 0 : BitVec 1)
    let i28 ← Zig.intCast false false 32 i27 (safe := false)
    let i29 ← pure (Zig.shl i28 (1 : BitVec 5))
    let i30 ← pure (i25 ||| i29)
    let i31 ← pure (Zig.ge false p0 i2)
    let i32 ← pure (if i31 then 1 else 0 : BitVec 1)
    let i33 ← Zig.intCast false false 32 i32 (safe := false)
    let i34 ← pure (Zig.shl i33 (2 : BitVec 5))
    let i35 ← pure (i30 ||| i34)
    let i36 ← pure (i22 ^^^ i35)
    let _i37 ← modify (fun s => { s with r := i36 })
    let i38 ← pure ((← get).r)
    pure (.ret i38)) : Zig.M Bits_f32_u32_intOpsLocals Bits_f32_u32_intOpsExit).run' (default : Bits_f32_u32_intOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f32_u32_intOps

structure Bits_f64_u64_floatLessLocals where
  deriving Inhabited

inductive Bits_f64_u64_floatLessExit where
  | ret (v : Bool)

def Bits_f64_u64_floatLess (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F64)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F64)
    let i4 ← pure (Zig.Float.lt i2 i3)
    pure (.ret i4)) : Zig.M Bits_f64_u64_floatLessLocals Bits_f64_u64_floatLessExit).run' (default : Bits_f64_u64_floatLessLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f64_u64_floatLess

structure Bits_f64_u64_floatOpsLocals where
  deriving Inhabited

inductive Bits_f64_u64_floatOpsExit where
  | ret (v : Zig.F64)

def Bits_f64_u64_floatOps (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F64)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F64)
    let i4 ← pure (Zig.Float.add i2 i3)
    let i5 ← pure (Zig.Float.mul i4 i2)
    let i6 ← pure (Zig.Float.sub i2 i3)
    let i7 ← pure (Zig.Float.div i3 i6)
    let i8 ← pure (Zig.Float.sub i5 i7)
    pure (.ret i8)) : Zig.M Bits_f64_u64_floatOpsLocals Bits_f64_u64_floatOpsExit).run' (default : Bits_f64_u64_floatOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f64_u64_floatOps

structure Bits_f64_u64_intOpsLocals where
  r : BitVec 64
  deriving Inhabited

inductive Bits_f64_u64_intOpsExit where
  | ret (v : BitVec 64)

def Bits_f64_u64_intOps (p0 : BitVec 64) (p1 : Zig.F64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.Float.toBits? p1
    let i4 ← pure (p0 ^^^ i2)
    let _i5 ← modify (fun s => { s with r := i4 })
    let i6 ← pure ((← get).r)
    let i7 ← pure (Zig.shr false p0 (1 : BitVec 6))
    let i8 ← pure (i2 &&& i7)
    let i9 ← pure (Zig.addWrap i6 i8)
    let _i10 ← modify (fun s => { s with r := i9 })
    let i11 ← pure ((← get).r)
    let i12 ← pure (Zig.shl p0 (3 : BitVec 6))
    let i13 ← pure (i12 ||| i2)
    let i14 ← pure (i11 ^^^ i13)
    let _i15 ← modify (fun s => { s with r := i14 })
    let i16 ← pure ((← get).r)
    let i17 ← pure (Zig.shr false i2 (5 : BitVec 6))
    let i18 ← pure (Zig.shl i2 (7 : BitVec 6))
    let i19 ← pure (i17 ^^^ i18)
    let i20 ← pure (Zig.addWrap i16 i19)
    let _i21 ← modify (fun s => { s with r := i20 })
    let i22 ← pure ((← get).r)
    let i23 ← pure (Zig.lt false i2 p0)
    let i24 ← pure (if i23 then 1 else 0 : BitVec 1)
    let i25 ← Zig.intCast false false 64 i24 (safe := false)
    let i26 ← pure (i2 == p0)
    let i27 ← pure (if i26 then 1 else 0 : BitVec 1)
    let i28 ← Zig.intCast false false 64 i27 (safe := false)
    let i29 ← pure (Zig.shl i28 (1 : BitVec 6))
    let i30 ← pure (i25 ||| i29)
    let i31 ← pure (Zig.ge false p0 i2)
    let i32 ← pure (if i31 then 1 else 0 : BitVec 1)
    let i33 ← Zig.intCast false false 64 i32 (safe := false)
    let i34 ← pure (Zig.shl i33 (2 : BitVec 6))
    let i35 ← pure (i30 ||| i34)
    let i36 ← pure (i22 ^^^ i35)
    let _i37 ← modify (fun s => { s with r := i36 })
    let i38 ← pure ((← get).r)
    pure (.ret i38)) : Zig.M Bits_f64_u64_intOpsLocals Bits_f64_u64_intOpsExit).run' (default : Bits_f64_u64_intOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f64_u64_intOps

structure Bits_f80_u80_floatLessLocals where
  deriving Inhabited

inductive Bits_f80_u80_floatLessExit where
  | ret (v : Bool)

def Bits_f80_u80_floatLess (p0 : BitVec 80) (p1 : BitVec 80) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F80)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F80)
    let i4 ← pure (Zig.Float.lt i2 i3)
    pure (.ret i4)) : Zig.M Bits_f80_u80_floatLessLocals Bits_f80_u80_floatLessExit).run' (default : Bits_f80_u80_floatLessLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f80_u80_floatLess

structure Bits_f80_u80_floatOpsLocals where
  deriving Inhabited

inductive Bits_f80_u80_floatOpsExit where
  | ret (v : Zig.F80)

def Bits_f80_u80_floatOps (p0 : BitVec 80) (p1 : BitVec 80) : Zig.Result (Zig.F80) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F80)
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F80)
    let i4 ← pure (Zig.Float.add i2 i3)
    let i5 ← pure (Zig.Float.mul i4 i2)
    let i6 ← pure (Zig.Float.sub i2 i3)
    let i7 ← pure (Zig.Float.div i3 i6)
    let i8 ← pure (Zig.Float.sub i5 i7)
    pure (.ret i8)) : Zig.M Bits_f80_u80_floatOpsLocals Bits_f80_u80_floatOpsExit).run' (default : Bits_f80_u80_floatOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_f80_u80_floatOps

structure Bits_f80_u80_intOpsLocals where
  r : BitVec 80
  deriving Inhabited

inductive Bits_f80_u80_intOpsExit where
  | ret (v : BitVec 80)
  | br9
  | br19
  | br31
  | br37
  | br59

def Bits_f80_u80_intOps (p0 : BitVec 80) (p1 : Zig.F80) : Zig.Result (BitVec 80) := do
  let e ← ((do
    let i2 ← Zig.Float.toBits? p1
    let i4 ← pure (p0 ^^^ i2)
    let _i5 ← modify (fun s => { s with r := i4 })
    let i6 ← pure ((← get).r)
    let i7 ← pure (Zig.shr false p0 (1 : BitVec 7))
    let i8 ← pure (Zig.lt false (1 : BitVec 7) (80 : BitVec 7))
    match ← ((do
      if i8 then (do
        pure .br9)
      else (do
        throw (.site Bits_f80_u80_intOpsLocals 12 .overflow))) : Zig.M Bits_f80_u80_intOpsLocals Bits_f80_u80_intOpsExit) with
    | .br9 => (do
      let i14 ← pure (i2 &&& i7)
      let i15 ← pure (Zig.addWrap i6 i14)
      let _i16 ← modify (fun s => { s with r := i15 })
      let i17 ← pure ((← get).r)
      let i18 ← pure (Zig.lt false (3 : BitVec 7) (80 : BitVec 7))
      match ← ((do
        if i18 then (do
          pure .br19)
        else (do
          throw (.site Bits_f80_u80_intOpsLocals 22 .overflow))) : Zig.M Bits_f80_u80_intOpsLocals Bits_f80_u80_intOpsExit) with
      | .br19 => (do
        let i24 ← pure (Zig.shl p0 (3 : BitVec 7))
        let i25 ← pure (i24 ||| i2)
        let i26 ← pure (i17 ^^^ i25)
        let _i27 ← modify (fun s => { s with r := i26 })
        let i28 ← pure ((← get).r)
        let i29 ← pure (Zig.shr false i2 (5 : BitVec 7))
        let i30 ← pure (Zig.lt false (5 : BitVec 7) (80 : BitVec 7))
        match ← ((do
          if i30 then (do
            pure .br31)
          else (do
            throw (.site Bits_f80_u80_intOpsLocals 34 .overflow))) : Zig.M Bits_f80_u80_intOpsLocals Bits_f80_u80_intOpsExit) with
        | .br31 => (do
          let i36 ← pure (Zig.lt false (7 : BitVec 7) (80 : BitVec 7))
          match ← ((do
            if i36 then (do
              pure .br37)
            else (do
              throw (.site Bits_f80_u80_intOpsLocals 40 .overflow))) : Zig.M Bits_f80_u80_intOpsLocals Bits_f80_u80_intOpsExit) with
          | .br37 => (do
            let i42 ← pure (Zig.shl i2 (7 : BitVec 7))
            let i43 ← pure (i29 ^^^ i42)
            let i44 ← pure (Zig.addWrap i28 i43)
            let _i45 ← modify (fun s => { s with r := i44 })
            let i46 ← pure ((← get).r)
            let i47 ← pure (Zig.lt false i2 p0)
            let i48 ← pure (if i47 then 1 else 0 : BitVec 1)
            let i49 ← Zig.intCast false false 80 i48 (safe := false)
            let i50 ← pure (i2 == p0)
            let i51 ← pure (if i50 then 1 else 0 : BitVec 1)
            let i52 ← Zig.intCast false false 80 i51 (safe := false)
            let i53 ← pure (Zig.shl i52 (1 : BitVec 7))
            let i54 ← pure (i49 ||| i53)
            let i55 ← pure (Zig.ge false p0 i2)
            let i56 ← pure (if i55 then 1 else 0 : BitVec 1)
            let i57 ← Zig.intCast false false 80 i56 (safe := false)
            let i58 ← pure (Zig.lt false (2 : BitVec 7) (80 : BitVec 7))
            match ← ((do
              if i58 then (do
                pure .br59)
              else (do
                throw (.site Bits_f80_u80_intOpsLocals 62 .overflow))) : Zig.M Bits_f80_u80_intOpsLocals Bits_f80_u80_intOpsExit) with
            | .br59 => (do
              let i64 ← pure (Zig.shl i57 (2 : BitVec 7))
              let i65 ← pure (i54 ||| i64)
              let i66 ← pure (i46 ^^^ i65)
              let _i67 ← modify (fun s => { s with r := i66 })
              let i68 ← pure ((← get).r)
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.M Bits_f80_u80_intOpsLocals Bits_f80_u80_intOpsExit).run' (default : Bits_f80_u80_intOpsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Bits_f80_u80_intOps

structure floatLessF128Locals where
  deriving Inhabited

inductive floatLessF128Exit where
  | ret (v : Bool)

def floatLessF128 (p0 : BitVec 128) (p1 : BitVec 128) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f128_u128_floatLess p0 p1)
    pure (.ret i2)) : Zig.M floatLessF128Locals floatLessF128Exit).run' (default : floatLessF128Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatLessF128

structure floatLessF16Locals where
  deriving Inhabited

inductive floatLessF16Exit where
  | ret (v : Bool)

def floatLessF16 (p0 : BitVec 16) (p1 : BitVec 16) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f16_u16_floatLess p0 p1)
    pure (.ret i2)) : Zig.M floatLessF16Locals floatLessF16Exit).run' (default : floatLessF16Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatLessF16

structure floatLessF32Locals where
  deriving Inhabited

inductive floatLessF32Exit where
  | ret (v : Bool)

def floatLessF32 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f32_u32_floatLess p0 p1)
    pure (.ret i2)) : Zig.M floatLessF32Locals floatLessF32Exit).run' (default : floatLessF32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatLessF32

structure floatLessF64Locals where
  deriving Inhabited

inductive floatLessF64Exit where
  | ret (v : Bool)

def floatLessF64 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f64_u64_floatLess p0 p1)
    pure (.ret i2)) : Zig.M floatLessF64Locals floatLessF64Exit).run' (default : floatLessF64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatLessF64

structure floatLessF80Locals where
  deriving Inhabited

inductive floatLessF80Exit where
  | ret (v : Bool)

def floatLessF80 (p0 : BitVec 80) (p1 : BitVec 80) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f80_u80_floatLess p0 p1)
    pure (.ret i2)) : Zig.M floatLessF80Locals floatLessF80Exit).run' (default : floatLessF80Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatLessF80

structure floatOpsF128Locals where
  deriving Inhabited

inductive floatOpsF128Exit where
  | ret (v : Zig.F128)

def floatOpsF128 (p0 : BitVec 128) (p1 : BitVec 128) : Zig.Result (Zig.F128) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f128_u128_floatOps p0 p1)
    pure (.ret i2)) : Zig.M floatOpsF128Locals floatOpsF128Exit).run' (default : floatOpsF128Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatOpsF128

structure floatOpsF16Locals where
  deriving Inhabited

inductive floatOpsF16Exit where
  | ret (v : Zig.F16)

def floatOpsF16 (p0 : BitVec 16) (p1 : BitVec 16) : Zig.Result (Zig.F16) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f16_u16_floatOps p0 p1)
    pure (.ret i2)) : Zig.M floatOpsF16Locals floatOpsF16Exit).run' (default : floatOpsF16Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatOpsF16

structure floatOpsF32Locals where
  deriving Inhabited

inductive floatOpsF32Exit where
  | ret (v : Zig.F32)

def floatOpsF32 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (Zig.F32) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f32_u32_floatOps p0 p1)
    pure (.ret i2)) : Zig.M floatOpsF32Locals floatOpsF32Exit).run' (default : floatOpsF32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatOpsF32

structure floatOpsF64Locals where
  deriving Inhabited

inductive floatOpsF64Exit where
  | ret (v : Zig.F64)

def floatOpsF64 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f64_u64_floatOps p0 p1)
    pure (.ret i2)) : Zig.M floatOpsF64Locals floatOpsF64Exit).run' (default : floatOpsF64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatOpsF64

structure floatOpsF80Locals where
  deriving Inhabited

inductive floatOpsF80Exit where
  | ret (v : Zig.F80)

def floatOpsF80 (p0 : BitVec 80) (p1 : BitVec 80) : Zig.Result (Zig.F80) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f80_u80_floatOps p0 p1)
    pure (.ret i2)) : Zig.M floatOpsF80Locals floatOpsF80Exit).run' (default : floatOpsF80Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatOpsF80

structure intOpsF128Locals where
  deriving Inhabited

inductive intOpsF128Exit where
  | ret (v : BitVec 128)

def intOpsF128 (p0 : BitVec 128) (p1 : Zig.F128) : Zig.Result (BitVec 128) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f128_u128_intOps p0 p1)
    pure (.ret i2)) : Zig.M intOpsF128Locals intOpsF128Exit).run' (default : intOpsF128Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intOpsF128

structure intOpsF16Locals where
  deriving Inhabited

inductive intOpsF16Exit where
  | ret (v : BitVec 16)

def intOpsF16 (p0 : BitVec 16) (p1 : Zig.F16) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f16_u16_intOps p0 p1)
    pure (.ret i2)) : Zig.M intOpsF16Locals intOpsF16Exit).run' (default : intOpsF16Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intOpsF16

structure intOpsF32Locals where
  deriving Inhabited

inductive intOpsF32Exit where
  | ret (v : BitVec 32)

def intOpsF32 (p0 : BitVec 32) (p1 : Zig.F32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f32_u32_intOps p0 p1)
    pure (.ret i2)) : Zig.M intOpsF32Locals intOpsF32Exit).run' (default : intOpsF32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intOpsF32

structure intOpsF64Locals where
  deriving Inhabited

inductive intOpsF64Exit where
  | ret (v : BitVec 64)

def intOpsF64 (p0 : BitVec 64) (p1 : Zig.F64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f64_u64_intOps p0 p1)
    pure (.ret i2)) : Zig.M intOpsF64Locals intOpsF64Exit).run' (default : intOpsF64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intOpsF64

structure intOpsF80Locals where
  deriving Inhabited

inductive intOpsF80Exit where
  | ret (v : BitVec 80)

def intOpsF80 (p0 : BitVec 80) (p1 : Zig.F80) : Zig.Result (BitVec 80) := do
  let e ← ((do
    let i2 ← Zig.call (Bits_f80_u80_intOps p0 p1)
    pure (.ret i2)) : Zig.M intOpsF80Locals intOpsF80Exit).run' (default : intOpsF80Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intOpsF80

end FloatBits