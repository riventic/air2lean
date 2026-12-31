-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace Partial

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

structure crossedLocals where
  a : BitVec 32
  b : BitVec 32
  local6 : BitVec 64
  deriving Inhabited

inductive crossedExit where
  | ret (v : BitVec 32)
  | br14
  | br11
  | rep12

def crossed.again12 : crossedExit → Bool
  | .rep12 => true
  | _ => false

def crossed.loop12 (i9 : Zig.Slice) (i10 : BitVec 64) : Zig.MM crossedLocals crossedExit := do
  Zig.callM Zig.tick
  let i13 ← pure ((← get).local6)
  match ← ((do
    let i15 ← pure (i13)
    let i16 ← pure (i10)
    let i17 ← pure (Zig.lt false i15 i16)
    if i17 then (do
      let i19 ← Zig.callM (Zig.checkIndex i9.len i13 >>= fun _ => Zig.load (BitVec 32) 4 (i9.ptr.elem 4 i13))
      let i20 ← pure ((← get).a)
      let i21 ← pure ((← get).b)
      let i22 ← Zig.mul false i21 i19
      let _i23 ← modify (fun s => { s with a := i22 })
      let i24 ← pure (Zig.mulWrap i20 (3 : BitVec 32))
      let _i25 ← modify (fun s => { s with b := i24 })
      pure .br14)
    else (do
      pure .br11)) : Zig.MM crossedLocals crossedExit) with
  | .br14 => (do
    let i28 ← Zig.add false i13 (1 : BitVec 64) (safe := false)
    let _i29 ← modify (fun s => { s with local6 := i28 })
    pure .rep12)
  | e => pure e

def crossed (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with b := (1 : BitVec 32) })
    let _i7 ← modify (fun s => { s with local6 := (0 : BitVec 64) })
    let i8 ← pure p0
    let i9 ← pure (⟨i8, p1⟩ : Zig.Slice)
    let i10 ← pure i9.len
    match ← ((do
      Zig.loop (crossed.loop12 i9 i10) crossed.again12) : Zig.MM crossedLocals crossedExit) with
    | .br11 => (do
      let i31 ← pure ((← get).a)
      let i32 ← pure ((← get).b)
      let i33 ← pure (i31 ^^^ i32)
      pure (.ret i33))
    | e => pure e) : Zig.MM crossedLocals crossedExit).run' (default : crossedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] crossed.loop12 crossed

structure dotLocals where
  s : Zig.FExpr .f32
  local5 : BitVec 64
  deriving Inhabited

inductive dotExit where
  | ret (v : Zig.F32)
  | br14
  | br22
  | br19
  | rep20

def dot.again20 : dotExit → Bool
  | .rep20 => true
  | _ => false

def dot.loop20 (i8 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) : Zig.MM dotLocals dotExit := do
  Zig.callM Zig.tick
  let i21 ← pure ((← get).local5)
  match ← ((do
    let i23 ← pure (i21)
    let i24 ← pure (i11)
    let i25 ← pure (Zig.lt false i23 i24)
    if i25 then (do
      let i27 ← Zig.callM (Zig.checkIndex i8.len i21 >>= fun _ => Zig.load (Zig.F32) 4 (i8.ptr.elem 4 i21))
      let i28 ← Zig.callM (Zig.checkIndex i10.len i21 >>= fun _ => Zig.load (Zig.F32) 4 (i10.ptr.elem 4 i21))
      let i29 ← pure ((← get).s)
      let i54 ← pure (Zig.FExpr.leaf i27)
      let i55 ← pure (Zig.FExpr.leaf i28)
      let i30 ← Zig.Float.fastMul i54 i55
      let i31 ← Zig.Float.fastAdd i29 i30
      let _i32 ← modify (fun s => { s with s := i31 })
      pure .br22)
    else (do
      pure .br19)) : Zig.MM dotLocals dotExit) with
  | .br22 => (do
    let i35 ← Zig.add false i21 (1 : BitVec 64) (safe := false)
    let _i36 ← modify (fun s => { s with local5 := i35 })
    pure .rep20)
  | e => pure e

def dot (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    let i53 ← pure (Zig.FExpr.leaf (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32))
    let _i4 ← modify (fun s => { s with s := i53 })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure p0
    let i8 ← pure (⟨i7, p2⟩ : Zig.Slice)
    let i9 ← pure p1
    let i10 ← pure (⟨i9, p2⟩ : Zig.Slice)
    let i11 ← pure i8.len
    let i12 ← pure i10.len
    let i13 ← pure (i11 == i12)
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site dotLocals 17 .panic))) : Zig.MM dotLocals dotExit) with
    | .br14 => (do
      match ← ((do
        Zig.loop (dot.loop20 i8 i10 i11) dot.again20) : Zig.MM dotLocals dotExit) with
      | .br19 => (do
        let i38 ← pure ((← get).s)
        let i56 ← Zig.callM (Zig.Float.fastObserve i38)
        pure (.ret i56))
      | e => pure e)
    | e => pure e) : Zig.MM dotLocals dotExit).run' (default : dotLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] dot.loop20 dot

structure eitherLocals where
  p : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive eitherExit where
  | ret (v : BitVec 32)
  | br18
  | br12
  | br9
  | rep10

def either.again10 : eitherExit → Bool
  | .rep10 => true
  | _ => false

def either.loop10 (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM eitherLocals eitherExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local4)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (BitVec 32) 4 (i7.ptr.elem 4 i11))
      match ← ((do
        let i19 ← pure (i17 == (0 : BitVec 32))
        if i19 then (do
          let i21 ← pure ((← get).p)
          let i22 ← pure (i21 ^^^ (1 : BitVec 32))
          let _i23 ← modify (fun s => { s with p := i22 })
          pure .br18)
        else (do
          let i25 ← pure ((← get).p)
          let i26 ← Zig.mul false i25 i17
          let _i27 ← modify (fun s => { s with p := i26 })
          pure .br18)) : Zig.MM eitherLocals eitherExit) with
      | .br18 => (do
        pure .br12)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM eitherLocals eitherExit) with
  | .br12 => (do
    let i31 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local4 := i31 })
    pure .rep10)
  | e => pure e

def either (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← pure (⟨i6, p1⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (either.loop10 i7 i8) either.again10) : Zig.MM eitherLocals eitherExit) with
    | .br9 => (do
      let i34 ← pure ((← get).p)
      pure (.ret i34))
    | e => pure e) : Zig.MM eitherLocals eitherExit).run' (default : eitherLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] either.loop10 either

structure frontLocals where
  p : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive frontExit where
  | ret (v : BitVec 32)
  | br20
  | br33
  | br41
  | br10
  | br8
  | rep9

def front.again9 : frontExit → Bool
  | .rep9 => true
  | _ => false

def front.loop9  : Zig.MM frontLocals frontExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).next)
    let i12 ← pure i11.len
    let i13 ← pure (i12)
    let i14 ← pure (i13 != (0 : BitVec 64))
    if i14 then (do
      let i16 ← pure ((← get).p)
      let i17 ← pure ((← get).next)
      let i18 ← pure i17.len
      let i19 ← pure (Zig.lt false (0 : BitVec 64) i18)
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site frontLocals 23 .outOfBounds))) : Zig.MM frontLocals frontExit) with
      | .br20 => (do
        let i25 ← Zig.callM (Zig.checkIndex i17.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 32) 4 (i17.ptr.elem 4 (0 : BitVec 64)))
        let i26 ← Zig.mul false i16 i25
        let _i27 ← modify (fun s => { s with p := i26 })
        let i28 ← pure ((← get).next)
        let i29 ← pure i28.ptr
        let i30 ← Zig.callM (Zig.ptrProject i29 (·.elem 4 (1 : BitVec 64)))
        let i31 ← pure i28.len
        let i32 ← pure (Zig.le false (1 : BitVec 64) i31)
        match ← ((do
          if i32 then (do
            pure .br33)
          else (do
            throw (.site frontLocals 36 .outOfBounds))) : Zig.MM frontLocals frontExit) with
        | .br33 => (do
          let i38 ← Zig.sub false i31 (1 : BitVec 64) (safe := false)
          let i39 ← pure i28.len
          let i40 ← pure (Zig.le false i31 i39)
          match ← ((do
            if i40 then (do
              pure .br41)
            else (do
              throw (.site frontLocals 44 .outOfBounds))) : Zig.MM frontLocals frontExit) with
          | .br41 => (do
            let i46 ← Zig.callM (Zig.checkSliceEnd i28.len (1 : BitVec 64) i38 0 >>= fun _ => pure (⟨i30, i38⟩ : Zig.Slice))
            let _i47 ← modify (fun s => { s with next := i46 })
            pure .br10)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM frontLocals frontExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def front (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let i5 ← pure p0
    let i6 ← pure (⟨i5, p1⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with next := i6 })
    match ← ((do
      Zig.loop (front.loop9 ) front.again9) : Zig.MM frontLocals frontExit) with
    | .br8 => (do
      let i51 ← pure ((← get).p)
      pure (.ret i51))
    | e => pure e) : Zig.MM frontLocals frontExit).run' (default : frontLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] front.loop9 front

structure hornerLocals where
  s : Zig.FExpr .f64
  local5 : BitVec 64
  deriving Inhabited

inductive hornerExit where
  | ret (v : Zig.F64)
  | br13
  | br10
  | rep11

def horner.again11 : hornerExit → Bool
  | .rep11 => true
  | _ => false

def horner.loop11 (p2 : Zig.F64) (i8 : Zig.Slice) (i9 : BitVec 64) : Zig.MM hornerLocals hornerExit := do
  Zig.callM Zig.tick
  let i12 ← pure ((← get).local5)
  match ← ((do
    let i14 ← pure (i12)
    let i15 ← pure (i9)
    let i16 ← pure (Zig.lt false i14 i15)
    if i16 then (do
      let i18 ← Zig.callM (Zig.checkIndex i8.len i12 >>= fun _ => Zig.load (Zig.F64) 8 (i8.ptr.elem 8 i12))
      let i19 ← pure ((← get).s)
      let i42 ← pure (Zig.FExpr.leaf p2)
      let i20 ← Zig.Float.fastMul i19 i42
      let i43 ← pure (Zig.FExpr.leaf i18)
      let i21 ← Zig.Float.fastSub i20 i43
      let _i22 ← modify (fun s => { s with s := i21 })
      pure .br13)
    else (do
      pure .br10)) : Zig.MM hornerLocals hornerExit) with
  | .br13 => (do
    let i25 ← Zig.add false i12 (1 : BitVec 64) (safe := false)
    let _i26 ← modify (fun s => { s with local5 := i25 })
    pure .rep11)
  | e => pure e

def horner (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.F64) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    let i41 ← pure (Zig.FExpr.leaf (Zig.Float.ofBits (0 : BitVec 64) : Zig.F64))
    let _i4 ← modify (fun s => { s with s := i41 })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure p0
    let i8 ← pure (⟨i7, p1⟩ : Zig.Slice)
    let i9 ← pure i8.len
    match ← ((do
      Zig.loop (horner.loop11 p2 i8 i9) horner.again11) : Zig.MM hornerLocals hornerExit) with
    | .br10 => (do
      let i28 ← pure ((← get).s)
      let i44 ← Zig.callM (Zig.Float.fastObserve i28)
      pure (.ret i44))
    | e => pure e) : Zig.MM hornerLocals hornerExit).run' (default : hornerLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] horner.loop11 horner

structure powersLocals where
  h : BitVec 32
  local5 : BitVec 64
  deriving Inhabited

inductive powersExit where
  | ret (v : BitVec 32)
  | br13
  | br10
  | rep11

def powers.again11 : powersExit → Bool
  | .rep11 => true
  | _ => false

def powers.loop11 (p0 : Zig.Ptr) (i8 : Zig.Slice) (i9 : BitVec 64) : Zig.MM powersLocals powersExit := do
  Zig.callM Zig.tick
  let i12 ← pure ((← get).local5)
  match ← ((do
    let i14 ← pure (i12)
    let i15 ← pure (i9)
    let i16 ← pure (Zig.lt false i14 i15)
    if i16 then (do
      let i18 ← Zig.callM (Zig.checkIndex i8.len i12 >>= fun _ => Zig.load (BitVec 16) 2 (i8.ptr.elem 2 i12))
      let i19 ← Zig.load (BitVec 64) 8 p0
      let i20 ← Zig.mul false i19 (10 : BitVec 64)
      let _i21 ← Zig.store (α := BitVec 64) 8 p0 i20
      let i22 ← pure ((← get).h)
      let i23 ← Zig.intCast false false 32 i18 (safe := false)
      let i24 ← pure (i22 ^^^ i23)
      let i25 ← pure (Zig.mulWrap i24 (31 : BitVec 32))
      let _i26 ← modify (fun s => { s with h := i25 })
      pure .br13)
    else (do
      pure .br10)) : Zig.MM powersLocals powersExit) with
  | .br13 => (do
    let i29 ← Zig.add false i12 (1 : BitVec 64) (safe := false)
    let _i30 ← modify (fun s => { s with local5 := i29 })
    pure .rep11)
  | e => pure e

def powers (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with h := (7 : BitVec 32) })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure p1
    let i8 ← pure (⟨i7, p2⟩ : Zig.Slice)
    let i9 ← pure i8.len
    match ← ((do
      Zig.loop (powers.loop11 p0 i8 i9) powers.again11) : Zig.MM powersLocals powersExit) with
    | .br10 => (do
      let i32 ← pure ((← get).h)
      pure (.ret i32))
    | e => pure e) : Zig.MM powersLocals powersExit).run' (default : powersLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] powers.loop11 powers

structure productLocals where
  p : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive productExit where
  | ret (v : BitVec 32)
  | br12
  | br9
  | rep10

def product.again10 : productExit → Bool
  | .rep10 => true
  | _ => false

def product.loop10 (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM productLocals productExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local4)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (BitVec 32) 4 (i7.ptr.elem 4 i11))
      let i18 ← pure ((← get).p)
      let i19 ← Zig.mul false i18 i17
      let _i20 ← modify (fun s => { s with p := i19 })
      pure .br12)
    else (do
      pure .br9)) : Zig.MM productLocals productExit) with
  | .br12 => (do
    let i23 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i24 ← modify (fun s => { s with local4 := i23 })
    pure .rep10)
  | e => pure e

def product (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← pure (⟨i6, p1⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (product.loop10 i7 i8) product.again10) : Zig.MM productLocals productExit) with
    | .br9 => (do
      let i26 ← pure ((← get).p)
      pure (.ret i26))
    | e => pure e) : Zig.MM productLocals productExit).run' (default : productLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] product.loop10 product

structure quotientsLocals where
  q : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive quotientsExit where
  | ret (v : BitVec 32)
  | br20
  | br12
  | br9
  | rep10

def quotients.again10 : quotientsExit → Bool
  | .rep10 => true
  | _ => false

def quotients.loop10 (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM quotientsLocals quotientsExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local4)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (BitVec 32) 4 (i7.ptr.elem 4 i11))
      let i18 ← pure ((← get).q)
      let i19 ← pure (i17 != (0 : BitVec 32))
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site quotientsLocals 23 .divByZero))) : Zig.MM quotientsLocals quotientsExit) with
      | .br20 => (do
        let i25 ← Zig.divTrunc false i18 i17
        let i26 ← pure (Zig.mulWrap i25 (3 : BitVec 32))
        let _i27 ← modify (fun s => { s with q := i26 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM quotientsLocals quotientsExit) with
  | .br12 => (do
    let i30 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i31 ← modify (fun s => { s with local4 := i30 })
    pure .rep10)
  | e => pure e

def quotients (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with q := (4294967295 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← pure (⟨i6, p1⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (quotients.loop10 i7 i8) quotients.again10) : Zig.MM quotientsLocals quotientsExit) with
    | .br9 => (do
      let i33 ← pure ((← get).q)
      pure (.ret i33))
    | e => pure e) : Zig.MM quotientsLocals quotientsExit).run' (default : quotientsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] quotients.loop10 quotients

structure untilLocals where
  p : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive untilExit where
  | ret (v : BitVec 32)
  | br9
  | br18
  | br12
  | rep10

def «until».again10 : untilExit → Bool
  | .rep10 => true
  | _ => false

def «until».loop10 (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM untilLocals untilExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local4)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (BitVec 32) 4 (i7.ptr.elem 4 i11))
      match ← ((do
        let i19 ← pure (i17 == (0 : BitVec 32))
        if i19 then (do
          pure .br9)
        else (do
          pure .br18)) : Zig.MM untilLocals untilExit) with
      | .br18 => (do
        let i23 ← pure ((← get).p)
        let i24 ← Zig.mul false i23 i17
        let _i25 ← modify (fun s => { s with p := i24 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM untilLocals untilExit) with
  | .br12 => (do
    let i28 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i29 ← modify (fun s => { s with local4 := i28 })
    pure .rep10)
  | e => pure e

def «until» (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← pure (⟨i6, p1⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop («until».loop10 i7 i8) «until».again10) : Zig.MM untilLocals untilExit) with
    | .br9 => (do
      let i31 ← pure ((← get).p)
      pure (.ret i31))
    | e => pure e) : Zig.MM untilLocals untilExit).run' (default : untilLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] «until».loop10 «until»

end Partial