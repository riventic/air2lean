-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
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
  | br15
  | br12
  | rep13

def crossed.again13 : crossedExit → Bool
  | .rep13 => true
  | _ => false

def crossed.loop13 (i10 : Zig.Slice) (i11 : BitVec 64) : Zig.MM crossedLocals crossedExit := do
  Zig.callM Zig.tick
  let i14 ← pure ((← get).local6)
  match ← ((do
    let i16 ← pure (i14)
    let i17 ← pure (i11)
    let i18 ← pure (Zig.lt false i16 i17)
    if i18 then (do
      let i20 ← Zig.callM (Zig.checkIndex i10.len i14 >>= fun _ => Zig.load (BitVec 32) 4 (i10.ptr.elem 4 i14))
      let i21 ← pure ((← get).a)
      let i22 ← pure ((← get).b)
      let i23 ← Zig.mul false i22 i20
      let _i24 ← modify (fun s => { s with a := i23 })
      let i25 ← pure (Zig.mulWrap i21 (3 : BitVec 32))
      let _i26 ← modify (fun s => { s with b := i25 })
      pure .br15)
    else (do
      pure .br12)) : Zig.MM crossedLocals crossedExit) with
  | .br15 => (do
    let i29 ← Zig.add false i14 (1 : BitVec 64) (safe := false)
    let _i30 ← modify (fun s => { s with local6 := i29 })
    pure .rep13)
  | e => pure e

def crossed (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with b := (1 : BitVec 32) })
    let _i7 ← modify (fun s => { s with local6 := (0 : BitVec 64) })
    let i8 ← pure p0
    let i9 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i10 ← pure (⟨i8, i9⟩ : Zig.Slice)
    let i11 ← pure i10.len
    match ← ((do
      Zig.loop (crossed.loop13 i10 i11) crossed.again13) : Zig.MM crossedLocals crossedExit) with
    | .br12 => (do
      let i32 ← pure ((← get).a)
      let i33 ← pure ((← get).b)
      let i34 ← pure (i32 ^^^ i33)
      pure (.ret i34))
    | e => pure e) : Zig.MM crossedLocals crossedExit).run' (default : crossedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] crossed.loop13 crossed

structure dotLocals where
  s : Zig.FExpr .f32
  local5 : BitVec 64
  deriving Inhabited

inductive dotExit where
  | ret (v : Zig.F32)
  | br16
  | br24
  | br21
  | rep22

def dot.again22 : dotExit → Bool
  | .rep22 => true
  | _ => false

def dot.loop22 (i9 : Zig.Slice) (i12 : Zig.Slice) (i13 : BitVec 64) : Zig.MM dotLocals dotExit := do
  Zig.callM Zig.tick
  let i23 ← pure ((← get).local5)
  match ← ((do
    let i25 ← pure (i23)
    let i26 ← pure (i13)
    let i27 ← pure (Zig.lt false i25 i26)
    if i27 then (do
      let i29 ← Zig.callM (Zig.checkIndex i9.len i23 >>= fun _ => Zig.load (Zig.F32) 4 (i9.ptr.elem 4 i23))
      let i30 ← Zig.callM (Zig.checkIndex i12.len i23 >>= fun _ => Zig.load (Zig.F32) 4 (i12.ptr.elem 4 i23))
      let i31 ← pure ((← get).s)
      let i56 ← pure (Zig.FExpr.leaf i29)
      let i57 ← pure (Zig.FExpr.leaf i30)
      let i32 ← Zig.Float.fastMul i56 i57
      let i33 ← Zig.Float.fastAdd i31 i32
      let _i34 ← modify (fun s => { s with s := i33 })
      pure .br24)
    else (do
      pure .br21)) : Zig.MM dotLocals dotExit) with
  | .br24 => (do
    let i37 ← Zig.add false i23 (1 : BitVec 64) (safe := false)
    let _i38 ← modify (fun s => { s with local5 := i37 })
    pure .rep22)
  | e => pure e

def dot (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    let i55 ← pure (Zig.FExpr.leaf (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32))
    let _i4 ← modify (fun s => { s with s := i55 })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure p0
    let i8 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i9 ← pure (⟨i7, i8⟩ : Zig.Slice)
    let i10 ← pure p1
    let i11 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i12 ← pure (⟨i10, i11⟩ : Zig.Slice)
    let i13 ← pure i9.len
    let i14 ← pure i12.len
    let i15 ← pure (i13 == i14)
    match ← ((do
      if i15 then (do
        pure .br16)
      else (do
        throw (.site dotLocals 19 .panic))) : Zig.MM dotLocals dotExit) with
    | .br16 => (do
      match ← ((do
        Zig.loop (dot.loop22 i9 i12 i13) dot.again22) : Zig.MM dotLocals dotExit) with
      | .br21 => (do
        let i40 ← pure ((← get).s)
        let i58 ← Zig.callM (Zig.Float.fastObserve i40)
        pure (.ret i58))
      | e => pure e)
    | e => pure e) : Zig.MM dotLocals dotExit).run' (default : dotLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] dot.loop22 dot

structure eitherLocals where
  p : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive eitherExit where
  | ret (v : BitVec 32)
  | br19
  | br13
  | br10
  | rep11

def either.again11 : eitherExit → Bool
  | .rep11 => true
  | _ => false

def either.loop11 (i8 : Zig.Slice) (i9 : BitVec 64) : Zig.MM eitherLocals eitherExit := do
  Zig.callM Zig.tick
  let i12 ← pure ((← get).local4)
  match ← ((do
    let i14 ← pure (i12)
    let i15 ← pure (i9)
    let i16 ← pure (Zig.lt false i14 i15)
    if i16 then (do
      let i18 ← Zig.callM (Zig.checkIndex i8.len i12 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i12))
      match ← ((do
        let i20 ← pure (i18 == (0 : BitVec 32))
        if i20 then (do
          let i22 ← pure ((← get).p)
          let i23 ← pure (i22 ^^^ (1 : BitVec 32))
          let _i24 ← modify (fun s => { s with p := i23 })
          pure .br19)
        else (do
          let i26 ← pure ((← get).p)
          let i27 ← Zig.mul false i26 i18
          let _i28 ← modify (fun s => { s with p := i27 })
          pure .br19)) : Zig.MM eitherLocals eitherExit) with
      | .br19 => (do
        pure .br13)
      | e => pure e)
    else (do
      pure .br10)) : Zig.MM eitherLocals eitherExit) with
  | .br13 => (do
    let i32 ← Zig.add false i12 (1 : BitVec 64) (safe := false)
    let _i33 ← modify (fun s => { s with local4 := i32 })
    pure .rep11)
  | e => pure e

def either (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i8 ← pure (⟨i6, i7⟩ : Zig.Slice)
    let i9 ← pure i8.len
    match ← ((do
      Zig.loop (either.loop11 i8 i9) either.again11) : Zig.MM eitherLocals eitherExit) with
    | .br10 => (do
      let i35 ← pure ((← get).p)
      pure (.ret i35))
    | e => pure e) : Zig.MM eitherLocals eitherExit).run' (default : eitherLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] either.loop11 either

structure frontLocals where
  p : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive frontExit where
  | ret (v : BitVec 32)
  | br21
  | br34
  | br42
  | br11
  | br9
  | rep10

def front.again10 : frontExit → Bool
  | .rep10 => true
  | _ => false

def front.loop10  : Zig.MM frontLocals frontExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).next)
    let i13 ← pure i12.len
    let i14 ← pure (i13)
    let i15 ← pure (i14 != (0 : BitVec 64))
    if i15 then (do
      let i17 ← pure ((← get).p)
      let i18 ← pure ((← get).next)
      let i19 ← pure i18.len
      let i20 ← pure (Zig.lt false (0 : BitVec 64) i19)
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site frontLocals 24 .outOfBounds))) : Zig.MM frontLocals frontExit) with
      | .br21 => (do
        let i26 ← Zig.callM (Zig.checkIndex i18.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 32) 4 (i18.ptr.elem 4 (0 : BitVec 64)))
        let i27 ← Zig.mul false i17 i26
        let _i28 ← modify (fun s => { s with p := i27 })
        let i29 ← pure ((← get).next)
        let i30 ← pure i29.ptr
        let i31 ← Zig.callM (Zig.ptrProject i30 (·.elem 4 (1 : BitVec 64)))
        let i32 ← pure i29.len
        let i33 ← pure (Zig.le false (1 : BitVec 64) i32)
        match ← ((do
          if i33 then (do
            pure .br34)
          else (do
            throw (.site frontLocals 37 .outOfBounds))) : Zig.MM frontLocals frontExit) with
        | .br34 => (do
          let i39 ← Zig.sub false i32 (1 : BitVec 64) (safe := false)
          let i40 ← pure i29.len
          let i41 ← pure (Zig.le false i32 i40)
          match ← ((do
            if i41 then (do
              pure .br42)
            else (do
              throw (.site frontLocals 45 .outOfBounds))) : Zig.MM frontLocals frontExit) with
          | .br42 => (do
            let i47 ← Zig.callM (Zig.checkSliceEnd i29.len (1 : BitVec 64) i39 0 >>= fun _ => pure (⟨i31, i39⟩ : Zig.Slice))
            let _i48 ← modify (fun s => { s with next := i47 })
            pure .br11)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM frontLocals frontExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def front (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let _i8 ← modify (fun s => { s with next := i7 })
    match ← ((do
      Zig.loop (front.loop10 ) front.again10) : Zig.MM frontLocals frontExit) with
    | .br9 => (do
      let i52 ← pure ((← get).p)
      pure (.ret i52))
    | e => pure e) : Zig.MM frontLocals frontExit).run' (default : frontLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] front.loop10 front

structure hornerLocals where
  s : Zig.FExpr .f64
  local5 : BitVec 64
  deriving Inhabited

inductive hornerExit where
  | ret (v : Zig.F64)
  | br14
  | br11
  | rep12

def horner.again12 : hornerExit → Bool
  | .rep12 => true
  | _ => false

def horner.loop12 (p2 : Zig.F64) (i9 : Zig.Slice) (i10 : BitVec 64) : Zig.MM hornerLocals hornerExit := do
  Zig.callM Zig.tick
  let i13 ← pure ((← get).local5)
  match ← ((do
    let i15 ← pure (i13)
    let i16 ← pure (i10)
    let i17 ← pure (Zig.lt false i15 i16)
    if i17 then (do
      let i19 ← Zig.callM (Zig.checkIndex i9.len i13 >>= fun _ => Zig.load (Zig.F64) 8 (i9.ptr.elem 8 i13))
      let i20 ← pure ((← get).s)
      let i43 ← pure (Zig.FExpr.leaf p2)
      let i21 ← Zig.Float.fastMul i20 i43
      let i44 ← pure (Zig.FExpr.leaf i19)
      let i22 ← Zig.Float.fastSub i21 i44
      let _i23 ← modify (fun s => { s with s := i22 })
      pure .br14)
    else (do
      pure .br11)) : Zig.MM hornerLocals hornerExit) with
  | .br14 => (do
    let i26 ← Zig.add false i13 (1 : BitVec 64) (safe := false)
    let _i27 ← modify (fun s => { s with local5 := i26 })
    pure .rep12)
  | e => pure e

def horner (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.F64) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    let i42 ← pure (Zig.FExpr.leaf (Zig.Float.ofBits (0 : BitVec 64) : Zig.F64))
    let _i4 ← modify (fun s => { s with s := i42 })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure p0
    let i8 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i9 ← pure (⟨i7, i8⟩ : Zig.Slice)
    let i10 ← pure i9.len
    match ← ((do
      Zig.loop (horner.loop12 p2 i9 i10) horner.again12) : Zig.MM hornerLocals hornerExit) with
    | .br11 => (do
      let i29 ← pure ((← get).s)
      let i45 ← Zig.callM (Zig.Float.fastObserve i29)
      pure (.ret i45))
    | e => pure e) : Zig.MM hornerLocals hornerExit).run' (default : hornerLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] horner.loop12 horner

structure powersLocals where
  h : BitVec 32
  local5 : BitVec 64
  deriving Inhabited

inductive powersExit where
  | ret (v : BitVec 32)
  | br14
  | br11
  | rep12

def powers.again12 : powersExit → Bool
  | .rep12 => true
  | _ => false

def powers.loop12 (p0 : Zig.Ptr) (i9 : Zig.Slice) (i10 : BitVec 64) : Zig.MM powersLocals powersExit := do
  Zig.callM Zig.tick
  let i13 ← pure ((← get).local5)
  match ← ((do
    let i15 ← pure (i13)
    let i16 ← pure (i10)
    let i17 ← pure (Zig.lt false i15 i16)
    if i17 then (do
      let i19 ← Zig.callM (Zig.checkIndex i9.len i13 >>= fun _ => Zig.load (BitVec 16) 2 (i9.ptr.elem 2 i13))
      let i20 ← Zig.load (BitVec 64) 8 p0
      let i21 ← Zig.mul false i20 (10 : BitVec 64)
      let _i22 ← Zig.store (α := BitVec 64) 8 p0 i21
      let i23 ← pure ((← get).h)
      let i24 ← Zig.intCast false false 32 i19 (safe := false)
      let i25 ← pure (i23 ^^^ i24)
      let i26 ← pure (Zig.mulWrap i25 (31 : BitVec 32))
      let _i27 ← modify (fun s => { s with h := i26 })
      pure .br14)
    else (do
      pure .br11)) : Zig.MM powersLocals powersExit) with
  | .br14 => (do
    let i30 ← Zig.add false i13 (1 : BitVec 64) (safe := false)
    let _i31 ← modify (fun s => { s with local5 := i30 })
    pure .rep12)
  | e => pure e

def powers (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with h := (7 : BitVec 32) })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure p1
    let i8 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i9 ← pure (⟨i7, i8⟩ : Zig.Slice)
    let i10 ← pure i9.len
    match ← ((do
      Zig.loop (powers.loop12 p0 i9 i10) powers.again12) : Zig.MM powersLocals powersExit) with
    | .br11 => (do
      let i33 ← pure ((← get).h)
      pure (.ret i33))
    | e => pure e) : Zig.MM powersLocals powersExit).run' (default : powersLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] powers.loop12 powers

structure productLocals where
  p : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive productExit where
  | ret (v : BitVec 32)
  | br13
  | br10
  | rep11

def product.again11 : productExit → Bool
  | .rep11 => true
  | _ => false

def product.loop11 (i8 : Zig.Slice) (i9 : BitVec 64) : Zig.MM productLocals productExit := do
  Zig.callM Zig.tick
  let i12 ← pure ((← get).local4)
  match ← ((do
    let i14 ← pure (i12)
    let i15 ← pure (i9)
    let i16 ← pure (Zig.lt false i14 i15)
    if i16 then (do
      let i18 ← Zig.callM (Zig.checkIndex i8.len i12 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i12))
      let i19 ← pure ((← get).p)
      let i20 ← Zig.mul false i19 i18
      let _i21 ← modify (fun s => { s with p := i20 })
      pure .br13)
    else (do
      pure .br10)) : Zig.MM productLocals productExit) with
  | .br13 => (do
    let i24 ← Zig.add false i12 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local4 := i24 })
    pure .rep11)
  | e => pure e

def product (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i8 ← pure (⟨i6, i7⟩ : Zig.Slice)
    let i9 ← pure i8.len
    match ← ((do
      Zig.loop (product.loop11 i8 i9) product.again11) : Zig.MM productLocals productExit) with
    | .br10 => (do
      let i27 ← pure ((← get).p)
      pure (.ret i27))
    | e => pure e) : Zig.MM productLocals productExit).run' (default : productLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] product.loop11 product

structure quotientsLocals where
  q : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive quotientsExit where
  | ret (v : BitVec 32)
  | br21
  | br13
  | br10
  | rep11

def quotients.again11 : quotientsExit → Bool
  | .rep11 => true
  | _ => false

def quotients.loop11 (i8 : Zig.Slice) (i9 : BitVec 64) : Zig.MM quotientsLocals quotientsExit := do
  Zig.callM Zig.tick
  let i12 ← pure ((← get).local4)
  match ← ((do
    let i14 ← pure (i12)
    let i15 ← pure (i9)
    let i16 ← pure (Zig.lt false i14 i15)
    if i16 then (do
      let i18 ← Zig.callM (Zig.checkIndex i8.len i12 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i12))
      let i19 ← pure ((← get).q)
      let i20 ← pure (i18 != (0 : BitVec 32))
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site quotientsLocals 24 .divByZero))) : Zig.MM quotientsLocals quotientsExit) with
      | .br21 => (do
        let i26 ← Zig.divTrunc false i19 i18
        let i27 ← pure (Zig.mulWrap i26 (3 : BitVec 32))
        let _i28 ← modify (fun s => { s with q := i27 })
        pure .br13)
      | e => pure e)
    else (do
      pure .br10)) : Zig.MM quotientsLocals quotientsExit) with
  | .br13 => (do
    let i31 ← Zig.add false i12 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local4 := i31 })
    pure .rep11)
  | e => pure e

def quotients (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with q := (4294967295 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i8 ← pure (⟨i6, i7⟩ : Zig.Slice)
    let i9 ← pure i8.len
    match ← ((do
      Zig.loop (quotients.loop11 i8 i9) quotients.again11) : Zig.MM quotientsLocals quotientsExit) with
    | .br10 => (do
      let i34 ← pure ((← get).q)
      pure (.ret i34))
    | e => pure e) : Zig.MM quotientsLocals quotientsExit).run' (default : quotientsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] quotients.loop11 quotients

structure untilLocals where
  p : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive untilExit where
  | ret (v : BitVec 32)
  | br10
  | br19
  | br13
  | rep11

def «until».again11 : untilExit → Bool
  | .rep11 => true
  | _ => false

def «until».loop11 (i8 : Zig.Slice) (i9 : BitVec 64) : Zig.MM untilLocals untilExit := do
  Zig.callM Zig.tick
  let i12 ← pure ((← get).local4)
  match ← ((do
    let i14 ← pure (i12)
    let i15 ← pure (i9)
    let i16 ← pure (Zig.lt false i14 i15)
    if i16 then (do
      let i18 ← Zig.callM (Zig.checkIndex i8.len i12 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i12))
      match ← ((do
        let i20 ← pure (i18 == (0 : BitVec 32))
        if i20 then (do
          pure .br10)
        else (do
          pure .br19)) : Zig.MM untilLocals untilExit) with
      | .br19 => (do
        let i24 ← pure ((← get).p)
        let i25 ← Zig.mul false i24 i18
        let _i26 ← modify (fun s => { s with p := i25 })
        pure .br13)
      | e => pure e)
    else (do
      pure .br10)) : Zig.MM untilLocals untilExit) with
  | .br13 => (do
    let i29 ← Zig.add false i12 (1 : BitVec 64) (safe := false)
    let _i30 ← modify (fun s => { s with local4 := i29 })
    pure .rep11)
  | e => pure e

def «until» (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i8 ← pure (⟨i6, i7⟩ : Zig.Slice)
    let i9 ← pure i8.len
    match ← ((do
      Zig.loop («until».loop11 i8 i9) «until».again11) : Zig.MM untilLocals untilExit) with
    | .br10 => (do
      let i32 ← pure ((← get).p)
      pure (.ret i32))
    | e => pure e) : Zig.MM untilLocals untilExit).run' (default : untilLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] «until».loop11 «until»

end Partial