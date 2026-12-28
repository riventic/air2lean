-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace Digest

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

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
      let i22 ← pure (i21 ^^^ i19)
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
    let _i5 ← modify (fun s => { s with b := (0 : BitVec 32) })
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

structure digitsLocals where
  rest : BitVec 64
  i : BitVec 64
  deriving Inhabited

inductive digitsExit where
  | ret
  | br9
  | br7
  | rep8

def digits.again8 : digitsExit → Bool
  | .rep8 => true
  | _ => false

def digits.loop8 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MM digitsLocals digitsExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← pure (i10)
    let i12 ← pure (p1)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.sub false p1 (1 : BitVec 64)
      let i16 ← pure ((← get).i)
      let i17 ← Zig.sub false i15 i16
      let i18 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 i17))
      let i19 ← pure ((← get).rest)
      let i20 ← pure (Zig.trunc 8 i19)
      let _i21 ← Zig.store (α := BitVec 8) 1 i18 i20
      let i22 ← pure ((← get).rest)
      let i23 ← pure (Zig.shr false i22 (8 : BitVec 6))
      let _i24 ← modify (fun s => { s with rest := i23 })
      let i25 ← pure ((← get).i)
      let i26 ← Zig.add false i25 (1 : BitVec 64)
      let _i27 ← modify (fun s => { s with i := i26 })
      pure .br9)
    else (do
      pure .br7)) : Zig.MM digitsLocals digitsExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def digits (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with rest := p2 })
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (digits.loop8 p0 p1) digits.again8) : Zig.MM digitsLocals digitsExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM digitsLocals digitsExit).run' (default : digitsLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] digits.loop8 digits

structure eitherLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive eitherExit where
  | ret
  | br17
  | br11
  | br8
  | rep9

def either.again9 : eitherExit → Bool
  | .rep9 => true
  | _ => false

def either.loop9 (p0 : Zig.Ptr) (i6 : Zig.Slice) (i7 : BitVec 64) : Zig.MM eitherLocals eitherExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local3)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.callM (Zig.checkIndex i6.len i10 >>= fun _ => Zig.load (BitVec 8) 1 (i6.ptr.elem 1 i10))
      match ← ((do
        let i18 ← pure (i16 == (0 : BitVec 8))
        if i18 then (do
          let i20 ← Zig.load (BitVec 32) 4 p0
          let i21 ← pure (Zig.mulWrap i20 (3 : BitVec 32))
          let _i22 ← Zig.store (α := BitVec 32) 4 p0 i21
          pure .br17)
        else (do
          let i24 ← Zig.load (BitVec 32) 4 p0
          let i25 ← Zig.intCast false false 32 i16 (safe := false)
          let i26 ← pure (i24 ^^^ i25)
          let _i27 ← Zig.store (α := BitVec 32) 4 p0 i26
          pure .br17)) : Zig.MM eitherLocals eitherExit) with
      | .br17 => (do
        pure .br11)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM eitherLocals eitherExit) with
  | .br11 => (do
    let i31 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local3 := i31 })
    pure .rep9)
  | e => pure e

def either (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p1
    let i6 ← pure (⟨i5, p2⟩ : Zig.Slice)
    let i7 ← pure i6.len
    match ← ((do
      Zig.loop (either.loop9 p0 i6 i7) either.again9) : Zig.MM eitherLocals eitherExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM eitherLocals eitherExit).run' (default : eitherLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] either.loop9 either

structure fnvLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive fnvExit where
  | ret
  | br11
  | br8
  | rep9

def fnv.again9 : fnvExit → Bool
  | .rep9 => true
  | _ => false

def fnv.loop9 (p0 : Zig.Ptr) (i6 : Zig.Slice) (i7 : BitVec 64) : Zig.MM fnvLocals fnvExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local3)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.callM (Zig.checkIndex i6.len i10 >>= fun _ => Zig.load (BitVec 8) 1 (i6.ptr.elem 1 i10))
      let i17 ← Zig.load (BitVec 32) 4 p0
      let i18 ← Zig.intCast false false 32 i16 (safe := false)
      let i19 ← pure (i17 ^^^ i18)
      let i20 ← pure (Zig.mulWrap i19 (16777619 : BitVec 32))
      let _i21 ← Zig.store (α := BitVec 32) 4 p0 i20
      pure .br11)
    else (do
      pure .br8)) : Zig.MM fnvLocals fnvExit) with
  | .br11 => (do
    let i24 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local3 := i24 })
    pure .rep9)
  | e => pure e

def fnv (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p1
    let i6 ← pure (⟨i5, p2⟩ : Zig.Slice)
    let i7 ← pure i6.len
    match ← ((do
      Zig.loop (fnv.loop9 p0 i6 i7) fnv.again9) : Zig.MM fnvLocals fnvExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM fnvLocals fnvExit).run' (default : fnvLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] fnv.loop9 fnv

structure frontLocals where
  h : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive frontExit where
  | ret (v : BitVec 32)
  | br20
  | br34
  | br42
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
      let i16 ← pure ((← get).h)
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
        let i26 ← pure (i16 ^^^ i25)
        let i27 ← pure (Zig.mulWrap i26 (31 : BitVec 32))
        let _i28 ← modify (fun s => { s with h := i27 })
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
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 32) })
    let i5 ← pure p0
    let i6 ← pure (⟨i5, p1⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with next := i6 })
    match ← ((do
      Zig.loop (front.loop9 ) front.again9) : Zig.MM frontLocals frontExit) with
    | .br8 => (do
      let i52 ← pure ((← get).h)
      pure (.ret i52))
    | e => pure e) : Zig.MM frontLocals frontExit).run' (default : frontLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] front.loop9 front

structure halvesLocals where
  h : BitVec 32
  i : BitVec 64
  deriving Inhabited

inductive halvesExit where
  | ret
  | br8
  | br6
  | rep7

def halves.again7 : halvesExit → Bool
  | .rep7 => true
  | _ => false

def halves.loop7 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MM halvesLocals halvesExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← pure (i9)
    let i11 ← pure (p1)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← pure ((← get).i)
      let i15 ← Zig.divTrunc false i14 (2 : BitVec 64)
      let i16 ← Zig.callM (Zig.ptrProject p0 (·.elem 4 i15))
      let i17 ← pure ((← get).h)
      let _i18 ← Zig.store (α := BitVec 32) 4 i16 i17
      let i19 ← pure ((← get).h)
      let i20 ← pure (Zig.mulWrap i19 (31 : BitVec 32))
      let i21 ← pure (Zig.addWrap i20 (1 : BitVec 32))
      let _i22 ← modify (fun s => { s with h := i21 })
      let i23 ← pure ((← get).i)
      let i24 ← Zig.add false i23 (1 : BitVec 64)
      let _i25 ← modify (fun s => { s with i := i24 })
      pure .br8)
    else (do
      pure .br6)) : Zig.MM halvesLocals halvesExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def halves (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 32) })
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (halves.loop7 p0 p1) halves.again7) : Zig.MM halvesLocals halvesExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM halvesLocals halvesExit).run' (default : halvesLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] halves.loop7 halves

structure intoLocals where
  h : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive intoExit where
  | ret (v : BitVec 32)
  | br20
  | br32
  | br45
  | br53
  | br10
  | br8
  | rep9

def into.again9 : intoExit → Bool
  | .rep9 => true
  | _ => false

def into.loop9  : Zig.MM intoLocals intoExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).next)
    let i12 ← pure i11.len
    let i13 ← pure (i12)
    let i14 ← pure (i13 != (0 : BitVec 64))
    if i14 then (do
      let i16 ← pure ((← get).h)
      let i17 ← pure ((← get).next)
      let i18 ← pure i17.len
      let i19 ← pure (Zig.lt false (0 : BitVec 64) i18)
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site intoLocals 23 .outOfBounds))) : Zig.MM intoLocals intoExit) with
      | .br20 => (do
        let i25 ← Zig.callM (Zig.checkIndex i17.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 32) 4 (i17.ptr.elem 4 (0 : BitVec 64)))
        let i26 ← pure (i16 ^^^ i25)
        let i27 ← pure (Zig.mulWrap i26 (31 : BitVec 32))
        let _i28 ← modify (fun s => { s with h := i27 })
        let i29 ← pure ((← get).next)
        let i30 ← pure i29.len
        let i31 ← pure (Zig.lt false (0 : BitVec 64) i30)
        match ← ((do
          if i31 then (do
            pure .br32)
          else (do
            throw (.site intoLocals 35 .outOfBounds))) : Zig.MM intoLocals intoExit) with
        | .br32 => (do
          let i37 ← Zig.callM (Zig.checkIndex i29.len (0 : BitVec 64)) >>= fun _ => pure i29.ptr
          let i38 ← pure ((← get).h)
          let _i39 ← Zig.store (α := BitVec 32) 4 i37 i38
          let i40 ← pure ((← get).next)
          let i41 ← pure i40.ptr
          let i42 ← Zig.callM (Zig.ptrProject i41 (·.elem 4 (1 : BitVec 64)))
          let i43 ← pure i40.len
          let i44 ← pure (Zig.le false (1 : BitVec 64) i43)
          match ← ((do
            if i44 then (do
              pure .br45)
            else (do
              throw (.site intoLocals 48 .outOfBounds))) : Zig.MM intoLocals intoExit) with
          | .br45 => (do
            let i50 ← Zig.sub false i43 (1 : BitVec 64) (safe := false)
            let i51 ← pure i40.len
            let i52 ← pure (Zig.le false i43 i51)
            match ← ((do
              if i52 then (do
                pure .br53)
              else (do
                throw (.site intoLocals 56 .outOfBounds))) : Zig.MM intoLocals intoExit) with
            | .br53 => (do
              let i58 ← Zig.callM (Zig.checkSliceEnd i40.len (1 : BitVec 64) i50 0 >>= fun _ => pure (⟨i42, i50⟩ : Zig.Slice))
              let _i59 ← modify (fun s => { s with next := i58 })
              pure .br10)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM intoLocals intoExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def into (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 32) })
    let i5 ← pure p0
    let i6 ← pure (⟨i5, p1⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with next := i6 })
    match ← ((do
      Zig.loop (into.loop9 ) into.again9) : Zig.MM intoLocals intoExit) with
    | .br8 => (do
      let i63 ← pure ((← get).h)
      pure (.ret i63))
    | e => pure e) : Zig.MM intoLocals intoExit).run' (default : intoLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] into.loop9 into

structure pearsonLocals where
  i : BitVec 64
  deriving Inhabited

inductive pearsonExit where
  | ret
  | br20
  | br7
  | br5
  | rep6

def pearson.again6 : pearsonExit → Bool
  | .rep6 => true
  | _ => false

def pearson.loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM pearsonLocals pearsonExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← pure (i8)
    let i10 ← pure (p2)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      let i13 ← Zig.load (BitVec 8) 1 p0
      let i14 ← pure ((← get).i)
      let i15 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 i14))
      let i16 ← pure (i13 ^^^ i15)
      let i17 ← pure (i16 &&& (15 : BitVec 8))
      let i18 ← Zig.intCast false false 64 i17 (safe := false)
      let i19 ← pure (Zig.lt false i18 (16 : BitVec 64))
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site pearsonLocals 23 .outOfBounds))) : Zig.MM pearsonLocals pearsonExit) with
      | .br20 => (do
        let i25 ← Zig.callR (Zig.vindex (#v[(7 : BitVec 8), (12 : BitVec 8), (1 : BitVec 8), (9 : BitVec 8), (0 : BitVec 8), (4 : BitVec 8), (15 : BitVec 8), (2 : BitVec 8), (11 : BitVec 8), (6 : BitVec 8), (13 : BitVec 8), (8 : BitVec 8), (3 : BitVec 8), (14 : BitVec 8), (5 : BitVec 8), (10 : BitVec 8)] : Vector (BitVec 8) 16) i18)
        let _i26 ← Zig.store (α := BitVec 8) 1 p0 i25
        let i27 ← pure ((← get).i)
        let i28 ← Zig.add false i27 (1 : BitVec 64)
        let _i29 ← modify (fun s => { s with i := i28 })
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM pearsonLocals pearsonExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def pearson (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (pearson.loop6 p0 p1 p2) pearson.again6) : Zig.MM pearsonLocals pearsonExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.MM pearsonLocals pearsonExit).run' (default : pearsonLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] pearson.loop6 pearson

structure reversedLocals where
  i : BitVec 64
  deriving Inhabited

inductive reversedExit where
  | ret
  | br7
  | br5
  | rep6

def reversed.again6 : reversedExit → Bool
  | .rep6 => true
  | _ => false

def reversed.loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM reversedLocals reversedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← pure (i8)
    let i10 ← pure (p2)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      let i13 ← Zig.sub false p2 (1 : BitVec 64)
      let i14 ← pure ((← get).i)
      let i15 ← Zig.sub false i13 i14
      let i16 ← Zig.callM (Zig.ptrProject p0 (·.elem 4 i15))
      let i17 ← pure ((← get).i)
      let i18 ← Zig.callM (Zig.load (BitVec 32) 4 (p1.elem 4 i17))
      let _i19 ← Zig.store (α := BitVec 32) 4 i16 i18
      let i20 ← pure ((← get).i)
      let i21 ← Zig.add false i20 (1 : BitVec 64)
      let _i22 ← modify (fun s => { s with i := i21 })
      pure .br7)
    else (do
      pure .br5)) : Zig.MM reversedLocals reversedExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def reversed (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (reversed.loop6 p0 p1 p2) reversed.again6) : Zig.MM reversedLocals reversedExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.MM reversedLocals reversedExit).run' (default : reversedLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] reversed.loop6 reversed

structure sumsLocals where
  a : BitVec 32
  b : BitVec 32
  local6 : BitVec 64
  deriving Inhabited

inductive sumsExit where
  | ret (v : BitVec 32)
  | br14
  | br11
  | rep12

def sums.again12 : sumsExit → Bool
  | .rep12 => true
  | _ => false

def sums.loop12 (i9 : Zig.Slice) (i10 : BitVec 64) : Zig.MM sumsLocals sumsExit := do
  Zig.callM Zig.tick
  let i13 ← pure ((← get).local6)
  match ← ((do
    let i15 ← pure (i13)
    let i16 ← pure (i10)
    let i17 ← pure (Zig.lt false i15 i16)
    if i17 then (do
      let i19 ← Zig.callM (Zig.checkIndex i9.len i13 >>= fun _ => Zig.load (BitVec 16) 2 (i9.ptr.elem 2 i13))
      let i20 ← pure ((← get).a)
      let i21 ← Zig.intCast false false 32 i19 (safe := false)
      let i22 ← pure (Zig.addWrap i20 i21)
      let _i23 ← modify (fun s => { s with a := i22 })
      let i24 ← pure ((← get).b)
      let i25 ← pure ((← get).a)
      let i26 ← pure (Zig.addWrap i24 i25)
      let _i27 ← modify (fun s => { s with b := i26 })
      pure .br14)
    else (do
      pure .br11)) : Zig.MM sumsLocals sumsExit) with
  | .br14 => (do
    let i30 ← Zig.add false i13 (1 : BitVec 64) (safe := false)
    let _i31 ← modify (fun s => { s with local6 := i30 })
    pure .rep12)
  | e => pure e

def sums (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with b := (0 : BitVec 32) })
    let _i7 ← modify (fun s => { s with local6 := (0 : BitVec 64) })
    let i8 ← pure p0
    let i9 ← pure (⟨i8, p1⟩ : Zig.Slice)
    let i10 ← pure i9.len
    match ← ((do
      Zig.loop (sums.loop12 i9 i10) sums.again12) : Zig.MM sumsLocals sumsExit) with
    | .br11 => (do
      let i33 ← pure ((← get).a)
      let i34 ← pure ((← get).b)
      let i35 ← pure (Zig.shl i34 (16 : BitVec 5))
      let i36 ← pure (i33 ^^^ i35)
      pure (.ret i36))
    | e => pure e) : Zig.MM sumsLocals sumsExit).run' (default : sumsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sums.loop12 sums

structure triplesLocals where
  h : BitVec 16
  next : Zig.Slice
  deriving Inhabited

inductive triplesExit where
  | ret (v : BitVec 16)
  | br20
  | br30
  | br40
  | br53
  | br61
  | br10
  | br8
  | rep9

def triples.again9 : triplesExit → Bool
  | .rep9 => true
  | _ => false

def triples.loop9  : Zig.MM triplesLocals triplesExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).next)
    let i12 ← pure i11.len
    let i13 ← pure (i12)
    let i14 ← pure (Zig.ge false i13 (3 : BitVec 64))
    if i14 then (do
      let i16 ← pure ((← get).h)
      let i17 ← pure ((← get).next)
      let i18 ← pure i17.len
      let i19 ← pure (Zig.lt false (0 : BitVec 64) i18)
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site triplesLocals 23 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
      | .br20 => (do
        let i25 ← Zig.callM (Zig.checkIndex i17.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 16) 2 (i17.ptr.elem 2 (0 : BitVec 64)))
        let i26 ← pure (i16 ^^^ i25)
        let i27 ← pure ((← get).next)
        let i28 ← pure i27.len
        let i29 ← pure (Zig.lt false (1 : BitVec 64) i28)
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site triplesLocals 33 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
        | .br30 => (do
          let i35 ← Zig.callM (Zig.checkIndex i27.len (1 : BitVec 64) >>= fun _ => Zig.load (BitVec 16) 2 (i27.ptr.elem 2 (1 : BitVec 64)))
          let i36 ← pure (Zig.addWrap i26 i35)
          let i37 ← pure ((← get).next)
          let i38 ← pure i37.len
          let i39 ← pure (Zig.lt false (2 : BitVec 64) i38)
          match ← ((do
            if i39 then (do
              pure .br40)
            else (do
              throw (.site triplesLocals 43 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
          | .br40 => (do
            let i45 ← Zig.callM (Zig.checkIndex i37.len (2 : BitVec 64) >>= fun _ => Zig.load (BitVec 16) 2 (i37.ptr.elem 2 (2 : BitVec 64)))
            let i46 ← pure (Zig.mulWrap i36 i45)
            let _i47 ← modify (fun s => { s with h := i46 })
            let i48 ← pure ((← get).next)
            let i49 ← pure i48.ptr
            let i50 ← Zig.callM (Zig.ptrProject i49 (·.elem 2 (3 : BitVec 64)))
            let i51 ← pure i48.len
            let i52 ← pure (Zig.le false (3 : BitVec 64) i51)
            match ← ((do
              if i52 then (do
                pure .br53)
              else (do
                throw (.site triplesLocals 56 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
            | .br53 => (do
              let i58 ← Zig.sub false i51 (3 : BitVec 64) (safe := false)
              let i59 ← pure i48.len
              let i60 ← pure (Zig.le false i51 i59)
              match ← ((do
                if i60 then (do
                  pure .br61)
                else (do
                  throw (.site triplesLocals 64 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
              | .br61 => (do
                let i66 ← Zig.callM (Zig.checkSliceEnd i48.len (3 : BitVec 64) i58 0 >>= fun _ => pure (⟨i50, i58⟩ : Zig.Slice))
                let _i67 ← modify (fun s => { s with next := i66 })
                pure .br10)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM triplesLocals triplesExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def triples (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 16) })
    let i5 ← pure p0
    let i6 ← pure (⟨i5, p1⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with next := i6 })
    match ← ((do
      Zig.loop (triples.loop9 ) triples.again9) : Zig.MM triplesLocals triplesExit) with
    | .br8 => (do
      let i71 ← pure ((← get).h)
      pure (.ret i71))
    | e => pure e) : Zig.MM triplesLocals triplesExit).run' (default : triplesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] triples.loop9 triples

structure untilLocals where
  h : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive untilExit where
  | ret (v : BitVec 32)
  | br20
  | br8
  | br16
  | br34
  | br49
  | br57
  | br10
  | rep9

def «until».again9 : untilExit → Bool
  | .rep9 => true
  | _ => false

def «until».loop9  : Zig.MM untilLocals untilExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).next)
    let i12 ← pure i11.len
    let i13 ← pure (i12)
    let i14 ← pure (i13 != (0 : BitVec 64))
    if i14 then (do
      match ← ((do
        let i17 ← pure ((← get).next)
        let i18 ← pure i17.len
        let i19 ← pure (Zig.lt false (0 : BitVec 64) i18)
        match ← ((do
          if i19 then (do
            pure .br20)
          else (do
            throw (.site untilLocals 23 .outOfBounds))) : Zig.MM untilLocals untilExit) with
        | .br20 => (do
          let i25 ← Zig.callM (Zig.checkIndex i17.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i17.ptr.elem 1 (0 : BitVec 64)))
          let i26 ← pure (i25 == (0 : BitVec 8))
          if i26 then (do
            pure .br8)
          else (do
            pure .br16))
        | e => pure e) : Zig.MM untilLocals untilExit) with
      | .br16 => (do
        let i30 ← pure ((← get).h)
        let i31 ← pure ((← get).next)
        let i32 ← pure i31.len
        let i33 ← pure (Zig.lt false (0 : BitVec 64) i32)
        match ← ((do
          if i33 then (do
            pure .br34)
          else (do
            throw (.site untilLocals 37 .outOfBounds))) : Zig.MM untilLocals untilExit) with
        | .br34 => (do
          let i39 ← Zig.callM (Zig.checkIndex i31.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i31.ptr.elem 1 (0 : BitVec 64)))
          let i40 ← Zig.intCast false false 32 i39 (safe := false)
          let i41 ← pure (i30 ^^^ i40)
          let i42 ← pure (Zig.mulWrap i41 (31 : BitVec 32))
          let _i43 ← modify (fun s => { s with h := i42 })
          let i44 ← pure ((← get).next)
          let i45 ← pure i44.ptr
          let i46 ← Zig.callM (Zig.ptrProject i45 (·.elem 1 (1 : BitVec 64)))
          let i47 ← pure i44.len
          let i48 ← pure (Zig.le false (1 : BitVec 64) i47)
          match ← ((do
            if i48 then (do
              pure .br49)
            else (do
              throw (.site untilLocals 52 .outOfBounds))) : Zig.MM untilLocals untilExit) with
          | .br49 => (do
            let i54 ← Zig.sub false i47 (1 : BitVec 64) (safe := false)
            let i55 ← pure i44.len
            let i56 ← pure (Zig.le false i47 i55)
            match ← ((do
              if i56 then (do
                pure .br57)
              else (do
                throw (.site untilLocals 60 .outOfBounds))) : Zig.MM untilLocals untilExit) with
            | .br57 => (do
              let i62 ← Zig.callM (Zig.checkSliceEnd i44.len (1 : BitVec 64) i54 0 >>= fun _ => pure (⟨i46, i54⟩ : Zig.Slice))
              let _i63 ← modify (fun s => { s with next := i62 })
              pure .br10)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM untilLocals untilExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def «until» (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 32) })
    let i5 ← pure p0
    let i6 ← pure (⟨i5, p1⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with next := i6 })
    match ← ((do
      Zig.loop («until».loop9 ) «until».again9) : Zig.MM untilLocals untilExit) with
    | .br8 => (do
      let i67 ← pure ((← get).h)
      pure (.ret i67))
    | e => pure e) : Zig.MM untilLocals untilExit).run' (default : untilLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] «until».loop9 «until»

end Digest