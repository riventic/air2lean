-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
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
      let i23 ← pure (i22 ^^^ i20)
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
    let _i5 ← modify (fun s => { s with b := (0 : BitVec 32) })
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
  | br18
  | br12
  | br9
  | rep10

def either.again10 : eitherExit → Bool
  | .rep10 => true
  | _ => false

def either.loop10 (p0 : Zig.Ptr) (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM eitherLocals eitherExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local3)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (BitVec 8) 1 (i7.ptr.elem 1 i11))
      match ← ((do
        let i19 ← pure (i17 == (0 : BitVec 8))
        if i19 then (do
          let i21 ← Zig.load (BitVec 32) 4 p0
          let i22 ← pure (Zig.mulWrap i21 (3 : BitVec 32))
          let _i23 ← Zig.store (α := BitVec 32) 4 p0 i22
          pure .br18)
        else (do
          let i25 ← Zig.load (BitVec 32) 4 p0
          let i26 ← Zig.intCast false false 32 i17 (safe := false)
          let i27 ← pure (i25 ^^^ i26)
          let _i28 ← Zig.store (α := BitVec 32) 4 p0 i27
          pure .br18)) : Zig.MM eitherLocals eitherExit) with
      | .br18 => (do
        pure .br12)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM eitherLocals eitherExit) with
  | .br12 => (do
    let i32 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i33 ← modify (fun s => { s with local3 := i32 })
    pure .rep10)
  | e => pure e

def either (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p1
    let i6 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (either.loop10 p0 i7 i8) either.again10) : Zig.MM eitherLocals eitherExit) with
    | .br9 => (do
      pure .ret)
    | e => pure e) : Zig.MM eitherLocals eitherExit).run' (default : eitherLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] either.loop10 either

structure fnvLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive fnvExit where
  | ret
  | br12
  | br9
  | rep10

def fnv.again10 : fnvExit → Bool
  | .rep10 => true
  | _ => false

def fnv.loop10 (p0 : Zig.Ptr) (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM fnvLocals fnvExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local3)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (BitVec 8) 1 (i7.ptr.elem 1 i11))
      let i18 ← Zig.load (BitVec 32) 4 p0
      let i19 ← Zig.intCast false false 32 i17 (safe := false)
      let i20 ← pure (i18 ^^^ i19)
      let i21 ← pure (Zig.mulWrap i20 (16777619 : BitVec 32))
      let _i22 ← Zig.store (α := BitVec 32) 4 p0 i21
      pure .br12)
    else (do
      pure .br9)) : Zig.MM fnvLocals fnvExit) with
  | .br12 => (do
    let i25 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i26 ← modify (fun s => { s with local3 := i25 })
    pure .rep10)
  | e => pure e

def fnv (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p1
    let i6 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (fnv.loop10 p0 i7 i8) fnv.again10) : Zig.MM fnvLocals fnvExit) with
    | .br9 => (do
      pure .ret)
    | e => pure e) : Zig.MM fnvLocals fnvExit).run' (default : fnvLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] fnv.loop10 fnv

structure frontLocals where
  h : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive frontExit where
  | ret (v : BitVec 32)
  | br21
  | br35
  | br43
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
      let i17 ← pure ((← get).h)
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
        let i27 ← pure (i17 ^^^ i26)
        let i28 ← pure (Zig.mulWrap i27 (31 : BitVec 32))
        let _i29 ← modify (fun s => { s with h := i28 })
        let i30 ← pure ((← get).next)
        let i31 ← pure i30.ptr
        let i32 ← Zig.callM (Zig.ptrProject i31 (·.elem 4 (1 : BitVec 64)))
        let i33 ← pure i30.len
        let i34 ← pure (Zig.le false (1 : BitVec 64) i33)
        match ← ((do
          if i34 then (do
            pure .br35)
          else (do
            throw (.site frontLocals 38 .outOfBounds))) : Zig.MM frontLocals frontExit) with
        | .br35 => (do
          let i40 ← Zig.sub false i33 (1 : BitVec 64) (safe := false)
          let i41 ← pure i30.len
          let i42 ← pure (Zig.le false i33 i41)
          match ← ((do
            if i42 then (do
              pure .br43)
            else (do
              throw (.site frontLocals 46 .outOfBounds))) : Zig.MM frontLocals frontExit) with
          | .br43 => (do
            let i48 ← Zig.callM (Zig.checkSliceEnd i30.len (1 : BitVec 64) i40 0 >>= fun _ => pure (⟨i32, i40⟩ : Zig.Slice))
            let _i49 ← modify (fun s => { s with next := i48 })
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
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 32) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let _i8 ← modify (fun s => { s with next := i7 })
    match ← ((do
      Zig.loop (front.loop10 ) front.again10) : Zig.MM frontLocals frontExit) with
    | .br9 => (do
      let i53 ← pure ((← get).h)
      pure (.ret i53))
    | e => pure e) : Zig.MM frontLocals frontExit).run' (default : frontLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] front.loop10 front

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
  | br21
  | br33
  | br46
  | br54
  | br11
  | br9
  | rep10

def into.again10 : intoExit → Bool
  | .rep10 => true
  | _ => false

def into.loop10  : Zig.MM intoLocals intoExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).next)
    let i13 ← pure i12.len
    let i14 ← pure (i13)
    let i15 ← pure (i14 != (0 : BitVec 64))
    if i15 then (do
      let i17 ← pure ((← get).h)
      let i18 ← pure ((← get).next)
      let i19 ← pure i18.len
      let i20 ← pure (Zig.lt false (0 : BitVec 64) i19)
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site intoLocals 24 .outOfBounds))) : Zig.MM intoLocals intoExit) with
      | .br21 => (do
        let i26 ← Zig.callM (Zig.checkIndex i18.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 32) 4 (i18.ptr.elem 4 (0 : BitVec 64)))
        let i27 ← pure (i17 ^^^ i26)
        let i28 ← pure (Zig.mulWrap i27 (31 : BitVec 32))
        let _i29 ← modify (fun s => { s with h := i28 })
        let i30 ← pure ((← get).next)
        let i31 ← pure i30.len
        let i32 ← pure (Zig.lt false (0 : BitVec 64) i31)
        match ← ((do
          if i32 then (do
            pure .br33)
          else (do
            throw (.site intoLocals 36 .outOfBounds))) : Zig.MM intoLocals intoExit) with
        | .br33 => (do
          let i38 ← Zig.callM (Zig.checkIndex i30.len (0 : BitVec 64)) >>= fun _ => pure i30.ptr
          let i39 ← pure ((← get).h)
          let _i40 ← Zig.store (α := BitVec 32) 4 i38 i39
          let i41 ← pure ((← get).next)
          let i42 ← pure i41.ptr
          let i43 ← Zig.callM (Zig.ptrProject i42 (·.elem 4 (1 : BitVec 64)))
          let i44 ← pure i41.len
          let i45 ← pure (Zig.le false (1 : BitVec 64) i44)
          match ← ((do
            if i45 then (do
              pure .br46)
            else (do
              throw (.site intoLocals 49 .outOfBounds))) : Zig.MM intoLocals intoExit) with
          | .br46 => (do
            let i51 ← Zig.sub false i44 (1 : BitVec 64) (safe := false)
            let i52 ← pure i41.len
            let i53 ← pure (Zig.le false i44 i52)
            match ← ((do
              if i53 then (do
                pure .br54)
              else (do
                throw (.site intoLocals 57 .outOfBounds))) : Zig.MM intoLocals intoExit) with
            | .br54 => (do
              let i59 ← Zig.callM (Zig.checkSliceEnd i41.len (1 : BitVec 64) i51 0 >>= fun _ => pure (⟨i43, i51⟩ : Zig.Slice))
              let _i60 ← modify (fun s => { s with next := i59 })
              pure .br11)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM intoLocals intoExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def into (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 32) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let _i8 ← modify (fun s => { s with next := i7 })
    match ← ((do
      Zig.loop (into.loop10 ) into.again10) : Zig.MM intoLocals intoExit) with
    | .br9 => (do
      let i64 ← pure ((← get).h)
      pure (.ret i64))
    | e => pure e) : Zig.MM intoLocals intoExit).run' (default : intoLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] into.loop10 into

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
  | br15
  | br12
  | rep13

def sums.again13 : sumsExit → Bool
  | .rep13 => true
  | _ => false

def sums.loop13 (i10 : Zig.Slice) (i11 : BitVec 64) : Zig.MM sumsLocals sumsExit := do
  Zig.callM Zig.tick
  let i14 ← pure ((← get).local6)
  match ← ((do
    let i16 ← pure (i14)
    let i17 ← pure (i11)
    let i18 ← pure (Zig.lt false i16 i17)
    if i18 then (do
      let i20 ← Zig.callM (Zig.checkIndex i10.len i14 >>= fun _ => Zig.load (BitVec 16) 2 (i10.ptr.elem 2 i14))
      let i21 ← pure ((← get).a)
      let i22 ← Zig.intCast false false 32 i20 (safe := false)
      let i23 ← pure (Zig.addWrap i21 i22)
      let _i24 ← modify (fun s => { s with a := i23 })
      let i25 ← pure ((← get).b)
      let i26 ← pure ((← get).a)
      let i27 ← pure (Zig.addWrap i25 i26)
      let _i28 ← modify (fun s => { s with b := i27 })
      pure .br15)
    else (do
      pure .br12)) : Zig.MM sumsLocals sumsExit) with
  | .br15 => (do
    let i31 ← Zig.add false i14 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local6 := i31 })
    pure .rep13)
  | e => pure e

def sums (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with b := (0 : BitVec 32) })
    let _i7 ← modify (fun s => { s with local6 := (0 : BitVec 64) })
    let i8 ← pure p0
    let i9 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i10 ← pure (⟨i8, i9⟩ : Zig.Slice)
    let i11 ← pure i10.len
    match ← ((do
      Zig.loop (sums.loop13 i10 i11) sums.again13) : Zig.MM sumsLocals sumsExit) with
    | .br12 => (do
      let i34 ← pure ((← get).a)
      let i35 ← pure ((← get).b)
      let i36 ← pure (Zig.shl i35 (16 : BitVec 5))
      let i37 ← pure (i34 ^^^ i36)
      pure (.ret i37))
    | e => pure e) : Zig.MM sumsLocals sumsExit).run' (default : sumsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sums.loop13 sums

structure triplesLocals where
  h : BitVec 16
  next : Zig.Slice
  deriving Inhabited

inductive triplesExit where
  | ret (v : BitVec 16)
  | br21
  | br31
  | br41
  | br54
  | br62
  | br11
  | br9
  | rep10

def triples.again10 : triplesExit → Bool
  | .rep10 => true
  | _ => false

def triples.loop10  : Zig.MM triplesLocals triplesExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).next)
    let i13 ← pure i12.len
    let i14 ← pure (i13)
    let i15 ← pure (Zig.ge false i14 (3 : BitVec 64))
    if i15 then (do
      let i17 ← pure ((← get).h)
      let i18 ← pure ((← get).next)
      let i19 ← pure i18.len
      let i20 ← pure (Zig.lt false (0 : BitVec 64) i19)
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site triplesLocals 24 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
      | .br21 => (do
        let i26 ← Zig.callM (Zig.checkIndex i18.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 16) 2 (i18.ptr.elem 2 (0 : BitVec 64)))
        let i27 ← pure (i17 ^^^ i26)
        let i28 ← pure ((← get).next)
        let i29 ← pure i28.len
        let i30 ← pure (Zig.lt false (1 : BitVec 64) i29)
        match ← ((do
          if i30 then (do
            pure .br31)
          else (do
            throw (.site triplesLocals 34 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
        | .br31 => (do
          let i36 ← Zig.callM (Zig.checkIndex i28.len (1 : BitVec 64) >>= fun _ => Zig.load (BitVec 16) 2 (i28.ptr.elem 2 (1 : BitVec 64)))
          let i37 ← pure (Zig.addWrap i27 i36)
          let i38 ← pure ((← get).next)
          let i39 ← pure i38.len
          let i40 ← pure (Zig.lt false (2 : BitVec 64) i39)
          match ← ((do
            if i40 then (do
              pure .br41)
            else (do
              throw (.site triplesLocals 44 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
          | .br41 => (do
            let i46 ← Zig.callM (Zig.checkIndex i38.len (2 : BitVec 64) >>= fun _ => Zig.load (BitVec 16) 2 (i38.ptr.elem 2 (2 : BitVec 64)))
            let i47 ← pure (Zig.mulWrap i37 i46)
            let _i48 ← modify (fun s => { s with h := i47 })
            let i49 ← pure ((← get).next)
            let i50 ← pure i49.ptr
            let i51 ← Zig.callM (Zig.ptrProject i50 (·.elem 2 (3 : BitVec 64)))
            let i52 ← pure i49.len
            let i53 ← pure (Zig.le false (3 : BitVec 64) i52)
            match ← ((do
              if i53 then (do
                pure .br54)
              else (do
                throw (.site triplesLocals 57 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
            | .br54 => (do
              let i59 ← Zig.sub false i52 (3 : BitVec 64) (safe := false)
              let i60 ← pure i49.len
              let i61 ← pure (Zig.le false i52 i60)
              match ← ((do
                if i61 then (do
                  pure .br62)
                else (do
                  throw (.site triplesLocals 65 .outOfBounds))) : Zig.MM triplesLocals triplesExit) with
              | .br62 => (do
                let i67 ← Zig.callM (Zig.checkSliceEnd i49.len (3 : BitVec 64) i59 0 >>= fun _ => pure (⟨i51, i59⟩ : Zig.Slice))
                let _i68 ← modify (fun s => { s with next := i67 })
                pure .br11)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM triplesLocals triplesExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def triples (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 16) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let _i8 ← modify (fun s => { s with next := i7 })
    match ← ((do
      Zig.loop (triples.loop10 ) triples.again10) : Zig.MM triplesLocals triplesExit) with
    | .br9 => (do
      let i72 ← pure ((← get).h)
      pure (.ret i72))
    | e => pure e) : Zig.MM triplesLocals triplesExit).run' (default : triplesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] triples.loop10 triples

structure untilLocals where
  h : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive untilExit where
  | ret (v : BitVec 32)
  | br21
  | br9
  | br17
  | br35
  | br50
  | br58
  | br11
  | rep10

def «until».again10 : untilExit → Bool
  | .rep10 => true
  | _ => false

def «until».loop10  : Zig.MM untilLocals untilExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).next)
    let i13 ← pure i12.len
    let i14 ← pure (i13)
    let i15 ← pure (i14 != (0 : BitVec 64))
    if i15 then (do
      match ← ((do
        let i18 ← pure ((← get).next)
        let i19 ← pure i18.len
        let i20 ← pure (Zig.lt false (0 : BitVec 64) i19)
        match ← ((do
          if i20 then (do
            pure .br21)
          else (do
            throw (.site untilLocals 24 .outOfBounds))) : Zig.MM untilLocals untilExit) with
        | .br21 => (do
          let i26 ← Zig.callM (Zig.checkIndex i18.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i18.ptr.elem 1 (0 : BitVec 64)))
          let i27 ← pure (i26 == (0 : BitVec 8))
          if i27 then (do
            pure .br9)
          else (do
            pure .br17))
        | e => pure e) : Zig.MM untilLocals untilExit) with
      | .br17 => (do
        let i31 ← pure ((← get).h)
        let i32 ← pure ((← get).next)
        let i33 ← pure i32.len
        let i34 ← pure (Zig.lt false (0 : BitVec 64) i33)
        match ← ((do
          if i34 then (do
            pure .br35)
          else (do
            throw (.site untilLocals 38 .outOfBounds))) : Zig.MM untilLocals untilExit) with
        | .br35 => (do
          let i40 ← Zig.callM (Zig.checkIndex i32.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i32.ptr.elem 1 (0 : BitVec 64)))
          let i41 ← Zig.intCast false false 32 i40 (safe := false)
          let i42 ← pure (i31 ^^^ i41)
          let i43 ← pure (Zig.mulWrap i42 (31 : BitVec 32))
          let _i44 ← modify (fun s => { s with h := i43 })
          let i45 ← pure ((← get).next)
          let i46 ← pure i45.ptr
          let i47 ← Zig.callM (Zig.ptrProject i46 (·.elem 1 (1 : BitVec 64)))
          let i48 ← pure i45.len
          let i49 ← pure (Zig.le false (1 : BitVec 64) i48)
          match ← ((do
            if i49 then (do
              pure .br50)
            else (do
              throw (.site untilLocals 53 .outOfBounds))) : Zig.MM untilLocals untilExit) with
          | .br50 => (do
            let i55 ← Zig.sub false i48 (1 : BitVec 64) (safe := false)
            let i56 ← pure i45.len
            let i57 ← pure (Zig.le false i48 i56)
            match ← ((do
              if i57 then (do
                pure .br58)
              else (do
                throw (.site untilLocals 61 .outOfBounds))) : Zig.MM untilLocals untilExit) with
            | .br58 => (do
              let i63 ← Zig.callM (Zig.checkSliceEnd i45.len (1 : BitVec 64) i55 0 >>= fun _ => pure (⟨i47, i55⟩ : Zig.Slice))
              let _i64 ← modify (fun s => { s with next := i63 })
              pure .br11)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM untilLocals untilExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def «until» (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := (0 : BitVec 32) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let _i8 ← modify (fun s => { s with next := i7 })
    match ← ((do
      Zig.loop («until».loop10 ) «until».again10) : Zig.MM untilLocals untilExit) with
    | .br9 => (do
      let i68 ← pure ((← get).h)
      pure (.ret i68))
    | e => pure e) : Zig.MM untilLocals untilExit).run' (default : untilLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] «until».loop10 «until»

end Digest