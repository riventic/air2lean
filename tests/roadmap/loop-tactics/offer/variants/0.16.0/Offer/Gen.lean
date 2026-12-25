-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Offer

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure feedLocals where
  deriving Inhabited

inductive feedExit where
  | ret (v : BitVec 64)
  | br2
  | br12

def feed (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p1.len
      let i4 ← pure (i3)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (0 : BitVec 64)))
      else (do
        pure .br2)) : Zig.MM feedLocals feedExit) with
    | .br2 => (do
      let i9 ← Zig.load (BitVec 32) 4 p0
      let i10 ← pure p1.len
      let i11 ← pure (Zig.lt false (0 : BitVec 64) i10)
      match ← ((do
        if i11 then (do
          pure .br12)
        else (do
          throw (.site feedLocals 15 .outOfBounds))) : Zig.MM feedLocals feedExit) with
      | .br12 => (do
        let i17 ← Zig.callM (Zig.checkIndex p1.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 32) 4 (p1.ptr.elem 4 (0 : BitVec 64)))
        let i18 ← pure (Zig.addWrap i9 i17)
        let _i19 ← Zig.store (α := BitVec 32) 4 p0 i18
        pure (.ret (1 : BitVec 64)))
      | e => pure e)
    | e => pure e) : Zig.MM feedLocals feedExit).run' (default : feedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] feed

structure guessLocals where
  deriving Inhabited

inductive guessExit where
  | ret (v : BitVec 64)

def guess (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.load (BitVec 32) 4 p0
    let i3 ← Zig.intCast false false 64 i2 (safe := false)
    pure (.ret i3)) : Zig.MM guessLocals guessExit).run' (default : guessLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] guess

structure offersAllLocals where
  i : BitVec 64
  deriving Inhabited

inductive offersAllExit where
  | ret
  | br10
  | br8
  | rep9

def offersAll.again9 : offersAllExit → Bool
  | .rep9 => true
  | _ => false

def offersAll.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM offersAllLocals offersAllExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure i5.len
    let i13 ← pure (i11)
    let i14 ← pure (i12)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← pure ((← get).i)
      let i18 ← Zig.callM (feed p0 i5)
      let i19 ← Zig.add false i17 i18
      let _i20 ← modify (fun s => { s with i := i19 })
      pure .br10)
    else (do
      pure .br8)) : Zig.MM offersAllLocals offersAllExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def offersAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (offersAll.loop9 p0 i5) offersAll.again9) : Zig.MM offersAllLocals offersAllExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM offersAllLocals offersAllExit).run' (default : offersAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] offersAll.loop9 offersAll

structure skipsOneLocals where
  i : BitVec 64
  deriving Inhabited

inductive skipsOneExit where
  | ret
  | br24
  | br32
  | br10
  | br8
  | rep9

def skipsOne.again9 : skipsOneExit → Bool
  | .rep9 => true
  | _ => false

def skipsOne.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM skipsOneLocals skipsOneExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure i5.len
    let i13 ← pure (i11)
    let i14 ← pure (i12)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← pure ((← get).i)
      let i18 ← pure ((← get).i)
      let i19 ← Zig.add false i18 (1 : BitVec 64)
      let i20 ← pure i5.ptr
      let i21 ← Zig.callM (Zig.ptrProject i20 (·.elem 4 i19))
      let i22 ← pure i5.len
      let i23 ← pure (Zig.le false i19 i22)
      match ← ((do
        if i23 then (do
          pure .br24)
        else (do
          throw (.site skipsOneLocals 27 .outOfBounds))) : Zig.MM skipsOneLocals skipsOneExit) with
      | .br24 => (do
        let i29 ← Zig.sub false i22 i19 (safe := false)
        let i30 ← pure i5.len
        let i31 ← pure (Zig.le false i22 i30)
        match ← ((do
          if i31 then (do
            pure .br32)
          else (do
            throw (.site skipsOneLocals 35 .outOfBounds))) : Zig.MM skipsOneLocals skipsOneExit) with
        | .br32 => (do
          let i37 ← Zig.callM (Zig.checkSliceEnd i5.len i19 i29 0 >>= fun _ => pure (⟨i21, i29⟩ : Zig.Slice))
          let i38 ← Zig.callM (feed p0 i37)
          let i39 ← Zig.add false i17 i38
          let _i40 ← modify (fun s => { s with i := i39 })
          pure .br10)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM skipsOneLocals skipsOneExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def skipsOne (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (skipsOne.loop9 p0 i5) skipsOne.again9) : Zig.MM skipsOneLocals skipsOneExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM skipsOneLocals skipsOneExit).run' (default : skipsOneLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] skipsOne.loop9 skipsOne

structure spendLocals where
  deriving Inhabited

inductive spendExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br2

def spend (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.load (BitVec 64) 8 p0
      let i4 ← pure (i3)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.error "Full" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br2)) : Zig.MM spendLocals spendExit) with
    | .br2 => (do
      let i9 ← Zig.load (BitVec 64) 8 p0
      let i10 ← pure p1.len
      let i11 ← pure (i9)
      let i12 ← pure (i10)
      let i13 ← pure (Zig.min false i11 i12)
      let i14 ← Zig.load (BitVec 64) 8 p0
      let i15 ← pure (i13)
      let i16 ← Zig.sub false i14 i15
      let _i17 ← Zig.store (α := BitVec 64) 8 p0 i16
      let i18 ← pure (i13)
      let i19 ← pure ((.ok i18) : Except Zig.ErrName (BitVec 64))
      pure (.ret i19))
    | e => pure e) : Zig.MM spendLocals spendExit).run' (default : spendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] spend

structure spendAllELocals where
  i : BitVec 64
  deriving Inhabited

inductive spendAllEExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br19
  | br27
  | br6
  | br4
  | rep5

def spendAllE.again5 : spendAllEExit → Bool
  | .rep5 => true
  | _ => false

def spendAllE.loop5 (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MM spendAllELocals spendAllEExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure p1.len
    let i9 ← pure (i7)
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      let i13 ← pure ((← get).i)
      let i14 ← pure ((← get).i)
      let i15 ← pure p1.ptr
      let i16 ← Zig.callM (Zig.ptrProject i15 (·.elem 1 i14))
      let i17 ← pure p1.len
      let i18 ← pure (Zig.le false i14 i17)
      match ← ((do
        if i18 then (do
          pure .br19)
        else (do
          throw (.site spendAllELocals 22 .outOfBounds))) : Zig.MM spendAllELocals spendAllEExit) with
      | .br19 => (do
        let i24 ← Zig.sub false i17 i14 (safe := false)
        let i25 ← pure p1.len
        let i26 ← pure (Zig.le false i17 i25)
        match ← ((do
          if i26 then (do
            pure .br27)
          else (do
            throw (.site spendAllELocals 30 .outOfBounds))) : Zig.MM spendAllELocals spendAllEExit) with
        | .br27 => (do
          let i32 ← Zig.callM (Zig.checkSliceEnd p1.len i14 i24 0 >>= fun _ => pure (⟨i16, i24⟩ : Zig.Slice))
          let i33 ← Zig.callM (spend p0 i32)
          match i33 with
          | .error _ => (do
            let i35 ← Zig.callR (Zig.unwrapErr i33)
            let i36 ← pure ((.error i35) : Except Zig.ErrName (Unit))
            pure (.ret i36))
          | .ok v34 => (do
            let i38 ← Zig.add false i13 v34
            let _i39 ← modify (fun s => { s with i := i38 })
            pure .br6))
        | e => pure e)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM spendAllELocals spendAllEExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def spendAllE (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (spendAllE.loop5 p0 p1) spendAllE.again5) : Zig.MM spendAllELocals spendAllEExit) with
    | .br4 => (do
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.MM spendAllELocals spendAllEExit).run' (default : spendAllELocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] spendAllE.loop5 spendAllE

structure spendAllLocals where
  deriving Inhabited

inductive spendAllExit where
  | ret (v : Bool)
  | br3

def spendAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure p1
      let i5 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
      let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
      let i7 ← Zig.callM (spendAllE p0 i6)
      let i8 ← pure (Zig.isNonErr i7)
      if i8 then (do
        pure .br3)
      else (do
        let _i11 ← Zig.callR (Zig.unwrapErr i7)
        pure (.ret false))) : Zig.MM spendAllLocals spendAllExit) with
    | .br3 => (do
      pure (.ret true))
    | e => pure e) : Zig.MM spendAllLocals spendAllExit).run' (default : spendAllLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] spendAll

structure spendVecLocals where
  deriving Inhabited

inductive spendVecExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br4

def spendVec (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← pure p1.len
    let i3 ← pure (Zig.lt false (0 : BitVec 64) i2)
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site spendVecLocals 7 .outOfBounds))) : Zig.MM spendVecLocals spendVecExit) with
    | .br4 => (do
      let i9 ← Zig.callM (Zig.checkIndex p1.len (0 : BitVec 64) >>= fun _ => Zig.load (Zig.Slice) 8 (p1.ptr.elem 16 (0 : BitVec 64)))
      let i10 ← Zig.callM (spend p0 i9)
      pure (.ret i10))
    | e => pure e) : Zig.MM spendVecLocals spendVecExit).run' (default : spendVecLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] spendVec

structure spendAllVecELocals where
  i : BitVec 64
  local33 : Zig.Ptr
  deriving Inhabited

inductive spendAllVecEExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br19
  | br27
  | br6
  | br4
  | rep5

def spendAllVecE.again5 : spendAllVecEExit → Bool
  | .rep5 => true
  | _ => false

def spendAllVecE.loop5 (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MM spendAllVecELocals spendAllVecEExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure p1.len
    let i9 ← pure (i7)
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      let i13 ← pure ((← get).i)
      let i14 ← pure ((← get).i)
      let i15 ← pure p1.ptr
      let i16 ← Zig.callM (Zig.ptrProject i15 (·.elem 1 i14))
      let i17 ← pure p1.len
      let i18 ← pure (Zig.le false i14 i17)
      match ← ((do
        if i18 then (do
          pure .br19)
        else (do
          throw (.site spendAllVecELocals 22 .outOfBounds))) : Zig.MM spendAllVecELocals spendAllVecEExit) with
      | .br19 => (do
        let i24 ← Zig.sub false i17 i14 (safe := false)
        let i25 ← pure p1.len
        let i26 ← pure (Zig.le false i17 i25)
        match ← ((do
          if i26 then (do
            pure .br27)
          else (do
            throw (.site spendAllVecELocals 30 .outOfBounds))) : Zig.MM spendAllVecELocals spendAllVecEExit) with
        | .br27 => (do
          let i32 ← Zig.callM (Zig.checkSliceEnd p1.len i14 i24 0 >>= fun _ => pure (⟨i16, i24⟩ : Zig.Slice))
          let i33 ← pure (← get).local33
          let i34 ← pure i33
          let _i35 ← Zig.store (α := Zig.Slice) 8 i34 i32
          let i36 ← pure (i33)
          let i37 ← pure (⟨i36, (1 : BitVec 64)⟩ : Zig.Slice)
          let i38 ← Zig.callM (spendVec p0 i37)
          match i38 with
          | .error _ => (do
            let i40 ← Zig.callR (Zig.unwrapErr i38)
            let i41 ← pure ((.error i40) : Except Zig.ErrName (Unit))
            pure (.ret i41))
          | .ok v39 => (do
            let i43 ← Zig.add false i13 v39
            let _i44 ← modify (fun s => { s with i := i43 })
            pure .br6))
        | e => pure e)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM spendAllVecELocals spendAllVecEExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def spendAllVecE (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Except Zig.ErrName (Unit)) := do
  let s33 ← Zig.allocStack 16 8
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (spendAllVecE.loop5 p0 p1) spendAllVecE.again5) : Zig.MM spendAllVecELocals spendAllVecEExit) with
    | .br4 => (do
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.MM spendAllVecELocals spendAllVecEExit).run' { (default : spendAllVecELocals) with local33 := s33 }
  Zig.free s33
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] spendAllVecE.loop5 spendAllVecE

structure spendAllVecLocals where
  deriving Inhabited

inductive spendAllVecExit where
  | ret (v : Bool)
  | br3

def spendAllVec (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure p1
      let i5 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
      let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
      let i7 ← Zig.callM (spendAllVecE p0 i6)
      let i8 ← pure (Zig.isNonErr i7)
      if i8 then (do
        pure .br3)
      else (do
        let _i11 ← Zig.callR (Zig.unwrapErr i7)
        pure (.ret false))) : Zig.MM spendAllVecLocals spendAllVecExit) with
    | .br3 => (do
      pure (.ret true))
    | e => pure e) : Zig.MM spendAllVecLocals spendAllVecExit).run' (default : spendAllVecLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] spendAllVec

structure stepsByOneLocals where
  i : BitVec 64
  deriving Inhabited

inductive stepsByOneExit where
  | ret
  | br22
  | br30
  | br10
  | br8
  | rep9

def stepsByOne.again9 : stepsByOneExit → Bool
  | .rep9 => true
  | _ => false

def stepsByOne.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM stepsByOneLocals stepsByOneExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure i5.len
    let i13 ← pure (i11)
    let i14 ← pure (i12)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← pure ((← get).i)
      let i18 ← pure i5.ptr
      let i19 ← Zig.callM (Zig.ptrProject i18 (·.elem 4 i17))
      let i20 ← pure i5.len
      let i21 ← pure (Zig.le false i17 i20)
      match ← ((do
        if i21 then (do
          pure .br22)
        else (do
          throw (.site stepsByOneLocals 25 .outOfBounds))) : Zig.MM stepsByOneLocals stepsByOneExit) with
      | .br22 => (do
        let i27 ← Zig.sub false i20 i17 (safe := false)
        let i28 ← pure i5.len
        let i29 ← pure (Zig.le false i20 i28)
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site stepsByOneLocals 33 .outOfBounds))) : Zig.MM stepsByOneLocals stepsByOneExit) with
        | .br30 => (do
          let i35 ← Zig.callM (Zig.checkSliceEnd i5.len i17 i27 0 >>= fun _ => pure (⟨i19, i27⟩ : Zig.Slice))
          let _i36 ← Zig.callM (feed p0 i35)
          let i37 ← pure ((← get).i)
          let i38 ← Zig.add false i37 (1 : BitVec 64)
          let _i39 ← modify (fun s => { s with i := i38 })
          pure .br10)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM stepsByOneLocals stepsByOneExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def stepsByOne (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (stepsByOne.loop9 p0 i5) stepsByOne.again9) : Zig.MM stepsByOneLocals stepsByOneExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM stepsByOneLocals stepsByOneExit).run' (default : stepsByOneLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] stepsByOne.loop9 stepsByOne

structure sumAllLocals where
  i : BitVec 64
  deriving Inhabited

inductive sumAllExit where
  | ret
  | br23
  | br31
  | br10
  | br8
  | rep9

def sumAll.again9 : sumAllExit → Bool
  | .rep9 => true
  | _ => false

def sumAll.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM sumAllLocals sumAllExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure i5.len
    let i13 ← pure (i11)
    let i14 ← pure (i12)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← pure ((← get).i)
      let i18 ← pure ((← get).i)
      let i19 ← pure i5.ptr
      let i20 ← Zig.callM (Zig.ptrProject i19 (·.elem 4 i18))
      let i21 ← pure i5.len
      let i22 ← pure (Zig.le false i18 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site sumAllLocals 26 .outOfBounds))) : Zig.MM sumAllLocals sumAllExit) with
      | .br23 => (do
        let i28 ← Zig.sub false i21 i18 (safe := false)
        let i29 ← pure i5.len
        let i30 ← pure (Zig.le false i21 i29)
        match ← ((do
          if i30 then (do
            pure .br31)
          else (do
            throw (.site sumAllLocals 34 .outOfBounds))) : Zig.MM sumAllLocals sumAllExit) with
        | .br31 => (do
          let i36 ← Zig.callM (Zig.checkSliceEnd i5.len i18 i28 0 >>= fun _ => pure (⟨i20, i28⟩ : Zig.Slice))
          let i37 ← Zig.callM (feed p0 i36)
          let i38 ← Zig.add false i17 i37
          let _i39 ← modify (fun s => { s with i := i38 })
          pure .br10)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM sumAllLocals sumAllExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def sumAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (sumAll.loop9 p0 i5) sumAll.again9) : Zig.MM sumAllLocals sumAllExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM sumAllLocals sumAllExit).run' (default : sumAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sumAll.loop9 sumAll

structure sumSomeLocals where
  i : BitVec 64
  deriving Inhabited

inductive sumSomeExit where
  | ret (v : BitVec 64)
  | br23
  | br31
  | br8
  | br38
  | br17
  | br10
  | rep9

def sumSome.again9 : sumSomeExit → Bool
  | .rep9 => true
  | _ => false

def sumSome.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM sumSomeLocals sumSomeExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure i5.len
    let i13 ← pure (i11)
    let i14 ← pure (i12)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      match ← ((do
        let i18 ← pure ((← get).i)
        let i19 ← pure i5.ptr
        let i20 ← Zig.callM (Zig.ptrProject i19 (·.elem 4 i18))
        let i21 ← pure i5.len
        let i22 ← pure (Zig.le false i18 i21)
        match ← ((do
          if i22 then (do
            pure .br23)
          else (do
            throw (.site sumSomeLocals 26 .outOfBounds))) : Zig.MM sumSomeLocals sumSomeExit) with
        | .br23 => (do
          let i28 ← Zig.sub false i21 i18 (safe := false)
          let i29 ← pure i5.len
          let i30 ← pure (Zig.le false i21 i29)
          match ← ((do
            if i30 then (do
              pure .br31)
            else (do
              throw (.site sumSomeLocals 34 .outOfBounds))) : Zig.MM sumSomeLocals sumSomeExit) with
          | .br31 => (do
            let i36 ← Zig.callM (Zig.checkSliceEnd i5.len i18 i28 0 >>= fun _ => pure (⟨i20, i28⟩ : Zig.Slice))
            let i37 ← Zig.callM (feed p0 i36)
            match ← ((do
              let i39 ← pure (i37)
              let i40 ← pure (i39 == (0 : BitVec 64))
              if i40 then (do
                pure .br8)
              else (do
                pure .br38)) : Zig.MM sumSomeLocals sumSomeExit) with
            | .br38 => (do
              let i44 ← pure ((← get).i)
              let i45 ← Zig.add false i44 i37
              let _i46 ← modify (fun s => { s with i := i45 })
              pure .br17)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM sumSomeLocals sumSomeExit) with
      | .br17 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM sumSomeLocals sumSomeExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def sumSome (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (sumSome.loop9 p0 i5) sumSome.again9) : Zig.MM sumSomeLocals sumSomeExit) with
    | .br8 => (do
      let i51 ← pure ((← get).i)
      pure (.ret i51))
    | e => pure e) : Zig.MM sumSomeLocals sumSomeExit).run' (default : sumSomeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sumSome.loop9 sumSome

structure trustsLocals where
  i : BitVec 64
  deriving Inhabited

inductive trustsExit where
  | ret (v : BitVec 64)
  | br23
  | br31
  | br10
  | br8
  | rep9

def trusts.again9 : trustsExit → Bool
  | .rep9 => true
  | _ => false

def trusts.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM trustsLocals trustsExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure i5.len
    let i13 ← pure (i11)
    let i14 ← pure (i12)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← pure ((← get).i)
      let i18 ← pure ((← get).i)
      let i19 ← pure i5.ptr
      let i20 ← Zig.callM (Zig.ptrProject i19 (·.elem 4 i18))
      let i21 ← pure i5.len
      let i22 ← pure (Zig.le false i18 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site trustsLocals 26 .outOfBounds))) : Zig.MM trustsLocals trustsExit) with
      | .br23 => (do
        let i28 ← Zig.sub false i21 i18 (safe := false)
        let i29 ← pure i5.len
        let i30 ← pure (Zig.le false i21 i29)
        match ← ((do
          if i30 then (do
            pure .br31)
          else (do
            throw (.site trustsLocals 34 .outOfBounds))) : Zig.MM trustsLocals trustsExit) with
        | .br31 => (do
          let i36 ← Zig.callM (Zig.checkSliceEnd i5.len i18 i28 0 >>= fun _ => pure (⟨i20, i28⟩ : Zig.Slice))
          let i37 ← Zig.callM (guess p0 i36)
          let i38 ← Zig.add false i17 i37
          let _i39 ← modify (fun s => { s with i := i38 })
          pure .br10)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM trustsLocals trustsExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def trusts (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (trusts.loop9 p0 i5) trusts.again9) : Zig.MM trustsLocals trustsExit) with
    | .br8 => (do
      let i43 ← pure ((← get).i)
      pure (.ret i43))
    | e => pure e) : Zig.MM trustsLocals trustsExit).run' (default : trustsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] trusts.loop9 trusts

end Offer