-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Fill

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure drawLocals where
  deriving Inhabited

inductive drawExit where
  | ret (v : BitVec 64)
  | br5 (v : Bool)
  | br2
  | br20

def draw (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.load (BitVec 32) 4 p0
      let i4 ← pure (i3 == (0 : BitVec 32))
      match ← ((do
        if i4 then (do
          pure (.br5 true))
        else (do
          let i8 ← pure p1.len
          let i9 ← pure (i8)
          let i10 ← pure (i9 == (0 : BitVec 64))
          pure (.br5 i10))) : Zig.MM drawLocals drawExit) with
      | .br5 v5 => (do
        if v5 then (do
          pure (.ret (0 : BitVec 64)))
        else (do
          pure .br2))
      | e => pure e) : Zig.MM drawLocals drawExit) with
    | .br2 => (do
      let i15 ← Zig.load (BitVec 32) 4 p0
      let i16 ← Zig.sub false i15 (1 : BitVec 32)
      let _i17 ← Zig.store (α := BitVec 32) 4 p0 i16
      let i18 ← pure p1.len
      let i19 ← pure (Zig.lt false (0 : BitVec 64) i18)
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site drawLocals 23 .outOfBounds))) : Zig.MM drawLocals drawExit) with
      | .br20 => (do
        let i25 ← Zig.callM (Zig.checkIndex p1.len (0 : BitVec 64)) >>= fun _ => pure p1.ptr
        let i26 ← Zig.load (BitVec 32) 4 p0
        let _i27 ← Zig.store (α := BitVec 32) 4 i25 i26
        pure (.ret (1 : BitVec 64)))
      | e => pure e)
    | e => pure e) : Zig.MM drawLocals drawExit).run' (default : drawLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] draw

structure drawAllLocals where
  i : BitVec 64
  deriving Inhabited

inductive drawAllExit where
  | ret (v : BitVec 64)
  | br23
  | br31
  | br8
  | br38
  | br17
  | br10
  | rep9

def drawAll.again9 : drawAllExit → Bool
  | .rep9 => true
  | _ => false

def drawAll.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM drawAllLocals drawAllExit := do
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
            throw (.site drawAllLocals 26 .outOfBounds))) : Zig.MM drawAllLocals drawAllExit) with
        | .br23 => (do
          let i28 ← Zig.sub false i21 i18 (safe := false)
          let i29 ← pure i5.len
          let i30 ← pure (Zig.le false i21 i29)
          match ← ((do
            if i30 then (do
              pure .br31)
            else (do
              throw (.site drawAllLocals 34 .outOfBounds))) : Zig.MM drawAllLocals drawAllExit) with
          | .br31 => (do
            let i36 ← Zig.callM (Zig.checkSliceEnd i5.len i18 i28 0 >>= fun _ => pure (⟨i20, i28⟩ : Zig.Slice))
            let i37 ← Zig.callM (draw p0 i36)
            match ← ((do
              let i39 ← pure (i37)
              let i40 ← pure (i39 == (0 : BitVec 64))
              if i40 then (do
                pure .br8)
              else (do
                pure .br38)) : Zig.MM drawAllLocals drawAllExit) with
            | .br38 => (do
              let i44 ← pure ((← get).i)
              let i45 ← Zig.add false i44 i37
              let _i46 ← modify (fun s => { s with i := i45 })
              pure .br17)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM drawAllLocals drawAllExit) with
      | .br17 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM drawAllLocals drawAllExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def drawAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (drawAll.loop9 p0 i5) drawAll.again9) : Zig.MM drawAllLocals drawAllExit) with
    | .br8 => (do
      let i51 ← pure ((← get).i)
      pure (.ret i51))
    | e => pure e) : Zig.MM drawAllLocals drawAllExit).run' (default : drawAllLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] drawAll.loop9 drawAll

structure drawsByOneLocals where
  i : BitVec 64
  deriving Inhabited

inductive drawsByOneExit where
  | ret
  | br22
  | br30
  | br10
  | br8
  | rep9

def drawsByOne.again9 : drawsByOneExit → Bool
  | .rep9 => true
  | _ => false

def drawsByOne.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM drawsByOneLocals drawsByOneExit := do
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
          throw (.site drawsByOneLocals 25 .outOfBounds))) : Zig.MM drawsByOneLocals drawsByOneExit) with
      | .br22 => (do
        let i27 ← Zig.sub false i20 i17 (safe := false)
        let i28 ← pure i5.len
        let i29 ← pure (Zig.le false i20 i28)
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site drawsByOneLocals 33 .outOfBounds))) : Zig.MM drawsByOneLocals drawsByOneExit) with
        | .br30 => (do
          let i35 ← Zig.callM (Zig.checkSliceEnd i5.len i17 i27 0 >>= fun _ => pure (⟨i19, i27⟩ : Zig.Slice))
          let _i36 ← Zig.callM (draw p0 i35)
          let i37 ← pure ((← get).i)
          let i38 ← Zig.add false i37 (1 : BitVec 64)
          let _i39 ← modify (fun s => { s with i := i38 })
          pure .br10)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM drawsByOneLocals drawsByOneExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def drawsByOne (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (drawsByOne.loop9 p0 i5) drawsByOne.again9) : Zig.MM drawsByOneLocals drawsByOneExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM drawsByOneLocals drawsByOneExit).run' (default : drawsByOneLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] drawsByOne.loop9 drawsByOne

structure overwritesLocals where
  i : BitVec 64
  deriving Inhabited

inductive overwritesExit where
  | ret
  | br8
  | br19
  | br17
  | br10
  | rep9

def overwrites.again9 : overwritesExit → Bool
  | .rep9 => true
  | _ => false

def overwrites.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM overwritesLocals overwritesExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure i5.len
    let i13 ← pure (i11)
    let i14 ← pure (i12)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      match ← ((do
        let i18 ← Zig.callM (draw p0 i5)
        match ← ((do
          let i20 ← pure (i18)
          let i21 ← pure (i20 == (0 : BitVec 64))
          if i21 then (do
            pure .br8)
          else (do
            pure .br19)) : Zig.MM overwritesLocals overwritesExit) with
        | .br19 => (do
          let i25 ← pure ((← get).i)
          let i26 ← Zig.add false i25 i18
          let _i27 ← modify (fun s => { s with i := i26 })
          pure .br17)
        | e => pure e) : Zig.MM overwritesLocals overwritesExit) with
      | .br17 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM overwritesLocals overwritesExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def overwrites (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (overwrites.loop9 p0 i5) overwrites.again9) : Zig.MM overwritesLocals overwritesExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM overwritesLocals overwritesExit).run' (default : overwritesLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] overwrites.loop9 overwrites

structure receiveLocals where
  deriving Inhabited

inductive receiveExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br2
  | br8
  | br20

def receive (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.load (BitVec 8) 1 p0
      let i4 ← pure (i3 == (0 : BitVec 8))
      if i4 then (do
        pure (.ret (.error "Broken" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br2)) : Zig.MM receiveLocals receiveExit) with
    | .br2 => (do
      match ← ((do
        let i9 ← pure p1.len
        let i10 ← pure (i9)
        let i11 ← pure (i10 == (0 : BitVec 64))
        if i11 then (do
          pure (.ret (.ok (0 : BitVec 64) : Except Zig.ErrName (BitVec 64))))
        else (do
          pure .br8)) : Zig.MM receiveLocals receiveExit) with
      | .br8 => (do
        let i15 ← Zig.load (BitVec 8) 1 p0
        let i16 ← Zig.sub false i15 (1 : BitVec 8)
        let _i17 ← Zig.store (α := BitVec 8) 1 p0 i16
        let i18 ← pure p1.len
        let i19 ← pure (Zig.lt false (0 : BitVec 64) i18)
        match ← ((do
          if i19 then (do
            pure .br20)
          else (do
            throw (.site receiveLocals 23 .outOfBounds))) : Zig.MM receiveLocals receiveExit) with
        | .br20 => (do
          let i25 ← Zig.callM (Zig.checkIndex p1.len (0 : BitVec 64)) >>= fun _ => pure p1.ptr
          let i26 ← Zig.load (BitVec 8) 1 p0
          let _i27 ← Zig.store (α := BitVec 8) 1 i25 i26
          pure (.ret (.ok (1 : BitVec 64) : Except Zig.ErrName (BitVec 64))))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM receiveLocals receiveExit).run' (default : receiveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] receive

structure receiveAllELocals where
  i : BitVec 64
  deriving Inhabited

inductive receiveAllEExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br19
  | br27
  | br4
  | br38
  | br13
  | br6
  | rep5

def receiveAllE.again5 : receiveAllEExit → Bool
  | .rep5 => true
  | _ => false

def receiveAllE.loop5 (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MM receiveAllELocals receiveAllEExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure p1.len
    let i9 ← pure (i7)
    let i10 ← pure (i8)
    let i11 ← pure (i9 != i10)
    if i11 then (do
      match ← ((do
        let i14 ← pure ((← get).i)
        let i15 ← pure p1.ptr
        let i16 ← Zig.callM (Zig.ptrProject i15 (·.elem 1 i14))
        let i17 ← pure p1.len
        let i18 ← pure (Zig.le false i14 i17)
        match ← ((do
          if i18 then (do
            pure .br19)
          else (do
            throw (.site receiveAllELocals 22 .outOfBounds))) : Zig.MM receiveAllELocals receiveAllEExit) with
        | .br19 => (do
          let i24 ← Zig.sub false i17 i14 (safe := false)
          let i25 ← pure p1.len
          let i26 ← pure (Zig.le false i17 i25)
          match ← ((do
            if i26 then (do
              pure .br27)
            else (do
              throw (.site receiveAllELocals 30 .outOfBounds))) : Zig.MM receiveAllELocals receiveAllEExit) with
          | .br27 => (do
            let i32 ← Zig.callM (Zig.checkSliceEnd p1.len i14 i24 0 >>= fun _ => pure (⟨i16, i24⟩ : Zig.Slice))
            let i33 ← Zig.callM (receive p0 i32)
            match i33 with
            | .error _ => (do
              let i35 ← Zig.callR (Zig.unwrapErr i33)
              let i36 ← pure ((.error i35) : Except Zig.ErrName (BitVec 64))
              pure (.ret i36))
            | .ok v34 => (do
              match ← ((do
                let i39 ← pure (v34)
                let i40 ← pure (i39 == (0 : BitVec 64))
                if i40 then (do
                  pure .br4)
                else (do
                  pure .br38)) : Zig.MM receiveAllELocals receiveAllEExit) with
              | .br38 => (do
                let i44 ← pure ((← get).i)
                let i45 ← Zig.add false i44 v34
                let _i46 ← modify (fun s => { s with i := i45 })
                pure .br13)
              | e => pure e))
          | e => pure e)
        | e => pure e) : Zig.MM receiveAllELocals receiveAllEExit) with
      | .br13 => (do
        pure .br6)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM receiveAllELocals receiveAllEExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def receiveAllE (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (receiveAllE.loop5 p0 p1) receiveAllE.again5) : Zig.MM receiveAllELocals receiveAllEExit) with
    | .br4 => (do
      let i51 ← pure ((← get).i)
      let i52 ← pure ((.ok i51) : Except Zig.ErrName (BitVec 64))
      pure (.ret i52))
    | e => pure e) : Zig.MM receiveAllELocals receiveAllEExit).run' (default : receiveAllELocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] receiveAllE.loop5 receiveAllE

structure receiveAllLocals where
  deriving Inhabited

inductive receiveAllExit where
  | ret (v : BitVec 64)
  | br3 (v : BitVec 64)

def receiveAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure p1
      let i5 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
      let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
      let i7 ← Zig.callM (receiveAllE p0 i6)
      let i8 ← pure (Zig.isNonErr i7)
      if i8 then (do
        let i10 ← Zig.callR (Zig.unwrapPayload i7)
        pure (.br3 i10))
      else (do
        let _i12 ← Zig.callR (Zig.unwrapErr i7)
        pure (.br3 (18446744073709551615 : BitVec 64)))) : Zig.MM receiveAllLocals receiveAllExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM receiveAllLocals receiveAllExit).run' (default : receiveAllLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] receiveAll

structure scribbleLocals where
  deriving Inhabited

inductive scribbleExit where
  | ret (v : BitVec 64)

def scribble (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (draw p0 p1)
    pure (.ret i2)) : Zig.MM scribbleLocals scribbleExit).run' (default : scribbleLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] scribble

structure scribbleAllLocals where
  i : BitVec 64
  deriving Inhabited

inductive scribbleAllExit where
  | ret
  | br23
  | br31
  | br8
  | br38
  | br17
  | br10
  | rep9

def scribbleAll.again9 : scribbleAllExit → Bool
  | .rep9 => true
  | _ => false

def scribbleAll.loop9 (p0 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM scribbleAllLocals scribbleAllExit := do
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
            throw (.site scribbleAllLocals 26 .outOfBounds))) : Zig.MM scribbleAllLocals scribbleAllExit) with
        | .br23 => (do
          let i28 ← Zig.sub false i21 i18 (safe := false)
          let i29 ← pure i5.len
          let i30 ← pure (Zig.le false i21 i29)
          match ← ((do
            if i30 then (do
              pure .br31)
            else (do
              throw (.site scribbleAllLocals 34 .outOfBounds))) : Zig.MM scribbleAllLocals scribbleAllExit) with
          | .br31 => (do
            let i36 ← Zig.callM (Zig.checkSliceEnd i5.len i18 i28 0 >>= fun _ => pure (⟨i20, i28⟩ : Zig.Slice))
            let i37 ← Zig.callM (scribble p0 i36)
            match ← ((do
              let i39 ← pure (i37)
              let i40 ← pure (i39 == (0 : BitVec 64))
              if i40 then (do
                pure .br8)
              else (do
                pure .br38)) : Zig.MM scribbleAllLocals scribbleAllExit) with
            | .br38 => (do
              let i44 ← pure ((← get).i)
              let i45 ← Zig.add false i44 i37
              let _i46 ← modify (fun s => { s with i := i45 })
              pure .br17)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM scribbleAllLocals scribbleAllExit) with
      | .br17 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM scribbleAllLocals scribbleAllExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def scribbleAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (scribbleAll.loop9 p0 i5) scribbleAll.again9) : Zig.MM scribbleAllLocals scribbleAllExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM scribbleAllLocals scribbleAllExit).run' (default : scribbleAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] scribbleAll.loop9 scribbleAll

end Fill