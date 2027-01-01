-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Switch

inductive Word where
  | gap
  | word
  | done
  deriving Repr, Inhabited, DecidableEq

def Word.toBits : Word → BitVec 8
  | .gap => (0 : BitVec 8)
  | .word => (1 : BitVec 8)
  | .done => (2 : BitVec 8)

def Word.tags : Zig.TagTree Word :=
  (.node (.node .nil 0 .gap .nil) 1 .word (.node .nil 2 .done .nil))

def Word.ofInt? (v : Int) : Option Word := Zig.TagTree.find? Word.tags v

def Word.isNamed (_ : Word) : Bool := true

instance : Zig.Packed Word 8 where
  toBits := Word.toBits
  ofBits b := (Word.ofInt? (Zig.val false b)).getD default
  valid b := (Word.ofInt? (Zig.val false b)).isSome

inductive Text where
  | text
  | «end»
  deriving Repr, Inhabited, DecidableEq

def Text.toBits : Text → BitVec 8
  | .text => (0 : BitVec 8)
  | .«end» => (1 : BitVec 8)

def Text.tags : Zig.TagTree Text :=
  (.node (.node .nil 0 .text .nil) 1 .«end» .nil)

def Text.ofInt? (v : Int) : Option Text := Zig.TagTree.find? Text.tags v

def Text.isNamed (_ : Text) : Bool := true

instance : Zig.Packed Text 8 where
  toBits := Text.toBits
  ofBits b := (Text.ofInt? (Zig.val false b)).getD default
  valid b := (Text.ofInt? (Zig.val false b)).isSome

inductive Sum where
  | start
  | item
  | «end»
  deriving Repr, Inhabited, DecidableEq

def Sum.toBits : Sum → BitVec 8
  | .start => (0 : BitVec 8)
  | .item => (1 : BitVec 8)
  | .«end» => (2 : BitVec 8)

def Sum.tags : Zig.TagTree Sum :=
  (.node (.node .nil 0 .start .nil) 1 .item (.node .nil 2 .«end» .nil))

def Sum.ofInt? (v : Int) : Option Sum := Zig.TagTree.find? Sum.tags v

def Sum.isNamed (_ : Sum) : Bool := true

instance : Zig.Packed Sum 8 where
  toBits := Sum.toBits
  ofBits b := (Sum.ofInt? (Zig.val false b)).getD default
  valid b := (Sum.ofInt? (Zig.val false b)).isSome

inductive Str where
  | body
  | escape
  deriving Repr, Inhabited, DecidableEq

def Str.toBits : Str → BitVec 8
  | .body => (0 : BitVec 8)
  | .escape => (1 : BitVec 8)

def Str.tags : Zig.TagTree Str :=
  (.node (.node .nil 0 .body .nil) 1 .escape .nil)

def Str.ofInt? (v : Int) : Option Str := Zig.TagTree.find? Str.tags v

def Str.isNamed (_ : Str) : Bool := true

instance : Zig.Packed Str 8 where
  toBits := Str.toBits
  ofBits b := (Str.ofInt? (Zig.val false b)).getD default
  valid b := (Str.ofInt? (Zig.val false b)).isSome

inductive Spin where
  | look
  | wait
  | done
  deriving Repr, Inhabited, DecidableEq

def Spin.toBits : Spin → BitVec 8
  | .look => (0 : BitVec 8)
  | .wait => (1 : BitVec 8)
  | .done => (2 : BitVec 8)

def Spin.tags : Zig.TagTree Spin :=
  (.node (.node .nil 0 .look .nil) 1 .wait (.node .nil 2 .done .nil))

def Spin.ofInt? (v : Int) : Option Spin := Zig.TagTree.find? Spin.tags v

def Spin.isNamed (_ : Spin) : Bool := true

instance : Zig.Packed Spin 8 where
  toBits := Spin.toBits
  ofBits b := (Spin.ofInt? (Zig.val false b)).getD default
  valid b := (Spin.ofInt? (Zig.val false b)).isSome

inductive Phase where
  | ask
  | take
  | stop
  deriving Repr, Inhabited, DecidableEq

def Phase.toBits : Phase → BitVec 8
  | .ask => (0 : BitVec 8)
  | .take => (1 : BitVec 8)
  | .stop => (2 : BitVec 8)

def Phase.tags : Zig.TagTree Phase :=
  (.node (.node .nil 0 .ask .nil) 1 .take (.node .nil 2 .stop .nil))

def Phase.ofInt? (v : Int) : Option Phase := Zig.TagTree.find? Phase.tags v

def Phase.isNamed (_ : Phase) : Bool := true

instance : Zig.Packed Phase 8 where
  toBits := Phase.toBits
  ofBits b := (Phase.ofInt? (Zig.val false b)).getD default
  valid b := (Phase.ofInt? (Zig.val false b)).isSome

inductive Lap where
  | count
  | done
  deriving Repr, Inhabited, DecidableEq

def Lap.toBits : Lap → BitVec 8
  | .count => (0 : BitVec 8)
  | .done => (1 : BitVec 8)

def Lap.tags : Zig.TagTree Lap :=
  (.node (.node .nil 0 .count .nil) 1 .done .nil)

def Lap.ofInt? (v : Int) : Option Lap := Zig.TagTree.find? Lap.tags v

def Lap.isNamed (_ : Lap) : Bool := true

instance : Zig.Packed Lap 8 where
  toBits := Lap.toBits
  ofBits b := (Lap.ofInt? (Zig.val false b)).getD default
  valid b := (Lap.ofInt? (Zig.val false b)).isSome

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure acceptsLocals where
  i : BitVec 64
  dispatchValue7 : BitVec 8
  deriving Inhabited

inductive acceptsExit where
  | ret (v : Bool)
  | br15 (v : Bool)
  | br21
  | br9
  | br42
  | br54
  | br63
  | br68
  | dispatch7 (v : BitVec 8)

def accepts.again7 : acceptsExit → Bool
  | .dispatch7 _ => true
  | _ => false

def accepts.loop7 (i4 : Zig.Slice) : Zig.MM acceptsLocals acceptsExit := do
  Zig.callM Zig.tick
  let dispatchValue := (← get).dispatchValue7
  let dispatchExit ← ((do
    if dispatchValue == (0 : BitVec 8) then (do
      match ← ((do
        let i10 ← pure ((← get).i)
        let i11 ← pure i4.len
        let i12 ← pure (i10)
        let i13 ← pure (i11)
        let i14 ← pure (Zig.ge false i12 i13)
        match ← ((do
          if i14 then (do
            pure (.br15 true))
          else (do
            let i18 ← pure ((← get).i)
            let i19 ← pure i4.len
            let i20 ← pure (Zig.lt false i18 i19)
            match ← ((do
              if i20 then (do
                pure .br21)
              else (do
                throw (.site acceptsLocals 24 .outOfBounds))) : Zig.MM acceptsLocals acceptsExit) with
            | .br21 => (do
              let i26 ← Zig.callM (Zig.checkIndex i4.len i18 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i18))
              let i27 ← pure (i26 != (97 : BitVec 8))
              pure (.br15 i27))
            | e => pure e)) : Zig.MM acceptsLocals acceptsExit) with
        | .br15 v15 => (do
          if v15 then (do
            pure (.dispatch7 (9 : BitVec 8)))
          else (do
            pure .br9))
        | e => pure e) : Zig.MM acceptsLocals acceptsExit) with
      | .br9 => (do
        let i32 ← pure ((← get).i)
        let i33 ← Zig.add false i32 (1 : BitVec 64)
        let _i34 ← modify (fun s => { s with i := i33 })
        pure (.dispatch7 (1 : BitVec 8)))
      | e => pure e)
    else (do
      if dispatchValue == (3 : BitVec 8) then (do
        let i36 ← pure ((← get).i)
        let i37 ← pure i4.len
        let i38 ← pure (i36)
        let i39 ← pure (i37)
        let i40 ← pure (i38 == i39)
        pure (.ret i40))
      else (do
        if (Zig.le false (1 : BitVec 8) dispatchValue && Zig.le false dispatchValue (2 : BitVec 8)) then (do
          match ← ((do
            let i43 ← pure ((← get).i)
            let i44 ← pure i4.len
            let i45 ← pure (i43)
            let i46 ← pure (i44)
            let i47 ← pure (Zig.ge false i45 i46)
            if i47 then (do
              pure (.dispatch7 (9 : BitVec 8)))
            else (do
              pure .br42)) : Zig.MM acceptsLocals acceptsExit) with
          | .br42 => (do
            let i51 ← pure ((← get).i)
            let i52 ← pure i4.len
            let i53 ← pure (Zig.lt false i51 i52)
            match ← ((do
              if i53 then (do
                pure .br54)
              else (do
                throw (.site acceptsLocals 57 .outOfBounds))) : Zig.MM acceptsLocals acceptsExit) with
            | .br54 => (do
              let i59 ← Zig.callM (Zig.checkIndex i4.len i51 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i51))
              let i60 ← pure ((← get).i)
              let i61 ← Zig.add false i60 (1 : BitVec 64)
              let _i62 ← modify (fun s => { s with i := i61 })
              match ← ((do
                let i64 ← pure (i59 == (98 : BitVec 8))
                if i64 then (do
                  pure (.dispatch7 (2 : BitVec 8)))
                else (do
                  pure .br63)) : Zig.MM acceptsLocals acceptsExit) with
              | .br63 => (do
                match ← ((do
                  let i69 ← pure (i59 == (99 : BitVec 8))
                  if i69 then (do
                    pure (.dispatch7 (3 : BitVec 8)))
                  else (do
                    pure .br68)) : Zig.MM acceptsLocals acceptsExit) with
                | .br68 => (do
                  pure (.dispatch7 (9 : BitVec 8)))
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        else (do
          pure (.ret false))))) : Zig.MM acceptsLocals acceptsExit)
  match dispatchExit with
  | .dispatch7 dispatchValue => do
    let _i7 ← modify fun s => { s with dispatchValue7 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def accepts (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    let _i7 ← modify fun s => { s with dispatchValue7 := (0 : BitVec 8) }
    Zig.loop (accepts.loop7 i4) accepts.again7) : Zig.MM acceptsLocals acceptsExit).run' (default : acceptsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] accepts.loop7 accepts

structure bounceLocals where
  steps : BitVec 32
  local3 : BitVec 32
  dispatchValue6 : BitVec 32
  deriving Inhabited

inductive bounceExit where
  | ret (v : BitVec 32)
  | br5
  | dispatch6 (v : BitVec 32)

def bounce.again6 : bounceExit → Bool
  | .dispatch6 _ => true
  | _ => false

def bounce.loop6  : Zig.M bounceLocals bounceExit := do
  let dispatchValue := (← get).dispatchValue6
  let dispatchExit ← ((do
    if dispatchValue == (0 : BitVec 32) then (do
      pure .br5)
    else (do
      if dispatchValue == (5 : BitVec 32) then (do
        ((do
          let _i17 ← modify (fun s => { s with local3 := (9 : BitVec 32) })
          pure (.dispatch6 (9 : BitVec 32))) : Zig.M bounceLocals bounceExit))
      else (do
        let i7 ← pure ((← get).local3)
        let i8 ← pure ((← get).steps)
        let i9 ← pure (Zig.addWrap i8 (1 : BitVec 32))
        let _i10 ← modify (fun s => { s with steps := i9 })
        let i11 ← Zig.sub false i7 (1 : BitVec 32)
        ((do
          let _i13 ← modify (fun s => { s with local3 := i11 })
          pure (.dispatch6 i11)) : Zig.M bounceLocals bounceExit)))) : Zig.M bounceLocals bounceExit)
  match dispatchExit with
  | .dispatch6 dispatchValue => do
    let _i6 ← modify fun s => { s with dispatchValue6 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def bounce (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with steps := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := p0 })
    match ← ((do
      let _i6 ← modify fun s => { s with dispatchValue6 := p0 }
      Zig.loop (bounce.loop6 ) bounce.again6) : Zig.M bounceLocals bounceExit) with
    | .br5 => (do
      let i19 ← pure ((← get).steps)
      pure (.ret i19))
    | e => pure e) : Zig.M bounceLocals bounceExit).run' (default : bounceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bounce.loop6 bounce

structure checksumLocals where
  i : BitVec 64
  sum : BitVec 8
  dispatchValue10 : Sum
  deriving Inhabited

inductive checksumExit where
  | ret (v : BitVec 8)
  | br13
  | br26
  | br32
  | br9
  | dispatch10 (v : Sum)

def checksum.again10 : checksumExit → Bool
  | .dispatch10 _ => true
  | _ => false

def checksum.loop10 (i4 : Zig.Slice) : Zig.MM checksumLocals checksumExit := do
  Zig.callM Zig.tick
  let dispatchValue := (← get).dispatchValue10
  let dispatchExit ← ((do
    match dispatchValue with
    | .start => (do
      match ← ((do
        let i14 ← pure ((← get).i)
        let i15 ← pure i4.len
        let i16 ← pure (i14)
        let i17 ← pure (i15)
        let i18 ← pure (Zig.lt false i16 i17)
        if i18 then (do
          pure (.dispatch10 Sum.item))
        else (do
          pure .br13)) : Zig.MM checksumLocals checksumExit) with
      | .br13 => (do
        pure (.dispatch10 Sum.«end»))
      | e => pure e)
    | .item => (do
      let i23 ← pure ((← get).i)
      let i24 ← pure i4.len
      let i25 ← pure (Zig.lt false i23 i24)
      match ← ((do
        if i25 then (do
          pure .br26)
        else (do
          throw (.site checksumLocals 29 .outOfBounds))) : Zig.MM checksumLocals checksumExit) with
      | .br26 => (do
        let i31 ← Zig.callM (Zig.checkIndex i4.len i23 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i23))
        match ← ((do
          let i33 ← pure (i31 == (0 : BitVec 8))
          if i33 then (do
            pure (.dispatch10 Sum.«end»))
          else (do
            pure .br32)) : Zig.MM checksumLocals checksumExit) with
        | .br32 => (do
          let i37 ← pure ((← get).sum)
          let i38 ← pure (Zig.mulWrap i37 (31 : BitVec 8))
          let i39 ← pure (Zig.addWrap i38 i31)
          let _i40 ← modify (fun s => { s with sum := i39 })
          let i41 ← pure ((← get).i)
          let i42 ← Zig.add false i41 (1 : BitVec 64)
          let _i43 ← modify (fun s => { s with i := i42 })
          pure (.dispatch10 Sum.start))
        | e => pure e)
      | e => pure e)
    | .«end» => (do
      pure .br9)) : Zig.MM checksumLocals checksumExit)
  match dispatchExit with
  | .dispatch10 dispatchValue => do
    let _i10 ← modify fun s => { s with dispatchValue10 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def checksum (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    let _i8 ← modify (fun s => { s with sum := (0 : BitVec 8) })
    match ← ((do
      let _i10 ← modify fun s => { s with dispatchValue10 := Sum.start }
      Zig.loop (checksum.loop10 i4) checksum.again10) : Zig.MM checksumLocals checksumExit) with
    | .br9 => (do
      let i46 ← pure ((← get).sum)
      pure (.ret i46))
    | e => pure e) : Zig.MM checksumLocals checksumExit).run' (default : checksumLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] checksum.loop10 checksum

structure climbLocals where
  total : BitVec 64
  local3 : BitVec 32
  dispatchValue6 : BitVec 32
  deriving Inhabited

inductive climbExit where
  | ret (v : BitVec 64)
  | br5 (v : BitVec 64)
  | dispatch6 (v : BitVec 32)

def climb.again6 : climbExit → Bool
  | .dispatch6 _ => true
  | _ => false

def climb.loop6  : Zig.M climbLocals climbExit := do
  let dispatchValue := (← get).dispatchValue6
  let dispatchExit ← ((do
    if dispatchValue == (100 : BitVec 32) then (do
      let i15 ← pure ((← get).total)
      pure (.br5 i15))
    else (do
      let i7 ← pure ((← get).local3)
      let i8 ← pure ((← get).total)
      let i9 ← pure (Zig.addWrap i8 (4 : BitVec 64))
      let _i10 ← modify (fun s => { s with total := i9 })
      let i11 ← Zig.add false i7 (1 : BitVec 32)
      ((do
        let _i13 ← modify (fun s => { s with local3 := i11 })
        pure (.dispatch6 i11)) : Zig.M climbLocals climbExit))) : Zig.M climbLocals climbExit)
  match dispatchExit with
  | .dispatch6 dispatchValue => do
    let _i6 ← modify fun s => { s with dispatchValue6 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def climb (p0 : BitVec 32) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with total := (0 : BitVec 64) })
    let _i4 ← modify (fun s => { s with local3 := p0 })
    match ← ((do
      let _i6 ← modify fun s => { s with dispatchValue6 := p0 }
      Zig.loop (climb.loop6 ) climb.again6) : Zig.M climbLocals climbExit) with
    | .br5 v5 => (do
      pure (.ret v5))
    | e => pure e) : Zig.M climbLocals climbExit).run' (default : climbLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] climb.loop6 climb

structure doubleLocals where
  left : BitVec 32
  sum : BitVec 32
  dispatchValue5 : Phase
  deriving Inhabited

inductive doubleExit where
  | ret (v : BitVec 32)
  | br8
  | dispatch5 (v : Phase)

def double.again5 : doubleExit → Bool
  | .dispatch5 _ => true
  | _ => false

def double.loop5  : Zig.M doubleLocals doubleExit := do
  let dispatchValue := (← get).dispatchValue5
  let dispatchExit ← ((do
    match dispatchValue with
    | .ask => (do
      match ← ((do
        let i9 ← pure ((← get).left)
        let i10 ← pure (i9 == (0 : BitVec 32))
        if i10 then (do
          pure (.dispatch5 Phase.stop))
        else (do
          pure .br8)) : Zig.M doubleLocals doubleExit) with
      | .br8 => (do
        pure (.dispatch5 Phase.take))
      | e => pure e)
    | .take => (do
      let i15 ← pure ((← get).left)
      let i16 ← Zig.sub false i15 (1 : BitVec 32)
      let _i17 ← modify (fun s => { s with left := i16 })
      let i18 ← pure ((← get).sum)
      let i19 ← pure (Zig.addWrap i18 (2 : BitVec 32))
      let _i20 ← modify (fun s => { s with sum := i19 })
      pure (.dispatch5 Phase.ask))
    | .stop => (do
      let i22 ← pure ((← get).sum)
      pure (.ret i22))) : Zig.M doubleLocals doubleExit)
  match dispatchExit with
  | .dispatch5 dispatchValue => do
    let _i5 ← modify fun s => { s with dispatchValue5 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def double (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with left := p0 })
    let _i4 ← modify (fun s => { s with sum := (0 : BitVec 32) })
    let _i5 ← modify fun s => { s with dispatchValue5 := Phase.ask }
    Zig.loop (double.loop5 ) double.again5) : Zig.M doubleLocals doubleExit).run' (default : doubleLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] double.loop5 double

structure followLocals where
  i : BitVec 64
  count : BitVec 32
  dispatchValue10 : BitVec 8
  deriving Inhabited

inductive followExit where
  | ret (v : BitVec 32)
  | br9
  | br11
  | br23
  | dispatch10 (v : BitVec 8)

def follow.again10 : followExit → Bool
  | .dispatch10 _ => true
  | _ => false

def follow.loop10 (i4 : Zig.Slice) : Zig.MM followLocals followExit := do
  Zig.callM Zig.tick
  let dispatchValue := (← get).dispatchValue10
  let dispatchExit ← ((do
    if dispatchValue == (0 : BitVec 8) then (do
      pure .br9)
    else (do
      match ← ((do
        let i12 ← pure ((← get).i)
        let i13 ← pure i4.len
        let i14 ← pure (i12)
        let i15 ← pure (i13)
        let i16 ← pure (i14 == i15)
        if i16 then (do
          pure (.dispatch10 (0 : BitVec 8)))
        else (do
          pure .br11)) : Zig.MM followLocals followExit) with
      | .br11 => (do
        let i20 ← pure ((← get).i)
        let i21 ← pure i4.len
        let i22 ← pure (Zig.lt false i20 i21)
        match ← ((do
          if i22 then (do
            pure .br23)
          else (do
            throw (.site followLocals 26 .outOfBounds))) : Zig.MM followLocals followExit) with
        | .br23 => (do
          let i28 ← Zig.callM (Zig.checkIndex i4.len i20 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i20))
          let i29 ← pure ((← get).i)
          let i30 ← Zig.add false i29 (1 : BitVec 64)
          let _i31 ← modify (fun s => { s with i := i30 })
          let i32 ← pure ((← get).count)
          let i33 ← pure (Zig.addWrap i32 (1 : BitVec 32))
          let _i34 ← modify (fun s => { s with count := i33 })
          pure (.dispatch10 i28))
        | e => pure e)
      | e => pure e)) : Zig.MM followLocals followExit)
  match dispatchExit with
  | .dispatch10 dispatchValue => do
    let _i10 ← modify fun s => { s with dispatchValue10 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def follow (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    let _i8 ← modify (fun s => { s with count := (0 : BitVec 32) })
    match ← ((do
      let _i10 ← modify fun s => { s with dispatchValue10 := (1 : BitVec 8) }
      Zig.loop (follow.loop10 i4) follow.again10) : Zig.MM followLocals followExit) with
    | .br9 => (do
      let i37 ← pure ((← get).count)
      pure (.ret i37))
    | e => pure e) : Zig.MM followLocals followExit).run' (default : followLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] follow.loop10 follow

structure halveLocals where
  steps : BitVec 32
  local3 : BitVec 32
  dispatchValue6 : BitVec 32
  deriving Inhabited

inductive halveExit where
  | ret (v : BitVec 32)
  | br5
  | dispatch6 (v : BitVec 32)

def halve.again6 : halveExit → Bool
  | .dispatch6 _ => true
  | _ => false

def halve.loop6  : Zig.M halveLocals halveExit := do
  let dispatchValue := (← get).dispatchValue6
  let dispatchExit ← ((do
    if dispatchValue == (0 : BitVec 32) then (do
      pure .br5)
    else (do
      let i7 ← pure ((← get).local3)
      let i8 ← pure ((← get).steps)
      let i9 ← pure (Zig.addWrap i8 (1 : BitVec 32))
      let _i10 ← modify (fun s => { s with steps := i9 })
      let i11 ← Zig.divTrunc false i7 (2 : BitVec 32)
      ((do
        let _i13 ← modify (fun s => { s with local3 := i11 })
        pure (.dispatch6 i11)) : Zig.M halveLocals halveExit))) : Zig.M halveLocals halveExit)
  match dispatchExit with
  | .dispatch6 dispatchValue => do
    let _i6 ← modify fun s => { s with dispatchValue6 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def halve (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with steps := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := p0 })
    match ← ((do
      let _i6 ← modify fun s => { s with dispatchValue6 := p0 }
      Zig.loop (halve.loop6 ) halve.again6) : Zig.M halveLocals halveExit) with
    | .br5 => (do
      let i16 ← pure ((← get).steps)
      pure (.ret i16))
    | e => pure e) : Zig.M halveLocals halveExit).run' (default : halveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] halve.loop6 halve

structure lapsLocals where
  remaining : BitVec 8
  acc : BitVec 8
  dispatchValue5 : Lap
  dispatchValue9 : BitVec 8
  deriving Inhabited

inductive lapsExit where
  | ret (v : BitVec 8)
  | dispatch5 (v : Lap)
  | dispatch9 (v : BitVec 8)

def laps.again9 : lapsExit → Bool
  | .dispatch9 _ => true
  | _ => false

def laps.again5 : lapsExit → Bool
  | .dispatch5 _ => true
  | _ => false

def laps.loop9  : Zig.M lapsLocals lapsExit := do
  let dispatchValue := (← get).dispatchValue9
  let dispatchExit ← ((do
    if dispatchValue == (0 : BitVec 8) then (do
      pure (.dispatch5 Lap.done))
    else (do
      let i10 ← pure ((← get).remaining)
      let i11 ← pure (Zig.subWrap i10 (1 : BitVec 8))
      let _i12 ← modify (fun s => { s with remaining := i11 })
      let i13 ← pure ((← get).acc)
      let i14 ← pure (Zig.addWrap i13 (2 : BitVec 8))
      let _i15 ← modify (fun s => { s with acc := i14 })
      let i16 ← pure ((← get).remaining)
      pure (.dispatch9 i16))) : Zig.M lapsLocals lapsExit)
  match dispatchExit with
  | .dispatch9 dispatchValue => do
    let _i9 ← modify fun s => { s with dispatchValue9 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def laps.loop5  : Zig.M lapsLocals lapsExit := do
  let dispatchValue := (← get).dispatchValue5
  let dispatchExit ← ((do
    match dispatchValue with
    | .count => (do
      let i8 ← pure ((← get).remaining)
      let _i9 ← modify fun s => { s with dispatchValue9 := i8 }
      Zig.loop (laps.loop9 ) laps.again9)
    | .done => (do
      let i19 ← pure ((← get).acc)
      pure (.ret i19))) : Zig.M lapsLocals lapsExit)
  match dispatchExit with
  | .dispatch5 dispatchValue => do
    let _i5 ← modify fun s => { s with dispatchValue5 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def laps (p0 : BitVec 8) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with remaining := p0 })
    let _i4 ← modify (fun s => { s with acc := (0 : BitVec 8) })
    let _i5 ← modify fun s => { s with dispatchValue5 := Lap.count }
    Zig.loop (laps.loop5 ) laps.again5) : Zig.M lapsLocals lapsExit).run' (default : lapsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] laps.loop9 laps.loop5 laps

structure spinLocals where
  i : BitVec 64
  dispatchValue8 : Spin
  deriving Inhabited

inductive spinExit where
  | ret (v : BitVec 64)
  | br11
  | br24
  | br20
  | br7
  | dispatch8 (v : Spin)

def spin.again8 : spinExit → Bool
  | .dispatch8 _ => true
  | _ => false

def spin.loop8 (i4 : Zig.Slice) : Zig.MM spinLocals spinExit := do
  Zig.callM Zig.tick
  let dispatchValue := (← get).dispatchValue8
  let dispatchExit ← ((do
    match dispatchValue with
    | .look => (do
      match ← ((do
        let i12 ← pure ((← get).i)
        let i13 ← pure i4.len
        let i14 ← pure (i12)
        let i15 ← pure (i13)
        let i16 ← pure (i14 == i15)
        if i16 then (do
          pure (.dispatch8 Spin.done))
        else (do
          pure .br11)) : Zig.MM spinLocals spinExit) with
      | .br11 => (do
        match ← ((do
          let i21 ← pure ((← get).i)
          let i22 ← pure i4.len
          let i23 ← pure (Zig.lt false i21 i22)
          match ← ((do
            if i23 then (do
              pure .br24)
            else (do
              throw (.site spinLocals 27 .outOfBounds))) : Zig.MM spinLocals spinExit) with
          | .br24 => (do
            let i29 ← Zig.callM (Zig.checkIndex i4.len i21 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i21))
            let i30 ← pure (i29 == (120 : BitVec 8))
            if i30 then (do
              pure (.dispatch8 Spin.wait))
            else (do
              pure .br20))
          | e => pure e) : Zig.MM spinLocals spinExit) with
        | .br20 => (do
          let i34 ← pure ((← get).i)
          let i35 ← Zig.add false i34 (1 : BitVec 64)
          let _i36 ← modify (fun s => { s with i := i35 })
          pure (.dispatch8 Spin.look))
        | e => pure e)
      | e => pure e)
    | .wait => (do
      pure (.dispatch8 Spin.look))
    | .done => (do
      pure .br7)) : Zig.MM spinLocals spinExit)
  match dispatchExit with
  | .dispatch8 dispatchValue => do
    let _i8 ← modify fun s => { s with dispatchValue8 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def spin (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      let _i8 ← modify fun s => { s with dispatchValue8 := Spin.look }
      Zig.loop (spin.loop8 i4) spin.again8) : Zig.MM spinLocals spinExit) with
    | .br7 => (do
      let i40 ← pure ((← get).i)
      pure (.ret i40))
    | e => pure e) : Zig.MM spinLocals spinExit).run' (default : spinLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] spin.loop8 spin

structure stringsLocals where
  i : BitVec 64
  count : BitVec 32
  dispatchValue10 : Text
  dispatchValue39 : Str
  deriving Inhabited

inductive stringsExit where
  | ret (v : BitVec 32)
  | br13
  | br25
  | br34
  | br42
  | br54
  | br63
  | br68
  | br77
  | br9
  | dispatch10 (v : Text)
  | dispatch39 (v : Str)

def strings.again39 : stringsExit → Bool
  | .dispatch39 _ => true
  | _ => false

def strings.again10 : stringsExit → Bool
  | .dispatch10 _ => true
  | _ => false

def strings.loop39 (i4 : Zig.Slice) : Zig.MM stringsLocals stringsExit := do
  Zig.callM Zig.tick
  let dispatchValue := (← get).dispatchValue39
  let dispatchExit ← ((do
    match dispatchValue with
    | .body => (do
      match ← ((do
        let i43 ← pure ((← get).i)
        let i44 ← pure i4.len
        let i45 ← pure (i43)
        let i46 ← pure (i44)
        let i47 ← pure (i45 == i46)
        if i47 then (do
          pure (.dispatch10 Text.«end»))
        else (do
          pure .br42)) : Zig.MM stringsLocals stringsExit) with
      | .br42 => (do
        let i51 ← pure ((← get).i)
        let i52 ← pure i4.len
        let i53 ← pure (Zig.lt false i51 i52)
        match ← ((do
          if i53 then (do
            pure .br54)
          else (do
            throw (.site stringsLocals 57 .outOfBounds))) : Zig.MM stringsLocals stringsExit) with
        | .br54 => (do
          let i59 ← Zig.callM (Zig.checkIndex i4.len i51 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i51))
          let i60 ← pure ((← get).i)
          let i61 ← Zig.add false i60 (1 : BitVec 64)
          let _i62 ← modify (fun s => { s with i := i61 })
          match ← ((do
            let i64 ← pure (i59 == (92 : BitVec 8))
            if i64 then (do
              pure (.dispatch39 Str.escape))
            else (do
              pure .br63)) : Zig.MM stringsLocals stringsExit) with
          | .br63 => (do
            match ← ((do
              let i69 ← pure (i59 != (34 : BitVec 8))
              if i69 then (do
                pure (.dispatch39 Str.body))
              else (do
                pure .br68)) : Zig.MM stringsLocals stringsExit) with
            | .br68 => (do
              let i73 ← pure ((← get).count)
              let i74 ← Zig.add false i73 (1 : BitVec 32)
              let _i75 ← modify (fun s => { s with count := i74 })
              pure (.dispatch10 Text.text))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | .escape => (do
      match ← ((do
        let i78 ← pure ((← get).i)
        let i79 ← pure i4.len
        let i80 ← pure (i78)
        let i81 ← pure (i79)
        let i82 ← pure (i80 == i81)
        if i82 then (do
          pure (.dispatch10 Text.«end»))
        else (do
          pure .br77)) : Zig.MM stringsLocals stringsExit) with
      | .br77 => (do
        let i86 ← pure ((← get).i)
        let i87 ← Zig.add false i86 (1 : BitVec 64)
        let _i88 ← modify (fun s => { s with i := i87 })
        pure (.dispatch39 Str.body))
      | e => pure e)) : Zig.MM stringsLocals stringsExit)
  match dispatchExit with
  | .dispatch39 dispatchValue => do
    let _i39 ← modify fun s => { s with dispatchValue39 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def strings.loop10 (i4 : Zig.Slice) : Zig.MM stringsLocals stringsExit := do
  Zig.callM Zig.tick
  let dispatchValue := (← get).dispatchValue10
  let dispatchExit ← ((do
    match dispatchValue with
    | .text => (do
      match ← ((do
        let i14 ← pure ((← get).i)
        let i15 ← pure i4.len
        let i16 ← pure (i14)
        let i17 ← pure (i15)
        let i18 ← pure (i16 == i17)
        if i18 then (do
          pure (.dispatch10 Text.«end»))
        else (do
          pure .br13)) : Zig.MM stringsLocals stringsExit) with
      | .br13 => (do
        let i22 ← pure ((← get).i)
        let i23 ← pure i4.len
        let i24 ← pure (Zig.lt false i22 i23)
        match ← ((do
          if i24 then (do
            pure .br25)
          else (do
            throw (.site stringsLocals 28 .outOfBounds))) : Zig.MM stringsLocals stringsExit) with
        | .br25 => (do
          let i30 ← Zig.callM (Zig.checkIndex i4.len i22 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i22))
          let i31 ← pure ((← get).i)
          let i32 ← Zig.add false i31 (1 : BitVec 64)
          let _i33 ← modify (fun s => { s with i := i32 })
          match ← ((do
            let i35 ← pure (i30 != (34 : BitVec 8))
            if i35 then (do
              pure (.dispatch10 Text.text))
            else (do
              pure .br34)) : Zig.MM stringsLocals stringsExit) with
          | .br34 => (do
            let _i39 ← modify fun s => { s with dispatchValue39 := Str.body }
            Zig.loop (strings.loop39 i4) strings.again39)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | .«end» => (do
      pure .br9)) : Zig.MM stringsLocals stringsExit)
  match dispatchExit with
  | .dispatch10 dispatchValue => do
    let _i10 ← modify fun s => { s with dispatchValue10 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def strings (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    let _i8 ← modify (fun s => { s with count := (0 : BitVec 32) })
    match ← ((do
      let _i10 ← modify fun s => { s with dispatchValue10 := Text.text }
      Zig.loop (strings.loop10 i4) strings.again10) : Zig.MM stringsLocals stringsExit) with
    | .br9 => (do
      let i91 ← pure ((← get).count)
      pure (.ret i91))
    | e => pure e) : Zig.MM stringsLocals stringsExit).run' (default : stringsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] strings.loop39 strings.loop10 strings

structure thriceLocals where
  total : BitVec 32
  local3 : BitVec 16
  dispatchValue6 : BitVec 16
  deriving Inhabited

inductive thriceExit where
  | ret (v : BitVec 32)
  | br5
  | dispatch6 (v : BitVec 16)

def thrice.again6 : thriceExit → Bool
  | .dispatch6 _ => true
  | _ => false

def thrice.loop6  : Zig.M thriceLocals thriceExit := do
  let dispatchValue := (← get).dispatchValue6
  let dispatchExit ← ((do
    if dispatchValue == (0 : BitVec 16) then (do
      pure .br5)
    else (do
      let i7 ← pure ((← get).local3)
      let i8 ← pure ((← get).total)
      let i9 ← pure (Zig.addWrap i8 (3 : BitVec 32))
      let _i10 ← modify (fun s => { s with total := i9 })
      let i11 ← Zig.sub false i7 (1 : BitVec 16)
      ((do
        let _i13 ← modify (fun s => { s with local3 := i11 })
        pure (.dispatch6 i11)) : Zig.M thriceLocals thriceExit))) : Zig.M thriceLocals thriceExit)
  match dispatchExit with
  | .dispatch6 dispatchValue => do
    let _i6 ← modify fun s => { s with dispatchValue6 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def thrice (p0 : BitVec 16) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with total := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := p0 })
    match ← ((do
      let _i6 ← modify fun s => { s with dispatchValue6 := p0 }
      Zig.loop (thrice.loop6 ) thrice.again6) : Zig.M thriceLocals thriceExit) with
    | .br5 => (do
      let i16 ← pure ((← get).total)
      pure (.ret i16))
    | e => pure e) : Zig.M thriceLocals thriceExit).run' (default : thriceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] thrice.loop6 thrice

structure wordsLocals where
  i : BitVec 64
  count : BitVec 32
  dispatchValue10 : Word
  deriving Inhabited

inductive wordsExit where
  | ret (v : BitVec 32)
  | br13
  | br25
  | br34
  | br54
  | br49 (v : Bool)
  | br43
  | br9
  | dispatch10 (v : Word)

def words.again10 : wordsExit → Bool
  | .dispatch10 _ => true
  | _ => false

def words.loop10 (i4 : Zig.Slice) : Zig.MM wordsLocals wordsExit := do
  Zig.callM Zig.tick
  let dispatchValue := (← get).dispatchValue10
  let dispatchExit ← ((do
    match dispatchValue with
    | .gap => (do
      match ← ((do
        let i14 ← pure ((← get).i)
        let i15 ← pure i4.len
        let i16 ← pure (i14)
        let i17 ← pure (i15)
        let i18 ← pure (i16 == i17)
        if i18 then (do
          pure (.dispatch10 Word.done))
        else (do
          pure .br13)) : Zig.MM wordsLocals wordsExit) with
      | .br13 => (do
        let i22 ← pure ((← get).i)
        let i23 ← pure i4.len
        let i24 ← pure (Zig.lt false i22 i23)
        match ← ((do
          if i24 then (do
            pure .br25)
          else (do
            throw (.site wordsLocals 28 .outOfBounds))) : Zig.MM wordsLocals wordsExit) with
        | .br25 => (do
          let i30 ← Zig.callM (Zig.checkIndex i4.len i22 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i22))
          let i31 ← pure ((← get).i)
          let i32 ← Zig.add false i31 (1 : BitVec 64)
          let _i33 ← modify (fun s => { s with i := i32 })
          match ← ((do
            let i35 ← pure (i30 == (32 : BitVec 8))
            if i35 then (do
              pure (.dispatch10 Word.gap))
            else (do
              pure .br34)) : Zig.MM wordsLocals wordsExit) with
          | .br34 => (do
            let i39 ← pure ((← get).count)
            let i40 ← pure (Zig.addWrap i39 (1 : BitVec 32))
            let _i41 ← modify (fun s => { s with count := i40 })
            pure (.dispatch10 Word.word))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | .word => (do
      match ← ((do
        let i44 ← pure ((← get).i)
        let i45 ← pure i4.len
        let i46 ← pure (i44)
        let i47 ← pure (i45)
        let i48 ← pure (Zig.lt false i46 i47)
        match ← ((do
          if i48 then (do
            let i51 ← pure ((← get).i)
            let i52 ← pure i4.len
            let i53 ← pure (Zig.lt false i51 i52)
            match ← ((do
              if i53 then (do
                pure .br54)
              else (do
                throw (.site wordsLocals 57 .outOfBounds))) : Zig.MM wordsLocals wordsExit) with
            | .br54 => (do
              let i59 ← Zig.callM (Zig.checkIndex i4.len i51 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i51))
              let i60 ← pure (i59 != (32 : BitVec 8))
              pure (.br49 i60))
            | e => pure e)
          else (do
            pure (.br49 false))) : Zig.MM wordsLocals wordsExit) with
        | .br49 v49 => (do
          if v49 then (do
            let i64 ← pure ((← get).i)
            let i65 ← Zig.add false i64 (1 : BitVec 64)
            let _i66 ← modify (fun s => { s with i := i65 })
            pure (.dispatch10 Word.word))
          else (do
            pure .br43))
        | e => pure e) : Zig.MM wordsLocals wordsExit) with
      | .br43 => (do
        pure (.dispatch10 Word.gap))
      | e => pure e)
    | .done => (do
      pure .br9)) : Zig.MM wordsLocals wordsExit)
  match dispatchExit with
  | .dispatch10 dispatchValue => do
    let _i10 ← modify fun s => { s with dispatchValue10 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def words (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    let _i8 ← modify (fun s => { s with count := (0 : BitVec 32) })
    match ← ((do
      let _i10 ← modify fun s => { s with dispatchValue10 := Word.gap }
      Zig.loop (words.loop10 i4) words.again10) : Zig.MM wordsLocals wordsExit) with
    | .br9 => (do
      let i71 ← pure ((← get).count)
      pure (.ret i71))
    | e => pure e) : Zig.MM wordsLocals wordsExit).run' (default : wordsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] words.loop10 words

end Switch