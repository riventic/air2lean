-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Keep

structure Node where
  next : Option (Zig.Ptr)
  val : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Node :=
  Zig.Enc.record 16 8 (fun (v : Node) => (v.next, v.val)) (fun t => ({ next := t.1, val := t.2 } : Node)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 32))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure aboveLocals where
  kept : Option (Zig.Ptr)
  sum : BitVec 32
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive aboveExit where
  | ret (v : BitVec 32)
  | br16
  | br11
  | br9
  | rep10

def above.again10 : aboveExit → Bool
  | .rep10 => true
  | _ => false

def above.loop10 (p1 : BitVec 32) : Zig.MM aboveLocals aboveExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).it)
    let i13 ← Zig.callR (Zig.optPtrIsSome i12)
    if i13 then (do
      let i15 ← Zig.optPayload i12
      match ← ((do
        let i17 ← Zig.callM (Zig.ptrProject i15 (·.add 8))
        let i18 ← Zig.load (BitVec 32) 4 i17
        let i19 ← pure (Zig.ge false i18 p1)
        if i19 then (do
          let i21 ← pure ((← get).sum)
          let i22 ← Zig.callM (Zig.ptrProject i15 (·.add 8))
          let i23 ← Zig.load (BitVec 32) 4 i22
          let i24 ← Zig.add false i21 i23
          let _i25 ← modify (fun s => { s with sum := i24 })
          let i26 ← pure (some i15)
          let _i27 ← modify (fun s => { s with kept := i26 })
          pure .br16)
        else (do
          pure .br16)) : Zig.MM aboveLocals aboveExit) with
      | .br16 => (do
        let i30 ← pure i15
        let i31 ← Zig.load (Option (Zig.Ptr)) 8 i30
        let _i32 ← modify (fun s => { s with it := i31 })
        pure .br11)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM aboveLocals aboveExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def above (p0 : Option (Zig.Ptr)) (p1 : BitVec 32) (p2 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with kept := none })
    let _i6 ← modify (fun s => { s with sum := (0 : BitVec 32) })
    let _i8 ← modify (fun s => { s with it := p0 })
    match ← ((do
      Zig.loop (above.loop10 p1) above.again10) : Zig.MM aboveLocals aboveExit) with
    | .br9 => (do
      let i36 ← pure ((← get).kept)
      let _i37 ← Zig.store (α := Option (Zig.Ptr)) 8 p2 i36
      let i38 ← pure ((← get).sum)
      pure (.ret i38))
    | e => pure e) : Zig.MM aboveLocals aboveExit).run' (default : aboveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] above.loop10 above

structure everyOtherLocals where
  found : Option (Zig.Ptr)
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive everyOtherExit where
  | ret (v : Option (Zig.Ptr))
  | br14 (v : Option (Zig.Ptr))
  | br7
  | br5
  | rep6

def everyOther.again6 : everyOtherExit → Bool
  | .rep6 => true
  | _ => false

def everyOther.loop6  : Zig.MM everyOtherLocals everyOtherExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).it)
    let i9 ← Zig.callR (Zig.optPtrIsSome i8)
    if i9 then (do
      let i11 ← Zig.optPayload i8
      let i12 ← pure (some i11)
      let _i13 ← modify (fun s => { s with found := i12 })
      match ← ((do
        let i15 ← pure i11
        let i16 ← Zig.load (Option (Zig.Ptr)) 8 i15
        let i17 ← Zig.callR (Zig.optPtrIsSome i16)
        if i17 then (do
          let i19 ← Zig.optPayload i16
          let i20 ← pure i19
          let i21 ← Zig.load (Option (Zig.Ptr)) 8 i20
          pure (.br14 i21))
        else (do
          pure (.br14 none))) : Zig.MM everyOtherLocals everyOtherExit) with
      | .br14 v14 => (do
        let _i24 ← modify (fun s => { s with it := v14 })
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM everyOtherLocals everyOtherExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def everyOther (p0 : Option (Zig.Ptr)) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with found := none })
    let _i4 ← modify (fun s => { s with it := p0 })
    match ← ((do
      Zig.loop (everyOther.loop6 ) everyOther.again6) : Zig.MM everyOtherLocals everyOtherExit) with
    | .br5 => (do
      let i28 ← pure ((← get).found)
      pure (.ret i28))
    | e => pure e) : Zig.MM everyOtherLocals everyOtherExit).run' (default : everyOtherLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] everyOther.loop6 everyOther

structure findLocals where
  before : Option (Zig.Ptr)
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive findExit where
  | ret (v : Option (Zig.Ptr))
  | br13
  | br8
  | br6
  | rep7

def find.again7 : findExit → Bool
  | .rep7 => true
  | _ => false

def find.loop7 (p1 : BitVec 32) : Zig.MM findLocals findExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).it)
    let i10 ← Zig.callR (Zig.optPtrIsSome i9)
    if i10 then (do
      let i12 ← Zig.optPayload i9
      match ← ((do
        let i14 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
        let i15 ← Zig.load (BitVec 32) 4 i14
        let i16 ← pure (i15 == p1)
        if i16 then (do
          let i18 ← pure ((← get).before)
          pure (.ret i18))
        else (do
          pure .br13)) : Zig.MM findLocals findExit) with
      | .br13 => (do
        let i21 ← pure (some i12)
        let _i22 ← modify (fun s => { s with before := i21 })
        let i23 ← pure i12
        let i24 ← Zig.load (Option (Zig.Ptr)) 8 i23
        let _i25 ← modify (fun s => { s with it := i24 })
        pure .br8)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM findLocals findExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def find (p0 : Option (Zig.Ptr)) (p1 : BitVec 32) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with before := none })
    let _i5 ← modify (fun s => { s with it := p0 })
    match ← ((do
      Zig.loop (find.loop7 p1) find.again7) : Zig.MM findLocals findExit) with
    | .br6 => (do
      pure (.ret none))
    | e => pure e) : Zig.MM findLocals findExit).run' (default : findLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] find.loop7 find

structure largestLocals where
  best : Option (Zig.Ptr)
  max : BitVec 32
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive largestExit where
  | ret (v : Option (Zig.Ptr))
  | br17 (v : Bool)
  | br14
  | br9
  | br7
  | rep8

def largest.again8 : largestExit → Bool
  | .rep8 => true
  | _ => false

def largest.loop8  : Zig.MM largestLocals largestExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).it)
    let i11 ← Zig.callR (Zig.optPtrIsSome i10)
    if i11 then (do
      let i13 ← Zig.optPayload i10
      match ← ((do
        let i15 ← pure ((← get).best)
        let i16 ← Zig.callR (Zig.optPtrIsNull i15)
        match ← ((do
          if i16 then (do
            pure (.br17 true))
          else (do
            let i20 ← Zig.callM (Zig.ptrProject i13 (·.add 8))
            let i21 ← Zig.load (BitVec 32) 4 i20
            let i22 ← pure ((← get).max)
            let i23 ← pure (Zig.gt false i21 i22)
            pure (.br17 i23))) : Zig.MM largestLocals largestExit) with
        | .br17 v17 => (do
          if v17 then (do
            let i26 ← pure (some i13)
            let _i27 ← modify (fun s => { s with best := i26 })
            let i28 ← Zig.callM (Zig.ptrProject i13 (·.add 8))
            let i29 ← Zig.load (BitVec 32) 4 i28
            let _i30 ← modify (fun s => { s with max := i29 })
            pure .br14)
          else (do
            pure .br14))
        | e => pure e) : Zig.MM largestLocals largestExit) with
      | .br14 => (do
        let i33 ← pure i13
        let i34 ← Zig.load (Option (Zig.Ptr)) 8 i33
        let _i35 ← modify (fun s => { s with it := i34 })
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM largestLocals largestExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def largest (p0 : Option (Zig.Ptr)) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with best := none })
    let _i4 ← modify (fun s => { s with max := (0 : BitVec 32) })
    let _i6 ← modify (fun s => { s with it := p0 })
    match ← ((do
      Zig.loop (largest.loop8 ) largest.again8) : Zig.MM largestLocals largestExit) with
    | .br7 => (do
      let i39 ← pure ((← get).best)
      pure (.ret i39))
    | e => pure e) : Zig.MM largestLocals largestExit).run' (default : largestLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] largest.loop8 largest

structure lastLocals where
  found : Option (Zig.Ptr)
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive lastExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br5
  | rep6

def last.again6 : lastExit → Bool
  | .rep6 => true
  | _ => false

def last.loop6  : Zig.MM lastLocals lastExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).it)
    let i9 ← Zig.callR (Zig.optPtrIsSome i8)
    if i9 then (do
      let i11 ← Zig.optPayload i8
      let i12 ← pure (some i11)
      let _i13 ← modify (fun s => { s with found := i12 })
      let i14 ← pure i11
      let i15 ← Zig.load (Option (Zig.Ptr)) 8 i14
      let _i16 ← modify (fun s => { s with it := i15 })
      pure .br7)
    else (do
      pure .br5)) : Zig.MM lastLocals lastExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def last (p0 : Option (Zig.Ptr)) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with found := none })
    let _i4 ← modify (fun s => { s with it := p0 })
    match ← ((do
      Zig.loop (last.loop6 ) last.again6) : Zig.MM lastLocals lastExit) with
    | .br5 => (do
      let i20 ← pure ((← get).found)
      pure (.ret i20))
    | e => pure e) : Zig.MM lastLocals lastExit).run' (default : lastLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] last.loop6 last

structure smallestLocals where
  best : Option (Zig.Ptr)
  best_prev : Option (Zig.Ptr)
  best_val : BitVec 32
  before : Option (Zig.Ptr)
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive smallestExit where
  | ret (v : Option (Zig.Ptr))
  | br24 (v : Bool)
  | br20
  | br15
  | br13
  | rep14

def smallest.again14 : smallestExit → Bool
  | .rep14 => true
  | _ => false

def smallest.loop14 (p1 : BitVec 32) : Zig.MM smallestLocals smallestExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i16 ← pure ((← get).it)
    let i17 ← Zig.callR (Zig.optPtrIsSome i16)
    if i17 then (do
      let i19 ← Zig.optPayload i16
      match ← ((do
        let i21 ← Zig.callM (Zig.ptrProject i19 (·.add 8))
        let i22 ← Zig.load (BitVec 32) 4 i21
        let i23 ← pure (Zig.ge false i22 p1)
        match ← ((do
          if i23 then (do
            let i26 ← Zig.callM (Zig.ptrProject i19 (·.add 8))
            let i27 ← Zig.load (BitVec 32) 4 i26
            let i28 ← pure ((← get).best_val)
            let i29 ← pure (Zig.le false i27 i28)
            pure (.br24 i29))
          else (do
            pure (.br24 false))) : Zig.MM smallestLocals smallestExit) with
        | .br24 v24 => (do
          if v24 then (do
            let i33 ← pure (some i19)
            let _i34 ← modify (fun s => { s with best := i33 })
            let i35 ← pure ((← get).before)
            let _i36 ← modify (fun s => { s with best_prev := i35 })
            let i37 ← Zig.callM (Zig.ptrProject i19 (·.add 8))
            let i38 ← Zig.load (BitVec 32) 4 i37
            let _i39 ← modify (fun s => { s with best_val := i38 })
            pure .br20)
          else (do
            pure .br20))
        | e => pure e) : Zig.MM smallestLocals smallestExit) with
      | .br20 => (do
        let i42 ← pure (some i19)
        let _i43 ← modify (fun s => { s with before := i42 })
        let i44 ← pure i19
        let i45 ← Zig.load (Option (Zig.Ptr)) 8 i44
        let _i46 ← modify (fun s => { s with it := i45 })
        pure .br15)
      | e => pure e)
    else (do
      pure .br13)) : Zig.MM smallestLocals smallestExit) with
  | .br15 => (do
    pure .rep14)
  | e => pure e

def smallest (p0 : Option (Zig.Ptr)) (p1 : BitVec 32) (p2 : Zig.Ptr) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with best := none })
    let _i6 ← modify (fun s => { s with best_prev := none })
    let _i8 ← modify (fun s => { s with best_val := (4294967295 : BitVec 32) })
    let _i10 ← modify (fun s => { s with before := none })
    let _i12 ← modify (fun s => { s with it := p0 })
    match ← ((do
      Zig.loop (smallest.loop14 p1) smallest.again14) : Zig.MM smallestLocals smallestExit) with
    | .br13 => (do
      let i50 ← pure ((← get).best_prev)
      let _i51 ← Zig.store (α := Option (Zig.Ptr)) 8 p2 i50
      let i52 ← pure ((← get).best)
      pure (.ret i52))
    | e => pure e) : Zig.MM smallestLocals smallestExit).run' (default : smallestLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] smallest.loop14 smallest

structure takeLocals where
  prev : Zig.Ptr
  deriving Inhabited

inductive takeExit where
  | ret (v : Option (Zig.Ptr))
  | br4 (v : Zig.Ptr)
  | br12

def take (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Option (Zig.Ptr)) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).prev
    let _i3 ← Zig.store (α := Option (Zig.Ptr)) 8 i2 none
    match ← ((do
      let i5 ← Zig.load (Option (Zig.Ptr)) 8 p0
      let i6 ← Zig.callM (smallest i5 p1 i2)
      let i7 ← Zig.callR (Zig.optPtrIsSome i6)
      if i7 then (do
        let i9 ← Zig.optPayload i6
        pure (.br4 i9))
      else (do
        pure (.ret none))) : Zig.MM takeLocals takeExit) with
    | .br4 v4 => (do
      match ← ((do
        let i13 ← Zig.load (Option (Zig.Ptr)) 8 i2
        let i14 ← Zig.callR (Zig.optPtrIsSome i13)
        if i14 then (do
          let i16 ← Zig.optPayload i13
          let i17 ← pure i16
          let i18 ← pure v4
          let i19 ← Zig.load (Option (Zig.Ptr)) 8 i18
          let _i20 ← Zig.store (α := Option (Zig.Ptr)) 8 i17 i19
          pure .br12)
        else (do
          let i22 ← pure v4
          let i23 ← Zig.load (Option (Zig.Ptr)) 8 i22
          let _i24 ← Zig.store (α := Option (Zig.Ptr)) 8 p0 i23
          pure .br12)) : Zig.MM takeLocals takeExit) with
      | .br12 => (do
        let i26 ← pure (some v4)
        pure (.ret i26))
      | e => pure e)
    | e => pure e) : Zig.MM takeLocals takeExit).run' { (default : takeLocals) with prev := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] take

structure totalLocals where
  n : BitVec 32
  sum : BitVec 64
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive totalExit where
  | ret (v : BitVec 64)
  | br10
  | br8
  | rep9

def total.again9 : totalExit → Bool
  | .rep9 => true
  | _ => false

def total.loop9  : Zig.MM totalLocals totalExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).it)
    let i12 ← Zig.callR (Zig.optPtrIsSome i11)
    if i12 then (do
      let i14 ← Zig.optPayload i11
      let i15 ← pure ((← get).n)
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← modify (fun s => { s with n := i16 })
      let i18 ← pure ((← get).sum)
      let i19 ← Zig.callM (Zig.ptrProject i14 (·.add 8))
      let i20 ← Zig.load (BitVec 32) 4 i19
      let i21 ← Zig.intCast false false 64 i20 (safe := false)
      let i22 ← Zig.add false i18 i21
      let _i23 ← modify (fun s => { s with sum := i22 })
      let i24 ← pure i14
      let i25 ← Zig.load (Option (Zig.Ptr)) 8 i24
      let _i26 ← modify (fun s => { s with it := i25 })
      pure .br10)
    else (do
      pure .br8)) : Zig.MM totalLocals totalExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def total (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with n := (0 : BitVec 32) })
    let _i5 ← modify (fun s => { s with sum := (0 : BitVec 64) })
    let _i7 ← modify (fun s => { s with it := p0 })
    match ← ((do
      Zig.loop (total.loop9 ) total.again9) : Zig.MM totalLocals totalExit) with
    | .br8 => (do
      let i30 ← pure ((← get).n)
      let _i31 ← Zig.store (α := BitVec 32) 4 p1 i30
      let i32 ← pure ((← get).sum)
      pure (.ret i32))
    | e => pure e) : Zig.MM totalLocals totalExit).run' (default : totalLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] total.loop9 total

end Keep