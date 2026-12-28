-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace Blocks

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure absorbLocals where
  deriving Inhabited

inductive absorbExit where
  | ret

def absorb (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 (0 : BitVec 64)))
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    let i4 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 (1 : BitVec 64)))
    let i5 ← Zig.intCast false false 32 i4 (safe := false)
    let i6 ← pure (Zig.shl i5 (8 : BitVec 5))
    let i7 ← pure (i3 ||| i6)
    let i8 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 (2 : BitVec 64)))
    let i9 ← Zig.intCast false false 32 i8 (safe := false)
    let i10 ← pure (Zig.shl i9 (16 : BitVec 5))
    let i11 ← pure (i7 ||| i10)
    let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 (3 : BitVec 64)))
    let i13 ← Zig.intCast false false 32 i12 (safe := false)
    let i14 ← pure (Zig.shl i13 (24 : BitVec 5))
    let i15 ← pure (i11 ||| i14)
    let i16 ← Zig.load (BitVec 32) 4 p0
    let i17 ← pure (i16 ^^^ i15)
    let i18 ← pure (Zig.mulWrap i17 (16777619 : BitVec 32))
    let _i19 ← Zig.store (α := BitVec 32) 4 p0 i18
    pure .ret) : Zig.MM absorbLocals absorbExit).run' (default : absorbLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] absorb

structure blocksLocals where
  i : BitVec 64
  deriving Inhabited

inductive blocksExit where
  | ret
  | br7
  | br5
  | rep6

def blocks.again6 : blocksExit → Bool
  | .rep6 => true
  | _ => false

def blocks.loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM blocksLocals blocksExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← Zig.add false i8 (4 : BitVec 64)
    let i10 ← pure (i9)
    let i11 ← pure (p2)
    let i12 ← pure (Zig.le false i10 i11)
    if i12 then (do
      let i14 ← pure ((← get).i)
      let i15 ← Zig.callM (Zig.ptrProject p1 (·.elem 1 i14))
      let _i16 ← Zig.callM (absorb p0 i15)
      let i17 ← pure ((← get).i)
      let i18 ← Zig.add false i17 (4 : BitVec 64)
      let _i19 ← modify (fun s => { s with i := i18 })
      pure .br7)
    else (do
      pure .br5)) : Zig.MM blocksLocals blocksExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def blocks (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (blocks.loop6 p0 p1 p2) blocks.again6) : Zig.MM blocksLocals blocksExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.MM blocksLocals blocksExit).run' (default : blocksLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] blocks.loop6 blocks

structure mixLocals where
  deriving Inhabited

inductive mixExit where
  | ret (v : BitVec 32)

def mix (p0 : BitVec 32) (p1 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.load (BitVec 16) 2 (p1.elem 2 (0 : BitVec 64)))
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    let i4 ← pure (p0 ^^^ i3)
    let i5 ← pure (Zig.mulWrap i4 (31 : BitVec 32))
    pure (.ret i5)) : Zig.MM mixLocals mixExit).run' (default : mixLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mix

structure chainedLocals where
  a : BitVec 32
  b : BitVec 32
  i : BitVec 64
  deriving Inhabited

inductive chainedExit where
  | ret (v : BitVec 32)
  | br10
  | br8
  | rep9

def chained.again9 : chainedExit → Bool
  | .rep9 => true
  | _ => false

def chained.loop9 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MM chainedLocals chainedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure (i11)
    let i13 ← pure (p1)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← pure ((← get).a)
      let i17 ← pure ((← get).i)
      let i18 ← Zig.callM (Zig.ptrProject p0 (·.elem 2 i17))
      let i19 ← Zig.callM (mix i16 i18)
      let _i20 ← modify (fun s => { s with a := i19 })
      let i21 ← pure ((← get).a)
      let i22 ← pure ((← get).i)
      let i23 ← Zig.callM (Zig.ptrProject p0 (·.elem 2 i22))
      let i24 ← Zig.callM (mix i21 i23)
      let _i25 ← modify (fun s => { s with b := i24 })
      let i26 ← pure ((← get).i)
      let i27 ← Zig.add false i26 (1 : BitVec 64)
      let _i28 ← modify (fun s => { s with i := i27 })
      pure .br10)
    else (do
      pure .br8)) : Zig.MM chainedLocals chainedExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def chained (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with b := (2 : BitVec 32) })
    let _i7 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (chained.loop9 p0 p1) chained.again9) : Zig.MM chainedLocals chainedExit) with
    | .br8 => (do
      let i32 ← pure ((← get).a)
      let i33 ← pure ((← get).b)
      let i34 ← pure (i32 ^^^ i33)
      pure (.ret i34))
    | e => pure e) : Zig.MM chainedLocals chainedExit).run' (default : chainedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] chained.loop9 chained

structure eitherLocals where
  i : BitVec 64
  deriving Inhabited

inductive eitherExit where
  | ret
  | br18
  | br8
  | br6
  | rep7

def either.again7 : eitherExit → Bool
  | .rep7 => true
  | _ => false

def either.loop7 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (p3 : Bool) : Zig.MM eitherLocals eitherExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← Zig.add false i9 (4 : BitVec 64)
    let i11 ← pure (i10)
    let i12 ← pure (p2)
    let i13 ← pure (Zig.le false i11 i12)
    if i13 then (do
      let i15 ← pure ((← get).i)
      let i16 ← Zig.callM (Zig.ptrProject p1 (·.elem 1 i15))
      let _i17 ← Zig.callM (absorb p0 i16)
      match ← ((do
        if p3 then (do
          let i20 ← pure ((← get).i)
          let i21 ← Zig.callM (Zig.ptrProject p1 (·.elem 1 i20))
          let _i22 ← Zig.callM (absorb p0 i21)
          pure .br18)
        else (do
          pure .br18)) : Zig.MM eitherLocals eitherExit) with
      | .br18 => (do
        let i25 ← pure ((← get).i)
        let i26 ← Zig.add false i25 (4 : BitVec 64)
        let _i27 ← modify (fun s => { s with i := i26 })
        pure .br8)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM eitherLocals eitherExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def either (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (p3 : Bool) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (either.loop7 p0 p1 p2 p3) either.again7) : Zig.MM eitherLocals eitherExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM eitherLocals eitherExit).run' (default : eitherLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] either.loop7 either

structure items_air2lean1Locals where
  h : BitVec 32
  i : BitVec 64
  deriving Inhabited

inductive items_air2lean1Exit where
  | ret (v : BitVec 32)
  | br8
  | br6
  | rep7

def items_air2lean1.again7 : items_air2lean1Exit → Bool
  | .rep7 => true
  | _ => false

def items_air2lean1.loop7 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MM items_air2lean1Locals items_air2lean1Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← pure (i9)
    let i11 ← pure (p1)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← pure ((← get).h)
      let i15 ← pure ((← get).i)
      let i16 ← Zig.callM (Zig.ptrProject p0 (·.elem 2 i15))
      let i17 ← Zig.callM (mix i14 i16)
      let _i18 ← modify (fun s => { s with h := i17 })
      let i19 ← pure ((← get).i)
      let i20 ← Zig.add false i19 (1 : BitVec 64)
      let _i21 ← modify (fun s => { s with i := i20 })
      pure .br8)
    else (do
      pure .br6)) : Zig.MM items_air2lean1Locals items_air2lean1Exit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def items_air2lean1 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := (7 : BitVec 32) })
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (items_air2lean1.loop7 p0 p1) items_air2lean1.again7) : Zig.MM items_air2lean1Locals items_air2lean1Exit) with
    | .br6 => (do
      let i25 ← pure ((← get).h)
      pure (.ret i25))
    | e => pure e) : Zig.MM items_air2lean1Locals items_air2lean1Exit).run' (default : items_air2lean1Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] items_air2lean1.loop7 items_air2lean1

structure lanesLocals where
  i : BitVec 64
  deriving Inhabited

inductive lanesExit where
  | ret
  | br8
  | br6
  | rep7

def lanes.again7 : lanesExit → Bool
  | .rep7 => true
  | _ => false

def lanes.loop7 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : BitVec 64) : Zig.MM lanesLocals lanesExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← Zig.add false i9 (4 : BitVec 64)
    let i11 ← pure (i10)
    let i12 ← pure (p3)
    let i13 ← pure (Zig.le false i11 i12)
    if i13 then (do
      let i15 ← pure ((← get).i)
      let i16 ← Zig.callM (Zig.ptrProject p2 (·.elem 1 i15))
      let _i17 ← Zig.callM (absorb p0 i16)
      let i18 ← pure ((← get).i)
      let i19 ← Zig.callM (Zig.ptrProject p2 (·.elem 1 i18))
      let _i20 ← Zig.callM (absorb p1 i19)
      let i21 ← pure ((← get).i)
      let i22 ← Zig.add false i21 (4 : BitVec 64)
      let _i23 ← modify (fun s => { s with i := i22 })
      pure .br8)
    else (do
      pure .br6)) : Zig.MM lanesLocals lanesExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def lanes (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (lanes.loop7 p0 p1 p2 p3) lanes.again7) : Zig.MM lanesLocals lanesExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM lanesLocals lanesExit).run' (default : lanesLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] lanes.loop7 lanes

structure pastLocals where
  i : BitVec 64
  deriving Inhabited

inductive pastExit where
  | ret
  | br7
  | br5
  | rep6

def past.again6 : pastExit → Bool
  | .rep6 => true
  | _ => false

def past.loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM pastLocals pastExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (i9)
    let i11 ← pure (p2)
    let i12 ← pure (Zig.le false i10 i11)
    if i12 then (do
      let i14 ← pure ((← get).i)
      let i15 ← Zig.callM (Zig.ptrProject p1 (·.elem 1 i14))
      let _i16 ← Zig.callM (absorb p0 i15)
      let i17 ← pure ((← get).i)
      let i18 ← Zig.add false i17 (4 : BitVec 64)
      let _i19 ← modify (fun s => { s with i := i18 })
      pure .br7)
    else (do
      pure .br5)) : Zig.MM pastLocals pastExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def past (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (past.loop6 p0 p1 p2) past.again6) : Zig.MM pastLocals pastExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.MM pastLocals pastExit).run' (default : pastLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] past.loop6 past

structure untilLocals where
  i : BitVec 64
  deriving Inhabited

inductive untilExit where
  | ret
  | br5
  | br14
  | br7
  | rep6

def «until».again6 : untilExit → Bool
  | .rep6 => true
  | _ => false

def «until».loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM untilLocals untilExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← Zig.add false i8 (4 : BitVec 64)
    let i10 ← pure (i9)
    let i11 ← pure (p2)
    let i12 ← pure (Zig.le false i10 i11)
    if i12 then (do
      match ← ((do
        let i15 ← pure ((← get).i)
        let i16 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 i15))
        let i17 ← pure (i16 == (0 : BitVec 8))
        if i17 then (do
          pure .br5)
        else (do
          pure .br14)) : Zig.MM untilLocals untilExit) with
      | .br14 => (do
        let i21 ← pure ((← get).i)
        let i22 ← Zig.callM (Zig.ptrProject p1 (·.elem 1 i21))
        let _i23 ← Zig.callM (absorb p0 i22)
        let i24 ← pure ((← get).i)
        let i25 ← Zig.add false i24 (4 : BitVec 64)
        let _i26 ← modify (fun s => { s with i := i25 })
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM untilLocals untilExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def «until» (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop («until».loop6 p0 p1 p2) «until».again6) : Zig.MM untilLocals untilExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.MM untilLocals untilExit).run' (default : untilLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] «until».loop6 «until»

end Blocks