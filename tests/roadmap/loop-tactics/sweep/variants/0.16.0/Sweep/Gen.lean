-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Sweep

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

structure addLocals where
  deriving Inhabited

inductive addExit where
  | ret

def add (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.load (BitVec 32) 4 p0
    let i3 ← pure (Zig.addWrap i2 p1)
    let _i4 ← Zig.store (α := BitVec 32) 4 p0 i3
    pure .ret) : Zig.MM addLocals addExit).run' (default : addLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] add

structure addAllLocals where
  local6 : BitVec 64
  deriving Inhabited

inductive addAllExit where
  | ret
  | br11
  | br8
  | rep9

def addAll.again9 : addAllExit → Bool
  | .rep9 => true
  | _ => false

def addAll.loop9 (p4 : BitVec 32) (i5 : Vector (Zig.Ptr) 4) : Zig.MM addAllLocals addAllExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local6)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (Zig.lt false i12 (4 : BitVec 64))
    if i13 then (do
      let i15 ← Zig.callR (Zig.vindex i5 i10)
      let _i16 ← Zig.callM (add i15 p4)
      pure .br11)
    else (do
      pure .br8)) : Zig.MM addAllLocals addAllExit) with
  | .br11 => (do
    let i19 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i20 ← modify (fun s => { s with local6 := i19 })
    pure .rep9)
  | e => pure e

def addAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : Zig.Ptr) (p4 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i5 ← pure (#v[p0, p1, p2, p3] : Vector (Zig.Ptr) 4)
    let _i7 ← modify (fun s => { s with local6 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (addAll.loop9 p4 i5) addAll.again9) : Zig.MM addAllLocals addAllExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM addAllLocals addAllExit).run' (default : addAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addAll.loop9 addAll

structure addIntoLocals where
  local5 : BitVec 64
  deriving Inhabited

inductive addIntoExit where
  | ret
  | br10
  | br7
  | rep8

def addInto.again8 : addIntoExit → Bool
  | .rep8 => true
  | _ => false

def addInto.loop8 (p0 : Zig.Ptr) (i4 : Vector (BitVec 32) 3) : Zig.MM addIntoLocals addIntoExit := do
  Zig.callM Zig.tick
  let i9 ← pure ((← get).local5)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (Zig.lt false i11 (3 : BitVec 64))
    if i12 then (do
      let i14 ← Zig.callR (Zig.vindex i4 i9)
      let _i15 ← Zig.callM (add p0 i14)
      pure .br10)
    else (do
      pure .br7)) : Zig.MM addIntoLocals addIntoExit) with
  | .br10 => (do
    let i18 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i19 ← modify (fun s => { s with local5 := i18 })
    pure .rep8)
  | e => pure e

def addInto (p0 : Zig.Ptr) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i4 ← pure (#v[p1, p2, p3] : Vector (BitVec 32) 3)
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (addInto.loop8 p0 i4) addInto.again8) : Zig.MM addIntoLocals addIntoExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM addIntoLocals addIntoExit).run' (default : addIntoLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addInto.loop8 addInto

structure addUntilLocals where
  local5 : BitVec 64
  deriving Inhabited

inductive addUntilExit where
  | ret
  | br15
  | br10
  | br7
  | rep8

def addUntil.again8 : addUntilExit → Bool
  | .rep8 => true
  | _ => false

def addUntil.loop8 (p3 : BitVec 32) (i4 : Vector (Zig.Ptr) 3) : Zig.MM addUntilLocals addUntilExit := do
  Zig.callM Zig.tick
  let i9 ← pure ((← get).local5)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (Zig.lt false i11 (3 : BitVec 64))
    if i12 then (do
      let i14 ← Zig.callR (Zig.vindex i4 i9)
      match ← ((do
        let i16 ← Zig.load (BitVec 32) 4 i14
        let i17 ← pure (i16 == (0 : BitVec 32))
        if i17 then (do
          pure .ret)
        else (do
          pure .br15)) : Zig.MM addUntilLocals addUntilExit) with
      | .br15 => (do
        let _i21 ← Zig.callM (add i14 p3)
        pure .br10)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM addUntilLocals addUntilExit) with
  | .br10 => (do
    let i24 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local5 := i24 })
    pure .rep8)
  | e => pure e

def addUntil (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i4 ← pure (#v[p0, p1, p2] : Vector (Zig.Ptr) 3)
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (addUntil.loop8 p3 i4) addUntil.again8) : Zig.MM addUntilLocals addUntilExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM addUntilLocals addUntilExit).run' (default : addUntilLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addUntil.loop8 addUntil

structure halveLocals where
  deriving Inhabited

inductive halveExit where
  | ret

def halve (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 32) 4 p0
    let i2 ← Zig.divTrunc false i1 (2 : BitVec 32)
    let _i3 ← Zig.store (α := BitVec 32) 4 p0 i2
    pure .ret) : Zig.MM halveLocals halveExit).run' (default : halveLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] halve

structure averageAllLocals where
  local5 : BitVec 64
  deriving Inhabited

inductive averageAllExit where
  | ret
  | br10
  | br7
  | rep8

def averageAll.again8 : averageAllExit → Bool
  | .rep8 => true
  | _ => false

def averageAll.loop8 (p3 : BitVec 32) (i4 : Vector (Zig.Ptr) 3) : Zig.MM averageAllLocals averageAllExit := do
  Zig.callM Zig.tick
  let i9 ← pure ((← get).local5)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (Zig.lt false i11 (3 : BitVec 64))
    if i12 then (do
      let i14 ← Zig.callR (Zig.vindex i4 i9)
      let _i15 ← Zig.callM (add i14 p3)
      let _i16 ← Zig.callM (halve i14)
      pure .br10)
    else (do
      pure .br7)) : Zig.MM averageAllLocals averageAllExit) with
  | .br10 => (do
    let i19 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i20 ← modify (fun s => { s with local5 := i19 })
    pure .rep8)
  | e => pure e

def averageAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i4 ← pure (#v[p0, p1, p2] : Vector (Zig.Ptr) 3)
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (averageAll.loop8 p3 i4) averageAll.again8) : Zig.MM averageAllLocals averageAllExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM averageAllLocals averageAllExit).run' (default : averageAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] averageAll.loop8 averageAll

structure clearAllLocals where
  local4 : BitVec 64
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive clearAllExit where
  | ret
  | br18
  | br16
  | br9
  | br6
  | rep17
  | rep7

def clearAll.again17 : clearAllExit → Bool
  | .rep17 => true
  | _ => false

def clearAll.again7 : clearAllExit → Bool
  | .rep7 => true
  | _ => false

def clearAll.loop17  : Zig.MM clearAllLocals clearAllExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i19 ← pure ((← get).it)
    let i20 ← Zig.callR (Zig.optPtrIsSome i19)
    if i20 then (do
      let i22 ← Zig.optPayload i19
      let i23 ← Zig.callM (Zig.ptrProject i22 (·.add 8))
      let _i24 ← Zig.store (α := BitVec 32) 4 i23 (0 : BitVec 32)
      let i25 ← pure i22
      let i26 ← Zig.load (Option (Zig.Ptr)) 8 i25
      let _i27 ← modify (fun s => { s with it := i26 })
      pure .br18)
    else (do
      pure .br16)) : Zig.MM clearAllLocals clearAllExit) with
  | .br18 => (do
    pure .rep17)
  | e => pure e

def clearAll.loop7 (i3 : Vector (Option (Zig.Ptr)) 3) : Zig.MM clearAllLocals clearAllExit := do
  Zig.callM Zig.tick
  let i8 ← pure ((← get).local4)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i10 (3 : BitVec 64))
    if i11 then (do
      let i13 ← Zig.callR (Zig.vindex i3 i8)
      let _i15 ← modify (fun s => { s with it := i13 })
      match ← ((do
        Zig.loop (clearAll.loop17 ) clearAll.again17) : Zig.MM clearAllLocals clearAllExit) with
      | .br16 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM clearAllLocals clearAllExit) with
  | .br9 => (do
    let i33 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i34 ← modify (fun s => { s with local4 := i33 })
    pure .rep7)
  | e => pure e

def clearAll (p0 : Option (Zig.Ptr)) (p1 : Option (Zig.Ptr)) (p2 : Option (Zig.Ptr)) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure (#v[p0, p1, p2] : Vector (Option (Zig.Ptr)) 3)
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (clearAll.loop7 i3) clearAll.again7) : Zig.MM clearAllLocals clearAllExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM clearAllLocals clearAllExit).run' (default : clearAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] clearAll.loop17 clearAll.loop7 clearAll

structure fitAllLocals where
  ok : Bool
  local10 : BitVec 64
  deriving Inhabited

inductive fitAllExit where
  | ret (v : Bool)
  | br15
  | br21
  | br28
  | br12
  | rep13

def fitAll.again13 : fitAllExit → Bool
  | .rep13 => true
  | _ => false

def fitAll.loop13 (i6 : Vector (Zig.Ptr) 3) (i7 : Vector (BitVec 32) 3) : Zig.MM fitAllLocals fitAllExit := do
  Zig.callM Zig.tick
  let i14 ← pure ((← get).local10)
  match ← ((do
    let i16 ← pure (i14)
    let i17 ← pure (Zig.lt false i16 (3 : BitVec 64))
    if i17 then (do
      let i19 ← Zig.callR (Zig.vindex i6 i14)
      let i20 ← Zig.callR (Zig.vindex i7 i14)
      match ← ((do
        let i22 ← Zig.load (BitVec 32) 4 i19
        let i23 ← pure (Zig.le false i22 i20)
        if i23 then (do
          pure .br15)
        else (do
          pure .br21)) : Zig.MM fitAllLocals fitAllExit) with
      | .br21 => (do
        let _i27 ← Zig.callM (halve i19)
        match ← ((do
          let i29 ← Zig.load (BitVec 32) 4 i19
          let i30 ← pure (Zig.le false i29 i20)
          if i30 then (do
            pure .br15)
          else (do
            pure .br28)) : Zig.MM fitAllLocals fitAllExit) with
        | .br28 => (do
          let _i34 ← Zig.store (α := BitVec 32) 4 i19 i20
          let _i35 ← modify (fun s => { s with ok := false })
          pure .br15)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br12)) : Zig.MM fitAllLocals fitAllExit) with
  | .br15 => (do
    let i38 ← Zig.add false i14 (1 : BitVec 64) (safe := false)
    let _i39 ← modify (fun s => { s with local10 := i38 })
    pure .rep13)
  | e => pure e

def fitAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : BitVec 32) (p4 : BitVec 32) (p5 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    let i6 ← pure (#v[p0, p1, p2] : Vector (Zig.Ptr) 3)
    let i7 ← pure (#v[p3, p4, p5] : Vector (BitVec 32) 3)
    let _i9 ← modify (fun s => { s with ok := true })
    let _i11 ← modify (fun s => { s with local10 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (fitAll.loop13 i6 i7) fitAll.again13) : Zig.MM fitAllLocals fitAllExit) with
    | .br12 => (do
      let i41 ← pure ((← get).ok)
      pure (.ret i41))
    | e => pure e) : Zig.MM fitAllLocals fitAllExit).run' (default : fitAllLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fitAll.loop13 fitAll

structure fitLastLocals where
  ok : Bool
  local10 : BitVec 64
  deriving Inhabited

inductive fitLastExit where
  | ret (v : Bool)
  | br24
  | br15
  | br12
  | rep13

def fitLast.again13 : fitLastExit → Bool
  | .rep13 => true
  | _ => false

def fitLast.loop13 (i6 : Vector (Zig.Ptr) 3) (i7 : Vector (BitVec 32) 3) : Zig.MM fitLastLocals fitLastExit := do
  Zig.callM Zig.tick
  let i14 ← pure ((← get).local10)
  match ← ((do
    let i16 ← pure (i14)
    let i17 ← pure (Zig.lt false i16 (3 : BitVec 64))
    if i17 then (do
      let i19 ← Zig.callR (Zig.vindex i6 i14)
      let i20 ← Zig.callR (Zig.vindex i7 i14)
      let i21 ← Zig.load (BitVec 32) 4 i19
      let i22 ← pure (Zig.le false i21 i20)
      let _i23 ← modify (fun s => { s with ok := i22 })
      match ← ((do
        let i25 ← pure ((← get).ok)
        let i26 ← pure (!i25)
        if i26 then (do
          let _i28 ← Zig.store (α := BitVec 32) 4 i19 i20
          pure .br24)
        else (do
          pure .br24)) : Zig.MM fitLastLocals fitLastExit) with
      | .br24 => (do
        pure .br15)
      | e => pure e)
    else (do
      pure .br12)) : Zig.MM fitLastLocals fitLastExit) with
  | .br15 => (do
    let i33 ← Zig.add false i14 (1 : BitVec 64) (safe := false)
    let _i34 ← modify (fun s => { s with local10 := i33 })
    pure .rep13)
  | e => pure e

def fitLast (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : BitVec 32) (p4 : BitVec 32) (p5 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    let i6 ← pure (#v[p0, p1, p2] : Vector (Zig.Ptr) 3)
    let i7 ← pure (#v[p3, p4, p5] : Vector (BitVec 32) 3)
    let _i9 ← modify (fun s => { s with ok := true })
    let _i11 ← modify (fun s => { s with local10 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (fitLast.loop13 i6 i7) fitLast.again13) : Zig.MM fitLastLocals fitLastExit) with
    | .br12 => (do
      let i36 ← pure ((← get).ok)
      pure (.ret i36))
    | e => pure e) : Zig.MM fitLastLocals fitLastExit).run' (default : fitLastLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fitLast.loop13 fitLast

end Sweep