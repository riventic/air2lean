-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Upto

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure attemptLocals where
  deriving Inhabited

inductive attemptExit where
  | ret (v : Bool)

def attempt (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 32) 4 p0
    let i2 ← pure (Zig.mulWrap i1 (5 : BitVec 32))
    let i3 ← pure (Zig.addWrap i2 (1 : BitVec 32))
    let _i4 ← Zig.store (α := BitVec 32) 4 p0 i3
    let i5 ← Zig.load (BitVec 32) 4 p0
    let i6 ← pure (i5 == (0 : BitVec 32))
    pure (.ret i6)) : Zig.MM attemptLocals attemptExit).run' (default : attemptLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] attempt

structure tickLocals where
  deriving Inhabited

inductive tickExit where
  | ret

def tick (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 32) 4 p0
    let i2 ← pure (Zig.mulWrap i1 (5 : BitVec 32))
    let i3 ← pure (Zig.addWrap i2 (1 : BitVec 32))
    let _i4 ← Zig.store (α := BitVec 32) 4 p0 i3
    pure .ret) : Zig.MM tickLocals tickExit).run' (default : tickLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] tick

structure pumpLocals where
  i : BitVec 32
  deriving Inhabited

inductive pumpExit where
  | ret
  | br6
  | br4
  | rep5

def pump.again5 : pumpExit → Bool
  | .rep5 => true
  | _ => false

def pump.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM pumpLocals pumpExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let _i10 ← Zig.callM (tick p0)
      let i11 ← pure ((← get).i)
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← modify (fun s => { s with i := i12 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM pumpLocals pumpExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def pump (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (pump.loop5 p0 p1) pump.again5) : Zig.MM pumpLocals pumpExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM pumpLocals pumpExit).run' (default : pumpLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] pump.loop5 pump

structure pumpAnyLocals where
  i : BitVec 32
  deriving Inhabited

inductive pumpAnyExit where
  | ret
  | br6
  | br4
  | rep5

def pumpAny.again5 : pumpAnyExit → Bool
  | .rep5 => true
  | _ => false

def pumpAny.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM pumpAnyLocals pumpAnyExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let _i10 ← Zig.callM (tick p0)
      let i11 ← pure ((← get).i)
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← modify (fun s => { s with i := i12 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM pumpAnyLocals pumpAnyExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def pumpAny (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (pumpAny.loop5 p0 p1) pumpAny.again5) : Zig.MM pumpAnyLocals pumpAnyExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM pumpAnyLocals pumpAnyExit).run' (default : pumpAnyLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] pumpAny.loop5 pumpAny

structure pumpFromLocals where
  i : BitVec 32
  deriving Inhabited

inductive pumpFromExit where
  | ret
  | br6
  | br4
  | rep5

def pumpFrom.again5 : pumpFromExit → Bool
  | .rep5 => true
  | _ => false

def pumpFrom.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM pumpFromLocals pumpFromExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let _i10 ← Zig.callM (tick p0)
      let i11 ← pure ((← get).i)
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← modify (fun s => { s with i := i12 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM pumpFromLocals pumpFromExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def pumpFrom (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (1 : BitVec 32) })
    match ← ((do
      Zig.loop (pumpFrom.loop5 p0 p1) pumpFrom.again5) : Zig.MM pumpFromLocals pumpFromExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM pumpFromLocals pumpFromExit).run' (default : pumpFromLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] pumpFrom.loop5 pumpFrom

structure pumpMoreLocals where
  i : BitVec 32
  deriving Inhabited

inductive pumpMoreExit where
  | ret
  | br6
  | br4
  | rep5

def pumpMore.again5 : pumpMoreExit → Bool
  | .rep5 => true
  | _ => false

def pumpMore.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM pumpMoreLocals pumpMoreExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let _i10 ← Zig.callM (tick p0)
      let i11 ← pure ((← get).i)
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← modify (fun s => { s with i := i12 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM pumpMoreLocals pumpMoreExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def pumpMore (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (pumpMore.loop5 p0 p1) pumpMore.again5) : Zig.MM pumpMoreLocals pumpMoreExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM pumpMoreLocals pumpMoreExit).run' (default : pumpMoreLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] pumpMore.loop5 pumpMore

structure pumpThenLocals where
  i : BitVec 32
  deriving Inhabited

inductive pumpThenExit where
  | ret
  | br6
  | br4
  | rep5

def pumpThen.again5 : pumpThenExit → Bool
  | .rep5 => true
  | _ => false

def pumpThen.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM pumpThenLocals pumpThenExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let _i10 ← Zig.callM (tick p0)
      let i11 ← pure ((← get).i)
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← modify (fun s => { s with i := i12 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM pumpThenLocals pumpThenExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def pumpThen (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (pumpThen.loop5 p0 p1) pumpThen.again5) : Zig.MM pumpThenLocals pumpThenExit) with
    | .br4 => (do
      let _i17 ← Zig.callM (tick p0)
      pure .ret)
    | e => pure e) : Zig.MM pumpThenLocals pumpThenExit).run' (default : pumpThenLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] pumpThen.loop5 pumpThen

structure seekLocals where
  i : BitVec 32
  deriving Inhabited

inductive seekExit where
  | ret (v : Bool)
  | br10
  | br6
  | br4
  | rep5

def seek.again5 : seekExit → Bool
  | .rep5 => true
  | _ => false

def seek.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM seekLocals seekExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      match ← ((do
        let i11 ← Zig.callM (attempt p0)
        if i11 then (do
          pure (.ret true))
        else (do
          pure .br10)) : Zig.MM seekLocals seekExit) with
      | .br10 => (do
        let i15 ← pure ((← get).i)
        let i16 ← Zig.add false i15 (1 : BitVec 32)
        let _i17 ← modify (fun s => { s with i := i16 })
        pure .br6)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM seekLocals seekExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def seek (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (seek.loop5 p0 p1) seek.again5) : Zig.MM seekLocals seekExit) with
    | .br4 => (do
      pure (.ret false))
    | e => pure e) : Zig.MM seekLocals seekExit).run' (default : seekLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] seek.loop5 seek

structure sendLocals where
  deriving Inhabited

inductive sendExit where
  | ret (v : Bool)
  | br3

def send (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.load (BitVec 32) 4 p1
      let i5 ← pure (i4 == (0 : BitVec 32))
      if i5 then (do
        pure (.ret false))
      else (do
        pure .br3)) : Zig.MM sendLocals sendExit) with
    | .br3 => (do
      let i9 ← Zig.load (BitVec 32) 4 p1
      let i10 ← Zig.sub false i9 (1 : BitVec 32)
      let _i11 ← Zig.store (α := BitVec 32) 4 p1 i10
      let i12 ← Zig.load (BitVec 32) 4 p0
      let i13 ← pure (Zig.mulWrap i12 (5 : BitVec 32))
      let i14 ← pure (Zig.addWrap i13 p2)
      let _i15 ← Zig.store (α := BitVec 32) 4 p0 i14
      pure (.ret true))
    | e => pure e) : Zig.MM sendLocals sendExit).run' (default : sendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] send

structure sendAllLocals where
  i : BitVec 64
  deriving Inhabited

inductive sendAllExit where
  | ret (v : BitVec 64)
  | br18
  | br5
  | br14
  | br7
  | rep6

def sendAll.again6 : sendAllExit → Bool
  | .rep6 => true
  | _ => false

def sendAll.loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Slice) : Zig.MM sendAllLocals sendAllExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← pure p2.len
    let i10 ← pure (i8)
    let i11 ← pure (i9)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      match ← ((do
        let i15 ← pure ((← get).i)
        let i16 ← pure p2.len
        let i17 ← pure (Zig.lt false i15 i16)
        match ← ((do
          if i17 then (do
            pure .br18)
          else (do
            throw (.site sendAllLocals 21 .outOfBounds))) : Zig.MM sendAllLocals sendAllExit) with
        | .br18 => (do
          let i23 ← Zig.callM (Zig.checkIndex p2.len i15 >>= fun _ => Zig.load (BitVec 32) 4 (p2.ptr.elem 4 i15))
          let i24 ← Zig.callM (send p0 p1 i23)
          let i25 ← pure (!i24)
          if i25 then (do
            pure .br5)
          else (do
            pure .br14))
        | e => pure e) : Zig.MM sendAllLocals sendAllExit) with
      | .br14 => (do
        let i29 ← pure ((← get).i)
        let i30 ← Zig.add false i29 (1 : BitVec 64)
        let _i31 ← modify (fun s => { s with i := i30 })
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM sendAllLocals sendAllExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def sendAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Slice) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (sendAll.loop6 p0 p1 p2) sendAll.again6) : Zig.MM sendAllLocals sendAllExit) with
    | .br5 => (do
      let i35 ← pure ((← get).i)
      pure (.ret i35))
    | e => pure e) : Zig.MM sendAllLocals sendAllExit).run' (default : sendAllLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sendAll.loop6 sendAll

structure sendManyLocals where
  deriving Inhabited

inductive sendManyExit where
  | ret (v : BitVec 64)

def sendMany (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i4 ← pure p2
    let i5 ← Zig.sub false p3 (0 : BitVec 64) (safe := false)
    let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
    let i7 ← Zig.callM (sendAll p0 p1 i6)
    pure (.ret i7)) : Zig.MM sendManyLocals sendManyExit).run' (default : sendManyLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sendMany

end Upto