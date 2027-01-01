-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Wait

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure readLocals where
  deriving Inhabited

inductive readExit where
  | ret (v : BitVec 32)
  | br1

def read (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.load (BitVec 32) 4 p0
      let i3 ← pure (i2 == (0 : BitVec 32))
      if i3 then (do
        pure (.ret (7 : BitVec 32)))
      else (do
        pure .br1)) : Zig.MM readLocals readExit) with
    | .br1 => (do
      let i7 ← Zig.load (BitVec 32) 4 p0
      let i8 ← Zig.sub false i7 (1 : BitVec 32)
      let _i9 ← Zig.store (α := BitVec 32) 4 p0 i8
      pure (.ret (0 : BitVec 32)))
    | e => pure e) : Zig.MM readLocals readExit).run' (default : readLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] read

structure answerLocals where
  deriving Inhabited

inductive answerExit where
  | ret (v : BitVec 32)
  | br4
  | br2
  | rep1

def answer.again1 : answerExit → Bool
  | .rep1 => true
  | _ => false

def answer.loop1 (p0 : Zig.Ptr) : Zig.MM answerLocals answerExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i3 ← Zig.callM (read p0)
    match ← ((do
      let i5 ← pure (i3 != (0 : BitVec 32))
      if i5 then (do
        pure (.ret i3))
      else (do
        pure .br4)) : Zig.MM answerLocals answerExit) with
    | .br4 => (do
      pure .br2)
    | e => pure e) : Zig.MM answerLocals answerExit) with
  | .br2 => (do
    pure .rep1)
  | e => pure e

def answer (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    Zig.loop (answer.loop1 p0) answer.again1) : Zig.MM answerLocals answerExit).run' (default : answerLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] answer.loop1 answer

structure moveLocals where
  deriving Inhabited

inductive moveExit where
  | ret (v : Bool)
  | br2

def move (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.load (BitVec 32) 4 p0
      let i4 ← pure (i3 == (0 : BitVec 32))
      if i4 then (do
        pure (.ret true))
      else (do
        pure .br2)) : Zig.MM moveLocals moveExit) with
    | .br2 => (do
      let i8 ← Zig.load (BitVec 32) 4 p0
      let i9 ← Zig.sub false i8 (1 : BitVec 32)
      let _i10 ← Zig.store (α := BitVec 32) 4 p0 i9
      let i11 ← Zig.load (BitVec 32) 4 p1
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← Zig.store (α := BitVec 32) 4 p1 i12
      pure (.ret false))
    | e => pure e) : Zig.MM moveLocals moveExit).run' (default : moveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] move

structure markLocals where
  deriving Inhabited

inductive markExit where
  | ret
  | br5
  | br3
  | rep4

def mark.again4 : markExit → Bool
  | .rep4 => true
  | _ => false

def mark.loop4 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.MM markLocals markExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← Zig.callM (move p0 p1)
    let i7 ← pure (!i6)
    if i7 then (do
      let _i9 ← Zig.store (α := BitVec 32) 4 p2 (1 : BitVec 32)
      pure .br5)
    else (do
      pure .br3)) : Zig.MM markLocals markExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mark (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      Zig.loop (mark.loop4 p0 p1 p2) mark.again4) : Zig.MM markLocals markExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM markLocals markExit).run' (default : markLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mark.loop4 mark

structure moveAllLocals where
  deriving Inhabited

inductive moveAllExit where
  | ret
  | br4
  | br2
  | rep3

def moveAll.again3 : moveAllExit → Bool
  | .rep3 => true
  | _ => false

def moveAll.loop3 (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MM moveAllLocals moveAllExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i5 ← Zig.callM (move p0 p1)
    let i6 ← pure (!i5)
    if i6 then (do
      pure .br4)
    else (do
      pure .br2)) : Zig.MM moveAllLocals moveAllExit) with
  | .br4 => (do
    pure .rep3)
  | e => pure e

def moveAll (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      Zig.loop (moveAll.loop3 p0 p1) moveAll.again3) : Zig.MM moveAllLocals moveAllExit) with
    | .br2 => (do
      pure .ret)
    | e => pure e) : Zig.MM moveAllLocals moveAllExit).run' (default : moveAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] moveAll.loop3 moveAll

structure pollLocals where
  deriving Inhabited

inductive pollExit where
  | ret (v : Bool)
  | br1

def poll (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.load (BitVec 32) 4 p0
      let i3 ← pure (i2 == (0 : BitVec 32))
      if i3 then (do
        pure (.ret true))
      else (do
        pure .br1)) : Zig.MM pollLocals pollExit) with
    | .br1 => (do
      let i7 ← Zig.load (BitVec 32) 4 p0
      let i8 ← Zig.sub false i7 (1 : BitVec 32)
      let _i9 ← Zig.store (α := BitVec 32) 4 p0 i8
      pure (.ret false))
    | e => pure e) : Zig.MM pollLocals pollExit).run' (default : pollLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] poll

structure settleLocals where
  deriving Inhabited

inductive settleExit where
  | ret
  | br3
  | br1
  | rep2

def settle.again2 : settleExit → Bool
  | .rep2 => true
  | _ => false

def settle.loop2 (p0 : Zig.Ptr) : Zig.MM settleLocals settleExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i4 ← Zig.callM (poll p0)
    let i5 ← pure (!i4)
    if i5 then (do
      pure .br3)
    else (do
      pure .br1)) : Zig.MM settleLocals settleExit) with
  | .br3 => (do
    pure .rep2)
  | e => pure e

def settle (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      Zig.loop (settle.loop2 p0) settle.again2) : Zig.MM settleLocals settleExit) with
    | .br1 => (do
      pure .ret)
    | e => pure e) : Zig.MM settleLocals settleExit).run' (default : settleLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] settle.loop2 settle

structure spinsLocals where
  n : BitVec 32
  deriving Inhabited

inductive spinsExit where
  | ret (v : BitVec 32)
  | br6
  | br4
  | rep5

def spins.again5 : spinsExit → Bool
  | .rep5 => true
  | _ => false

def spins.loop5 (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MM spinsLocals spinsExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← Zig.callM (move p0 p1)
    let i8 ← pure (!i7)
    if i8 then (do
      let i10 ← pure ((← get).n)
      let i11 ← pure (Zig.addWrap i10 (1 : BitVec 32))
      let _i12 ← modify (fun s => { s with n := i11 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM spinsLocals spinsExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def spins (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with n := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (spins.loop5 p0 p1) spins.again5) : Zig.MM spinsLocals spinsExit) with
    | .br4 => (do
      let i16 ← pure ((← get).n)
      pure (.ret i16))
    | e => pure e) : Zig.MM spinsLocals spinsExit).run' (default : spinsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] spins.loop5 spins

end Wait