-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace Counted

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure aboveLocals where
  i : BitVec 64
  deriving Inhabited

inductive aboveExit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def above.again4 : aboveExit → Bool
  | .rep4 => true
  | _ => false

def above.loop4 (p0 : BitVec 64) : Zig.M aboveLocals aboveExit := do
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← pure (Zig.le false i6 p0)
    if i7 then (do
      let i9 ← pure ((← get).i)
      let i10 ← Zig.add false i9 (16 : BitVec 64)
      let _i11 ← modify (fun s => { s with i := i10 })
      pure .br5)
    else (do
      pure .br3)) : Zig.M aboveLocals aboveExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def above (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (above.loop4 p0) above.again4) : Zig.M aboveLocals aboveExit) with
    | .br3 => (do
      let i15 ← pure ((← get).i)
      pure (.ret i15))
    | e => pure e) : Zig.M aboveLocals aboveExit).run' (default : aboveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] above.loop4 above

structure blocksLocals where
  i : BitVec 32
  deriving Inhabited

inductive blocksExit where
  | ret (v : BitVec 32)
  | br6
  | br4
  | rep5

def blocks.again5 : blocksExit → Bool
  | .rep5 => true
  | _ => false

def blocks.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM blocksLocals blocksExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let i10 ← Zig.load (BitVec 32) 4 p0
      let i11 ← Zig.add false i10 (1 : BitVec 32)
      let _i12 ← Zig.store (α := BitVec 32) 4 p0 i11
      let i13 ← pure ((← get).i)
      let i14 ← Zig.add false i13 (4 : BitVec 32)
      let _i15 ← modify (fun s => { s with i := i14 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM blocksLocals blocksExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def blocks (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (blocks.loop5 p0 p1) blocks.again5) : Zig.MM blocksLocals blocksExit) with
    | .br4 => (do
      let i19 ← pure ((← get).i)
      pure (.ret i19))
    | e => pure e) : Zig.MM blocksLocals blocksExit).run' (default : blocksLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] blocks.loop5 blocks

structure chunksLocals where
  i : BitVec 64
  deriving Inhabited

inductive chunksExit where
  | ret (v : BitVec 64)
  | br12
  | br6
  | br4
  | rep5

def chunks.again5 : chunksExit → Bool
  | .rep5 => true
  | _ => false

def chunks.loop5 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MM chunksLocals chunksExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (i7)
    let i9 ← pure (p1)
    let i10 ← pure (Zig.lt false i8 i9)
    if i10 then (do
      match ← ((do
        let i13 ← pure ((← get).i)
        let i14 ← Zig.sub false p1 i13
        let i15 ← pure (i14)
        let i16 ← pure (Zig.min false (16 : BitVec 64) i15)
        let i17 ← Zig.intCast false false 5 i16 (safe := false)
        let i18 ← Zig.load (BitVec 64) 8 p0
        let i19 ← Zig.add false i18 (1 : BitVec 64)
        let _i20 ← Zig.store (α := BitVec 64) 8 p0 i19
        let i21 ← pure ((← get).i)
        let i22 ← Zig.intCast false false 64 i17 (safe := false)
        let i23 ← Zig.add false i21 i22
        let _i24 ← modify (fun s => { s with i := i23 })
        pure .br12) : Zig.MM chunksLocals chunksExit) with
      | .br12 => (do
        pure .br6)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM chunksLocals chunksExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def chunks (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (chunks.loop5 p0 p1) chunks.again5) : Zig.MM chunksLocals chunksExit) with
    | .br4 => (do
      let i29 ← pure ((← get).i)
      pure (.ret i29))
    | e => pure e) : Zig.MM chunksLocals chunksExit).run' (default : chunksLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] chunks.loop5 chunks

structure chunksOfLocals where
  i : BitVec 64
  deriving Inhabited

inductive chunksOfExit where
  | ret (v : BitVec 64)
  | br6
  | br4
  | rep5

def chunksOf.again5 : chunksOfExit → Bool
  | .rep5 => true
  | _ => false

def chunksOf.loop5 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.M chunksOfLocals chunksOfExit := do
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (i7)
    let i9 ← pure (p0)
    let i10 ← pure (Zig.lt false i8 i9)
    if i10 then (do
      let i12 ← pure ((← get).i)
      let i13 ← pure ((← get).i)
      let i14 ← Zig.sub false p0 i13
      let i15 ← pure (i14)
      let i16 ← pure (p1)
      let i17 ← pure (Zig.min false i15 i16)
      let i18 ← pure (i17)
      let i19 ← Zig.add false i12 i18
      let _i20 ← modify (fun s => { s with i := i19 })
      pure .br6)
    else (do
      pure .br4)) : Zig.M chunksOfLocals chunksOfExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def chunksOf (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (chunksOf.loop5 p0 p1) chunksOf.again5) : Zig.M chunksOfLocals chunksOfExit) with
    | .br4 => (do
      let i24 ← pure ((← get).i)
      pure (.ret i24))
    | e => pure e) : Zig.M chunksOfLocals chunksOfExit).run' (default : chunksOfLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] chunksOf.loop5 chunksOf

structure downLocals where
  i : BitVec 32
  deriving Inhabited

inductive downExit where
  | ret
  | br6
  | br4
  | rep5

def down.again5 : downExit → Bool
  | .rep5 => true
  | _ => false

def down.loop5 (p0 : Zig.Ptr) : Zig.MM downLocals downExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.gt false i7 (0 : BitVec 32))
    if i8 then (do
      let i10 ← Zig.load (BitVec 64) 8 p0
      let i11 ← Zig.add false i10 (3 : BitVec 64)
      let _i12 ← Zig.store (α := BitVec 64) 8 p0 i11
      let i13 ← pure ((← get).i)
      let i14 ← Zig.sub false i13 (1 : BitVec 32)
      let _i15 ← modify (fun s => { s with i := i14 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM downLocals downExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def down (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := p1 })
    match ← ((do
      Zig.loop (down.loop5 p0) down.again5) : Zig.MM downLocals downExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM downLocals downExit).run' (default : downLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] down.loop5 down

structure lenCountLocals where
  i : BitVec 64
  deriving Inhabited

inductive lenCountExit where
  | ret
  | br6
  | br4
  | rep5

def lenCount.again5 : lenCountExit → Bool
  | .rep5 => true
  | _ => false

def lenCount.loop5 (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MM lenCountLocals lenCountExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure p1.len
    let i9 ← pure (i7)
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      let i13 ← Zig.load (BitVec 64) 8 p0
      let i14 ← Zig.add false i13 (1 : BitVec 64)
      let _i15 ← Zig.store (α := BitVec 64) 8 p0 i14
      let i16 ← pure ((← get).i)
      let i17 ← Zig.add false i16 (1 : BitVec 64)
      let _i18 ← modify (fun s => { s with i := i17 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM lenCountLocals lenCountExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def lenCount (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (lenCount.loop5 p0 p1) lenCount.again5) : Zig.MM lenCountLocals lenCountExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM lenCountLocals lenCountExit).run' (default : lenCountLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] lenCount.loop5 lenCount

structure pairAtLocals where
  i : BitVec 32
  deriving Inhabited

inductive pairAtExit where
  | ret
  | br6
  | br4
  | rep5

def pairAt.again5 : pairAtExit → Bool
  | .rep5 => true
  | _ => false

def pairAt.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM pairAtLocals pairAtExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let i10 ← pure p0
      let i11 ← Zig.load (BitVec 64) 8 i10
      let i12 ← Zig.add false i11 (1 : BitVec 64)
      let _i13 ← Zig.store (α := BitVec 64) 8 i10 i12
      let i14 ← Zig.callM (Zig.ptrProject p0 (·.elem 8 (1 : BitVec 64)))
      let i15 ← Zig.load (BitVec 64) 8 i14
      let i16 ← Zig.add false i15 (2 : BitVec 64)
      let _i17 ← Zig.store (α := BitVec 64) 8 i14 i16
      let i18 ← pure ((← get).i)
      let i19 ← Zig.add false i18 (1 : BitVec 32)
      let _i20 ← modify (fun s => { s with i := i19 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM pairAtLocals pairAtExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def pairAt (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (pairAt.loop5 p0 p1) pairAt.again5) : Zig.MM pairAtLocals pairAtExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM pairAtLocals pairAtExit).run' (default : pairAtLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] pairAt.loop5 pairAt

structure readBoundLocals where
  i : BitVec 32
  deriving Inhabited

inductive readBoundExit where
  | ret
  | br6
  | br4
  | rep5

def readBound.again5 : readBoundExit → Bool
  | .rep5 => true
  | _ => false

def readBound.loop5 (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MM readBoundLocals readBoundExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← Zig.load (BitVec 32) 4 p1
    let i9 ← pure (Zig.lt false i7 i8)
    if i9 then (do
      let i11 ← Zig.load (BitVec 64) 8 p0
      let i12 ← Zig.add false i11 (1 : BitVec 64)
      let _i13 ← Zig.store (α := BitVec 64) 8 p0 i12
      let i14 ← pure ((← get).i)
      let i15 ← Zig.add false i14 (1 : BitVec 32)
      let _i16 ← modify (fun s => { s with i := i15 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM readBoundLocals readBoundExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def readBound (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (readBound.loop5 p0 p1) readBound.again5) : Zig.MM readBoundLocals readBoundExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM readBoundLocals readBoundExit).run' (default : readBoundLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] readBound.loop5 readBound

structure restLocals where
  r : BitVec 64
  deriving Inhabited

inductive restExit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def rest.again4 : restExit → Bool
  | .rep4 => true
  | _ => false

def rest.loop4  : Zig.M restLocals restExit := do
  match ← ((do
    let i6 ← pure ((← get).r)
    let i7 ← pure (Zig.ge false i6 (8 : BitVec 64))
    if i7 then (do
      let i9 ← pure ((← get).r)
      let i10 ← Zig.sub false i9 (8 : BitVec 64)
      let _i11 ← modify (fun s => { s with r := i10 })
      pure .br5)
    else (do
      pure .br3)) : Zig.M restLocals restExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def rest (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := p0 })
    match ← ((do
      Zig.loop (rest.loop4 ) rest.again4) : Zig.M restLocals restExit) with
    | .br3 => (do
      let i15 ← pure ((← get).r)
      pure (.ret i15))
    | e => pure e) : Zig.M restLocals restExit).run' (default : restLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] rest.loop4 rest

structure roundUpLocals where
  i : BitVec 64
  deriving Inhabited

inductive roundUpExit where
  | ret (v : BitVec 64)
  | br6
  | br4
  | rep5

def roundUp.again5 : roundUpExit → Bool
  | .rep5 => true
  | _ => false

def roundUp.loop5 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.M roundUpLocals roundUpExit := do
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p0)
    if i8 then (do
      let i10 ← pure ((← get).i)
      let i11 ← Zig.add false i10 p1
      let _i12 ← modify (fun s => { s with i := i11 })
      pure .br6)
    else (do
      pure .br4)) : Zig.M roundUpLocals roundUpExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def roundUp (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (roundUp.loop5 p0 p1) roundUp.again5) : Zig.M roundUpLocals roundUpExit) with
    | .br4 => (do
      let i16 ← pure ((← get).i)
      pure (.ret i16))
    | e => pure e) : Zig.M roundUpLocals roundUpExit).run' (default : roundUpLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] roundUp.loop5 roundUp

structure triLocals where
  i : BitVec 32
  deriving Inhabited

inductive triExit where
  | ret
  | br6
  | br4
  | rep5

def tri.again5 : triExit → Bool
  | .rep5 => true
  | _ => false

def tri.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM triLocals triExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let i10 ← Zig.load (BitVec 64) 8 p0
      let i11 ← pure ((← get).i)
      let i12 ← Zig.intCast false false 64 i11 (safe := false)
      let i13 ← Zig.add false i10 i12
      let _i14 ← Zig.store (α := BitVec 64) 8 p0 i13
      let i15 ← pure ((← get).i)
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← modify (fun s => { s with i := i16 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM triLocals triExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def tri (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (tri.loop5 p0 p1) tri.again5) : Zig.MM triLocals triExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM triLocals triExit).run' (default : triLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] tri.loop5 tri

structure upLeLocals where
  i : BitVec 32
  deriving Inhabited

inductive upLeExit where
  | ret
  | br6
  | br4
  | rep5

def upLe.again5 : upLeExit → Bool
  | .rep5 => true
  | _ => false

def upLe.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM upLeLocals upLeExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.le false i7 p1)
    if i8 then (do
      let i10 ← Zig.load (BitVec 64) 8 p0
      let i11 ← Zig.add false i10 (1 : BitVec 64)
      let _i12 ← Zig.store (α := BitVec 64) 8 p0 i11
      let i13 ← pure ((← get).i)
      let i14 ← Zig.add false i13 (1 : BitVec 32)
      let _i15 ← modify (fun s => { s with i := i14 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM upLeLocals upLeExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def upLe (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (upLe.loop5 p0 p1) upLe.again5) : Zig.MM upLeLocals upLeExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM upLeLocals upLeExit).run' (default : upLeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] upLe.loop5 upLe

structure upNeLocals where
  i : BitVec 32
  deriving Inhabited

inductive upNeExit where
  | ret
  | br6
  | br4
  | rep5

def upNe.again5 : upNeExit → Bool
  | .rep5 => true
  | _ => false

def upNe.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM upNeLocals upNeExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (i7 != p1)
    if i8 then (do
      let i10 ← Zig.load (BitVec 64) 8 p0
      let i11 ← Zig.add false i10 (1 : BitVec 64)
      let _i12 ← Zig.store (α := BitVec 64) 8 p0 i11
      let i13 ← pure ((← get).i)
      let i14 ← Zig.add false i13 (1 : BitVec 32)
      let _i15 ← modify (fun s => { s with i := i14 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM upNeLocals upNeExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def upNe (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (upNe.loop5 p0 p1) upNe.again5) : Zig.MM upNeLocals upNeExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM upNeLocals upNeExit).run' (default : upNeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] upNe.loop5 upNe

end Counted