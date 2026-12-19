-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Search

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure mem_findSentinel__anon_583bd97c811cLocals where
  i : BitVec 64
  deriving Inhabited

inductive mem_findSentinel__anon_583bd97c811cExit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def mem_findSentinel__anon_583bd97c811c.again4 : mem_findSentinel__anon_583bd97c811cExit → Bool
  | .rep4 => true
  | _ => false

def mem_findSentinel__anon_583bd97c811c.loop4 (p0 : Zig.Ptr) : Zig.MM mem_findSentinel__anon_583bd97c811cLocals mem_findSentinel__anon_583bd97c811cExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 i6))
    let i8 ← pure (i7 != (0 : BitVec 8))
    if i8 then (do
      let i10 ← pure ((← get).i)
      let i11 ← Zig.add false i10 (1 : BitVec 64)
      modify (fun s => { s with i := i11 })
      pure .br5)
    else (do
      pure .br3)) : Zig.MM mem_findSentinel__anon_583bd97c811cLocals mem_findSentinel__anon_583bd97c811cExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mem_findSentinel__anon_583bd97c811c (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mem_findSentinel__anon_583bd97c811c.loop4 p0) mem_findSentinel__anon_583bd97c811c.again4) : Zig.MM mem_findSentinel__anon_583bd97c811cLocals mem_findSentinel__anon_583bd97c811cExit) with
    | .br3 => (do
      let i16 ← pure ((← get).i)
      pure (.ret i16))
    | e => pure e) : Zig.MM mem_findSentinel__anon_583bd97c811cLocals mem_findSentinel__anon_583bd97c811cExit).run' (default : mem_findSentinel__anon_583bd97c811cLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findSentinel__anon_583bd97c811c.loop4 mem_findSentinel__anon_583bd97c811c

structure mem_findSentinel__anon_7119662e8cbdLocals where
  i : BitVec 64
  deriving Inhabited

inductive mem_findSentinel__anon_7119662e8cbdExit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def mem_findSentinel__anon_7119662e8cbd.again4 : mem_findSentinel__anon_7119662e8cbdExit → Bool
  | .rep4 => true
  | _ => false

def mem_findSentinel__anon_7119662e8cbd.loop4 (p0 : Zig.Ptr) : Zig.MM mem_findSentinel__anon_7119662e8cbdLocals mem_findSentinel__anon_7119662e8cbdExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← Zig.callM (Zig.load (BitVec 16) 2 (p0.elem 2 i6))
    let i8 ← pure (i7 != (0 : BitVec 16))
    if i8 then (do
      let i10 ← pure ((← get).i)
      let i11 ← Zig.add false i10 (1 : BitVec 64)
      modify (fun s => { s with i := i11 })
      pure .br5)
    else (do
      pure .br3)) : Zig.MM mem_findSentinel__anon_7119662e8cbdLocals mem_findSentinel__anon_7119662e8cbdExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mem_findSentinel__anon_7119662e8cbd (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mem_findSentinel__anon_7119662e8cbd.loop4 p0) mem_findSentinel__anon_7119662e8cbd.again4) : Zig.MM mem_findSentinel__anon_7119662e8cbdLocals mem_findSentinel__anon_7119662e8cbdExit) with
    | .br3 => (do
      let i16 ← pure ((← get).i)
      pure (.ret i16))
    | e => pure e) : Zig.MM mem_findSentinel__anon_7119662e8cbdLocals mem_findSentinel__anon_7119662e8cbdExit).run' (default : mem_findSentinel__anon_7119662e8cbdLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findSentinel__anon_7119662e8cbd.loop4 mem_findSentinel__anon_7119662e8cbd

structure mem_findSentinel__anon_bffb17295bb9Locals where
  i : BitVec 64
  deriving Inhabited

inductive mem_findSentinel__anon_bffb17295bb9Exit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def mem_findSentinel__anon_bffb17295bb9.again4 : mem_findSentinel__anon_bffb17295bb9Exit → Bool
  | .rep4 => true
  | _ => false

def mem_findSentinel__anon_bffb17295bb9.loop4 (p0 : Zig.Ptr) : Zig.MM mem_findSentinel__anon_bffb17295bb9Locals mem_findSentinel__anon_bffb17295bb9Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← Zig.callM (Zig.load (BitVec 32) 4 (p0.elem 4 i6))
    let i8 ← pure (i7 != (0 : BitVec 32))
    if i8 then (do
      let i10 ← pure ((← get).i)
      let i11 ← Zig.add false i10 (1 : BitVec 64)
      modify (fun s => { s with i := i11 })
      pure .br5)
    else (do
      pure .br3)) : Zig.MM mem_findSentinel__anon_bffb17295bb9Locals mem_findSentinel__anon_bffb17295bb9Exit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mem_findSentinel__anon_bffb17295bb9 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mem_findSentinel__anon_bffb17295bb9.loop4 p0) mem_findSentinel__anon_bffb17295bb9.again4) : Zig.MM mem_findSentinel__anon_bffb17295bb9Locals mem_findSentinel__anon_bffb17295bb9Exit) with
    | .br3 => (do
      let i16 ← pure ((← get).i)
      pure (.ret i16))
    | e => pure e) : Zig.MM mem_findSentinel__anon_bffb17295bb9Locals mem_findSentinel__anon_bffb17295bb9Exit).run' (default : mem_findSentinel__anon_bffb17295bb9Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findSentinel__anon_bffb17295bb9.loop4 mem_findSentinel__anon_bffb17295bb9

structure mem_len__anon_7a43e7f2fcd6Locals where
  deriving Inhabited

inductive mem_len__anon_7a43e7f2fcd6Exit where
  | ret (v : BitVec 64)
  | br1

def mem_len__anon_7a43e7f2fcd6 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      pure .br1) : Zig.MM mem_len__anon_7a43e7f2fcd6Locals mem_len__anon_7a43e7f2fcd6Exit) with
    | .br1 => (do
      let i3 ← Zig.callM (mem_findSentinel__anon_7119662e8cbd p0)
      pure (.ret i3))
    | e => pure e) : Zig.MM mem_len__anon_7a43e7f2fcd6Locals mem_len__anon_7a43e7f2fcd6Exit).run' (default : mem_len__anon_7a43e7f2fcd6Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_len__anon_7a43e7f2fcd6

structure mem_len__anon_7a568c628d23Locals where
  deriving Inhabited

inductive mem_len__anon_7a568c628d23Exit where
  | ret (v : BitVec 64)
  | br1

def mem_len__anon_7a568c628d23 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      pure .br1) : Zig.MM mem_len__anon_7a568c628d23Locals mem_len__anon_7a568c628d23Exit) with
    | .br1 => (do
      let i3 ← Zig.callM (mem_findSentinel__anon_583bd97c811c p0)
      pure (.ret i3))
    | e => pure e) : Zig.MM mem_len__anon_7a568c628d23Locals mem_len__anon_7a568c628d23Exit).run' (default : mem_len__anon_7a568c628d23Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_len__anon_7a568c628d23

structure mem_len__anon_cbcc1937d7f7Locals where
  deriving Inhabited

inductive mem_len__anon_cbcc1937d7f7Exit where
  | ret (v : BitVec 64)
  | br1

def mem_len__anon_cbcc1937d7f7 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      pure .br1) : Zig.MM mem_len__anon_cbcc1937d7f7Locals mem_len__anon_cbcc1937d7f7Exit) with
    | .br1 => (do
      let i3 ← Zig.callM (mem_findSentinel__anon_bffb17295bb9 p0)
      pure (.ret i3))
    | e => pure e) : Zig.MM mem_len__anon_cbcc1937d7f7Locals mem_len__anon_cbcc1937d7f7Exit).run' (default : mem_len__anon_cbcc1937d7f7Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_len__anon_cbcc1937d7f7

structure len16Locals where
  deriving Inhabited

inductive len16Exit where
  | ret (v : BitVec 64)

def len16 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (mem_len__anon_7a43e7f2fcd6 p0)
    pure (.ret i1)) : Zig.MM len16Locals len16Exit).run' (default : len16Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] len16

structure len32Locals where
  deriving Inhabited

inductive len32Exit where
  | ret (v : BitVec 64)

def len32 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (mem_len__anon_cbcc1937d7f7 p0)
    pure (.ret i1)) : Zig.MM len32Locals len32Exit).run' (default : len32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] len32

structure len8Locals where
  deriving Inhabited

inductive len8Exit where
  | ret (v : BitVec 64)

def len8 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (mem_len__anon_7a568c628d23 p0)
    pure (.ret i1)) : Zig.MM len8Locals len8Exit).run' (default : len8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] len8

end Search