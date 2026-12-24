-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"lime1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["bulk_memory_opt","call_indirect_overlong","extended_const","multivalue","mutable_globals","nontrapping_fptoint","sign_ext"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":32,"schema":12,"target_triple":"wasm32-wasi.0.1...0.2.2-musl","zig_version":"0.15.2"}}
import ZigLean


namespace PointerWidth.Handles.V0_15_2.Wasi

open scoped Zig.Wasm32

structure Job where
  thread : Zig.ThreadId
  done : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Job :=
  Zig.Enc.record 8 4 (fun (v : Job) => (v.thread, v.done)) (fun t => ({ thread := t.1, done := t.2 } : Job)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.ThreadId)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure doneOfLocals where
  deriving Inhabited

inductive doneOfExit where
  | ret (v : BitVec 32)

def doneOf (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let i2 ← Zig.load (BitVec 32) 4 i1
    pure (.ret i2)) : Zig.MM doneOfLocals doneOfExit).run' (default : doneOfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] doneOf

structure handleOfLocals where
  deriving Inhabited

inductive handleOfExit where
  | ret (v : Zig.ThreadId)

def handleOf (p0 : Zig.Ptr) : Zig.MemM (Zig.ThreadId) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.load (Zig.ThreadId) 4 i1
    pure (.ret i2)) : Zig.MM handleOfLocals handleOfExit).run' (default : handleOfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] handleOf

structure nthLocals where
  deriving Inhabited

inductive nthExit where
  | ret (v : Zig.ThreadId)
  | br3

def nth (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Zig.ThreadId) := do
  let e ← ((do
    let i2 ← pure (Zig.lt false p1 (2 : BitVec 32))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site nthLocals 6 .outOfBounds))) : Zig.MM nthLocals nthExit) with
    | .br3 => (do
      let i8 ← Zig.callM (Zig.checkIndex (2 : BitVec 32) p1 >>= fun _ => Zig.load (Zig.ThreadId) 4 (p0.elemOf 4 p1))
      pure (.ret i8))
    | e => pure e) : Zig.MM nthLocals nthExit).run' (default : nthLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nth

structure putLocals where
  deriving Inhabited

inductive putExit where
  | ret

def put (p0 : Zig.Ptr) (p1 : Zig.ThreadId) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.store (α := Zig.ThreadId) 4 i2 p1
    pure .ret) : Zig.MM putLocals putExit).run' (default : putLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put

structure swapLocals where
  deriving Inhabited

inductive swapExit where
  | ret

def swap (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.load (Zig.ThreadId) 4 (p0.elemOf 4 (0 : BitVec 32)))
    let i2 ← pure p0
    let i3 ← Zig.callM (Zig.load (Zig.ThreadId) 4 (p0.elemOf 4 (1 : BitVec 32)))
    let _i4 ← Zig.store (α := Zig.ThreadId) 4 i2 i3
    let i5 ← Zig.callM (Zig.ptrProject p0 (·.elemOf 4 (1 : BitVec 32)))
    let _i6 ← Zig.store (α := Zig.ThreadId) 4 i5 i1
    pure .ret) : Zig.MM swapLocals swapExit).run' (default : swapLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] swap

structure takeLocals where
  deriving Inhabited

inductive takeExit where
  | ret (v : Option (Zig.ThreadId))

def take (p0 : Zig.Ptr) : Zig.MemM (Option (Zig.ThreadId)) := do
  let e ← ((do
    let i1 ← Zig.load (Option (Zig.ThreadId)) 4 p0
    let _i2 ← Zig.store (α := Option (Zig.ThreadId)) 4 p0 none
    pure (.ret i1)) : Zig.MM takeLocals takeExit).run' (default : takeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] take

end PointerWidth.Handles.V0_15_2.Wasi