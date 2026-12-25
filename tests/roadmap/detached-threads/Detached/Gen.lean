-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace Detached

structure mem_Allocator_VTable where
  alloc : Zig.Ptr
  resize : Zig.Ptr
  remap : Zig.Ptr
  free : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator_VTable :=
  Zig.Enc.record 32 8 (fun (v : mem_Allocator_VTable) => (v.alloc, v.resize, v.remap, v.free)) (fun t => ({ alloc := t.1, resize := t.2.1, remap := t.2.2.1, free := t.2.2.2 } : mem_Allocator_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Zig.Ptr))))))

structure mem_Allocator where
  ptr : Zig.Ptr
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (mem_Allocator)
  deriving Repr, Inhabited, DecidableEq

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: detached.sink
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 1: detached.slot
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where
  | writeSlot (a : BitVec 32)
  | readLocal (a : Zig.Ptr)

structure writeSlotLocals where
  deriving Inhabited

inductive writeSlotExit where
  | ret

def writeSlot (p0 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 1, 0⟩ : Zig.Ptr) p0
    pure .ret) : Zig.MM writeSlotLocals writeSlotExit).run' (default : writeSlotLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] writeSlot

structure detachGlobalLocals where
  deriving Inhabited

inductive detachGlobalExit where
  | ret (v : BitVec 32)
  | br1 (v : Zig.ThreadId)

def detachGlobal (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0)
      let i3 ← Zig.spawnC (Tgt.writeSlot i2)
      let i4 ← pure (Zig.isNonErr i3)
      if i4 then (do
        let i6 ← Zig.callRC (Zig.unwrapPayload i3)
        pure (.br1 i6))
      else (do
        let _i8 ← Zig.callRC (Zig.unwrapErr i3)
        pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt detachGlobalLocals detachGlobalExit) with
    | .br1 v1 => (do
      let _i10 ← Zig.detachC v1
      pure (.ret (7 : BitVec 32)))
    | e => pure e) : Zig.CM Tgt detachGlobalLocals detachGlobalExit).run' (default : detachGlobalLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] detachGlobal

structure readLocalLocals where
  deriving Inhabited

inductive readLocalExit where
  | ret

def readLocal (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 32) 4 p0
    let _i2 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr) i1
    pure .ret) : Zig.MM readLocalLocals readLocalExit).run' (default : readLocalLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] readLocal

structure detachStackLocals where
  x : Zig.Ptr
  deriving Inhabited

inductive detachStackExit where
  | ret (v : BitVec 32)
  | br3 (v : Zig.ThreadId)

def detachStack (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).x
    let _i2 ← Zig.store (α := BitVec 32) 4 i1 p0
    match ← ((do
      let i4 ← pure (i1)
      let i5 ← Zig.spawnC (Tgt.readLocal i4)
      let i6 ← pure (Zig.isNonErr i5)
      if i6 then (do
        let i8 ← Zig.callRC (Zig.unwrapPayload i5)
        pure (.br3 i8))
      else (do
        let _i10 ← Zig.callRC (Zig.unwrapErr i5)
        pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt detachStackLocals detachStackExit) with
    | .br3 v3 => (do
      let _i12 ← Zig.detachC v3
      pure (.ret (7 : BitVec 32)))
    | e => pure e) : Zig.CM Tgt detachStackLocals detachStackExit).run' { (default : detachStackLocals) with x := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] detachStack

structure joinAfterDetachLocals where
  deriving Inhabited

inductive joinAfterDetachExit where
  | ret (v : BitVec 32)
  | br1 (v : Zig.ThreadId)

def joinAfterDetach (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0)
      let i3 ← Zig.spawnC (Tgt.writeSlot i2)
      let i4 ← pure (Zig.isNonErr i3)
      if i4 then (do
        let i6 ← Zig.callRC (Zig.unwrapPayload i3)
        pure (.br1 i6))
      else (do
        let _i8 ← Zig.callRC (Zig.unwrapErr i3)
        pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt joinAfterDetachLocals joinAfterDetachExit) with
    | .br1 v1 => (do
      let _i10 ← Zig.detachC v1
      let _i11 ← Zig.joinC v1
      pure (.ret (7 : BitVec 32)))
    | e => pure e) : Zig.CM Tgt joinAfterDetachLocals joinAfterDetachExit).run' (default : joinAfterDetachLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] joinAfterDetach

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .writeSlot a => discard (Zig.ConcM.liftMem (writeSlot a))
  | .readLocal a => discard (Zig.ConcM.liftMem (readLocal a))

attribute [zig_run] dispatch

end Detached