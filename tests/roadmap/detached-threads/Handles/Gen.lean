-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace Handles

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
  -- 0: handles.slot
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 1: handles.shared
  (Array.replicate (Zig.Enc.size (Zig.ThreadId)) .undef, 8, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where
  | writeSlot (a : BitVec 32)
  | joinArg (a : Zig.ThreadId)
  | joinShared (a : BitVec 32)

structure joinArgLocals where
  deriving Inhabited

inductive joinArgExit where
  | ret

def joinArg (p0 : Zig.ThreadId) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i1 ← Zig.joinC p0
    pure .ret) : Zig.CM Tgt joinArgLocals joinArgExit).run' (default : joinArgLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] joinArg

structure writeSlotLocals where
  deriving Inhabited

inductive writeSlotExit where
  | ret

def writeSlot (p0 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr) p0
    pure .ret) : Zig.MM writeSlotLocals writeSlotExit).run' (default : writeSlotLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] writeSlot

structure joinByArgLocals where
  deriving Inhabited

inductive joinByArgExit where
  | ret (v : BitVec 32)
  | br1 (v : Zig.ThreadId)
  | br10 (v : Zig.ThreadId)

def joinByArg (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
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
        pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt joinByArgLocals joinByArgExit) with
    | .br1 v1 => (do
      match ← ((do
        let i11 ← pure (v1)
        let i12 ← Zig.spawnC (Tgt.joinArg i11)
        let i13 ← pure (Zig.isNonErr i12)
        if i13 then (do
          let i15 ← Zig.callRC (Zig.unwrapPayload i12)
          pure (.br10 i15))
        else (do
          let _i17 ← Zig.callRC (Zig.unwrapErr i12)
          let _i18 ← Zig.joinC v1
          pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt joinByArgLocals joinByArgExit) with
      | .br10 v10 => (do
        let _i20 ← Zig.joinC v10
        let i21 ← Zig.load (BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr)
        pure (.ret i21))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt joinByArgLocals joinByArgExit).run' (default : joinByArgLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] joinByArg

structure joinSharedLocals where
  deriving Inhabited

inductive joinSharedExit where
  | ret

def joinShared (p0 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.load (Zig.ThreadId) 8 (⟨some 1, 0⟩ : Zig.Ptr)
    let _i2 ← Zig.joinC i1
    pure .ret) : Zig.CM Tgt joinSharedLocals joinSharedExit).run' (default : joinSharedLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] joinShared

structure joinBySharedLocals where
  deriving Inhabited

inductive joinBySharedExit where
  | ret (v : BitVec 32)
  | br1 (v : Zig.ThreadId)
  | br11 (v : Zig.ThreadId)

def joinByShared (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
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
        pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt joinBySharedLocals joinBySharedExit) with
    | .br1 v1 => (do
      let _i10 ← Zig.store (α := Zig.ThreadId) 8 (⟨some 1, 0⟩ : Zig.Ptr) v1
      match ← ((do
        let i12 ← pure (p0)
        let i13 ← Zig.spawnC (Tgt.joinShared i12)
        let i14 ← pure (Zig.isNonErr i13)
        if i14 then (do
          let i16 ← Zig.callRC (Zig.unwrapPayload i13)
          pure (.br11 i16))
        else (do
          let _i18 ← Zig.callRC (Zig.unwrapErr i13)
          let i19 ← Zig.load (Zig.ThreadId) 8 (⟨some 1, 0⟩ : Zig.Ptr)
          let _i20 ← Zig.joinC i19
          pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt joinBySharedLocals joinBySharedExit) with
      | .br11 v11 => (do
        let _i22 ← Zig.joinC v11
        let i23 ← Zig.load (BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr)
        pure (.ret i23))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt joinBySharedLocals joinBySharedExit).run' (default : joinBySharedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] joinByShared

structure spawnWriterLocals where
  deriving Inhabited

inductive spawnWriterExit where
  | ret (v : Except Zig.ErrName (Zig.ThreadId))

def spawnWriter (p0 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.ThreadId)) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.spawnC (Tgt.writeSlot i1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt spawnWriterLocals spawnWriterExit).run' (default : spawnWriterLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] spawnWriter

structure joinReturnedLocals where
  deriving Inhabited

inductive joinReturnedExit where
  | ret (v : BitVec 32)
  | br1 (v : Zig.ThreadId)

def joinReturned (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callC (spawnWriter p0)
      let i3 ← pure (Zig.isNonErr i2)
      if i3 then (do
        let i5 ← Zig.callRC (Zig.unwrapPayload i2)
        pure (.br1 i5))
      else (do
        let _i7 ← Zig.callRC (Zig.unwrapErr i2)
        pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt joinReturnedLocals joinReturnedExit) with
    | .br1 v1 => (do
      let _i9 ← Zig.joinC v1
      let i10 ← Zig.load (BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr)
      pure (.ret i10))
    | e => pure e) : Zig.CM Tgt joinReturnedLocals joinReturnedExit).run' (default : joinReturnedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] joinReturned

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .writeSlot a => discard (Zig.ConcM.liftMem (writeSlot a))
  | .joinArg a => discard (joinArg a)
  | .joinShared a => discard (joinShared a)

attribute [zig_run] dispatch

end Handles