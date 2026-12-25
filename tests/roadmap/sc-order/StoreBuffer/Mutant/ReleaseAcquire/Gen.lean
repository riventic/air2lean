-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace StoreBuffer.Mutant.ReleaseAcquire

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Shared where
  x : atomic_Value_u32
  y : atomic_Value_u32
  r1 : BitVec 32
  r2 : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Shared :=
  Zig.Enc.record 16 4 (fun (v : Shared) => (v.x, v.y, v.r1, v.r2)) (fun t => ({ x := t.1, y := t.2.1, r1 := t.2.2.1, r2 := t.2.2.2 } : Shared)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_u32)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (atomic_Value_u32)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 12 (inferInstance : Zig.Enc (BitVec 32))))))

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
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where
  | left (a : Zig.Ptr)

structure leftLocals where
  deriving Inhabited

inductive leftExit where
  | ret
  | br2
  | br9 (v : BitVec 32)

def left (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    match ← ((do
      let i3 ← pure i1
      let _i4 ← Zig.atomicStoreC Zig.AtomicOrder.release 4 i3 (1 : BitVec 32)
      pure .br2) : Zig.CM Tgt leftLocals leftExit) with
    | .br2 => (do
      let i6 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i8 ← pure (i7)
      match ← ((do
        let i10 ← pure i8
        let i11 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i10
        pure (.br9 i11)) : Zig.CM Tgt leftLocals leftExit) with
      | .br9 v9 => (do
        let _i13 ← Zig.store (α := BitVec 32) 4 i6 v9
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt leftLocals leftExit).run' (default : leftLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] left

structure rightLocals where
  deriving Inhabited

inductive rightExit where
  | ret
  | br2
  | br9 (v : BitVec 32)

def right (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    match ← ((do
      let i3 ← pure i1
      let _i4 ← Zig.atomicStoreC Zig.AtomicOrder.release 4 i3 (1 : BitVec 32)
      pure .br2) : Zig.CM Tgt rightLocals rightExit) with
    | .br2 => (do
      let i6 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
      let i7 ← pure p0
      let i8 ← pure (i7)
      match ← ((do
        let i10 ← pure i8
        let i11 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i10
        pure (.br9 i11)) : Zig.CM Tgt rightLocals rightExit) with
      | .br9 v9 => (do
        let _i13 ← Zig.store (α := BitVec 32) 4 i6 v9
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt rightLocals rightExit).run' (default : rightLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] right

structure storeBufferLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive storeBufferExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def storeBuffer  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 16 4
  let e ← ((do
    let i0 ← pure (← get).s
    let _i1 ← Zig.store (α := Shared) 4 i0 ({ x := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), y := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), r1 := (0 : BitVec 32), r2 := (0 : BitVec 32) } : Shared)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.left i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let _i9 ← Zig.callC (right i0)
      let _i10 ← Zig.joinC v4
      let i11 ← Zig.callMC (Zig.ptrProject i0 (·.add 8))
      let i12 ← Zig.load (BitVec 32) 4 i11
      let i13 ← Zig.callMC (Zig.ptrProject i0 (·.add 12))
      let i14 ← Zig.load (BitVec 32) 4 i13
      let i15 ← Zig.add false i12 i14
      let i16 ← pure ((.ok i15) : Except Zig.ErrName (BitVec 32))
      pure (.ret i16))) : Zig.CM Tgt storeBufferLocals storeBufferExit).run' { (default : storeBufferLocals) with s := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] storeBuffer

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .left a => discard (left a)

attribute [zig_run] dispatch

end StoreBuffer.Mutant.ReleaseAcquire