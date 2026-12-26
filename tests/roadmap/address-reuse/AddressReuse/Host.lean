-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-models: {"assumptions":[],"bindings":[{"contract":"AddressReuse.HostModel.contract","dependencies":[],"effects":"preserves","errors":[],"extern":{"library":null,"premise":"EXT-03"},"footprint":{"reads":[],"writes":[]},"implementation":"AddressReuse.HostModel.reads","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","link_libc":false,"link_mode":"static","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"},"proof":"AddressReuse.HostModel.evidence","signature":{"params":[{"children":[],"layout":{"align":4,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":4,"volatile":false},"type":"Air2Lean.Ty.int true 32"}],"return":{"children":[],"layout":{"align":4,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":4,"volatile":false},"type":"Air2Lean.Ty.int false 32"}},"symbol":"extern:ext_reads","termination":"total","trust":"proved-obligation"},{"contract":"Zig.Env.Linux.readContract","dependencies":[],"effects":"tracked","errors":["illegal"],"footprint":{"reads":[],"writes":[1]},"implementation":"Zig.Env.Linux.read","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","link_libc":false,"link_mode":"static","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"},"proof":"Zig.Env.Linux.readEvidence","signature":{"params":[{"children":[],"layout":{"align":4,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":4,"volatile":false},"type":"Air2Lean.Ty.int true 32"},{"children":[{"children":[],"layout":{"align":1,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":1,"volatile":false},"type":"Air2Lean.Ty.int false 8"}],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":1,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.ptr \"many\" false 0"},{"children":[],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.int false 64"}],"return":{"children":[],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.int false 64"}},"symbol":"os.linux.read","termination":"total","trust":"proved-obligation"}],"qualification":"selected-sequential-direct-MemM-models","schema":1}
import ZigLean

import AddressReuse.HostModel

import ZigLean.Env.Linux


namespace AddressReuse.Host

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

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (mem_Allocator)
  deriving Repr, Inhabited, DecidableEq

def air2lean_model_0_contract : Zig.External.Contract ((BitVec 32)) (BitVec 32) := _root_.AddressReuse.HostModel.contract

def air2lean_model_0 (p0 : BitVec 32) : Zig.MemM (BitVec 32) := _root_.AddressReuse.HostModel.reads p0

attribute [zig_run] air2lean_model_0

def air2lean_model_0_footprint : Zig.External.Footprint ((BitVec 32)) where
  reads := fun _ => []
  writes := fun _ => []

theorem air2lean_model_0_evidence : air2lean_model_0_contract.Holds .total [] .preserves _root_.AddressReuse.HostModel.reads ∧ air2lean_model_0_contract.Respects air2lean_model_0_footprint := _root_.AddressReuse.HostModel.evidence

def air2lean_model_1_contract : Zig.External.Contract ((BitVec 32) × (Zig.Ptr) × (BitVec 64)) (BitVec 64) := _root_.Zig.Env.Linux.readContract

def air2lean_model_1 (p0 : BitVec 32) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := Zig.External.claim p1 .write *> _root_.Zig.Env.Linux.read (p0, p1, p2)

attribute [zig_run] air2lean_model_1

def air2lean_model_1_footprint : Zig.External.Footprint ((BitVec 32) × (Zig.Ptr) × (BitVec 64)) where
  reads := fun _ => []
  writes := fun args => [Zig.External.Region.block args.2.1]

theorem air2lean_model_1_evidence : air2lean_model_1_contract.Holds .total [Zig.Error.illegal] .tracked _root_.Zig.Env.Linux.read ∧ air2lean_model_1_contract.Respects air2lean_model_1_footprint := _root_.Zig.Env.Linux.readEvidence

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: os.linux.read
  (#[.undef], 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program; fields are captured by value. -/
inductive Tgt where
  | direct (a : (Zig.Ptr) × (BitVec 32))
  | indirect (a : (Zig.Ptr) × (BitVec 32) × (Zig.Ptr))
  | after (a : (Zig.Ptr) × (BitVec 32))
  | twice (a : BitVec 32)

/-- The child protocol obligation for the complete captured tuple. Pointer
identities are copied; a proof must explicitly justify ownership transfer or sharing. -/
abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=
  P.init target ghost

/-- Each captured field in source order. A value is copied and carries no ownership;
a pointer or slice copies only its identity, so a spawn proof must hand over or share its
region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/
def Tgt.captures : Tgt → List Zig.Conc.Capture
  | .direct (capture0, _) => [.ptr capture0, .value]
  | .indirect (capture0, _, capture2) => [.ptr capture0, .value, .ptr capture2]
  | .after (capture0, _) => [.ptr capture0, .value]
  | .twice _ => [.value]

structure atomic_Value_u32_initLocals where
  local1 : atomic_Value_u32
  deriving Inhabited

inductive atomic_Value_u32_initExit where
  | ret (v : atomic_Value_u32)

def atomic_Value_u32_init (p0 : BitVec 32) : Zig.Result (atomic_Value_u32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with raw := p0 } })
    pure (.ret (← get).local1)) : Zig.M atomic_Value_u32_initLocals atomic_Value_u32_initExit).run' (default : atomic_Value_u32_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] atomic_Value_u32_init

structure nextLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive nextExit where
  | ret (v : BitVec 32)

def next (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).b
    let i2 ← pure i1
    let _i3 ← Zig.store (α := BitVec 8) 1 i2 (0 : BitVec 8)
    let i4 ← pure (i1)
    let _i5 ← Zig.callSharedC (air2lean_model_1 p0 i4 (1 : BitVec 64))
    let i6 ← Zig.callMC (Zig.load (BitVec 8) 1 (i1.elem 1 (0 : BitVec 64)))
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    pure (.ret i7)) : Zig.CM Tgt nextLocals nextExit).run' { (default : nextLocals) with b := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] next

structure afterLocals where
  deriving Inhabited

inductive afterExit where
  | ret
  | br4 (v : BitVec 32)
  | br2

def after (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure (p0)
      match ← ((do
        let i5 ← pure i3
        let i6 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i5
        pure (.br4 i6)) : Zig.CM Tgt afterLocals afterExit) with
      | .br4 v4 => (do
        let i8 ← pure (v4 == (1 : BitVec 32))
        if i8 then (do
          let _i10 ← Zig.callC (next p1)
          pure .br2)
        else (do
          pure .br2))
      | e => pure e) : Zig.CM Tgt afterLocals afterExit) with
    | .br2 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt afterLocals afterExit).run' (default : afterLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] after

structure attemptLocals where
  deriving Inhabited

inductive attemptExit where
  | ret (v : BitVec 32)
  | br4 (v : BitVec 32)
  | br2 (v : BitVec 32)

def attempt (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure (p0)
      match ← ((do
        let i5 ← pure i3
        let i6 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i5
        pure (.br4 i6)) : Zig.CM Tgt attemptLocals attemptExit) with
      | .br4 v4 => (do
        let i8 ← pure (v4 == (1 : BitVec 32))
        if i8 then (do
          let i10 ← Zig.callC (next p1)
          pure (.br2 i10))
        else (do
          pure (.br2 (0 : BitVec 32))))
      | e => pure e) : Zig.CM Tgt attemptLocals attemptExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.CM Tgt attemptLocals attemptExit).run' (default : attemptLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] attempt

structure directLocals where
  deriving Inhabited

inductive directExit where
  | ret
  | br2

def direct (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p0
      let _i4 ← Zig.atomicStoreC Zig.AtomicOrder.release 4 i3 (1 : BitVec 32)
      pure .br2) : Zig.CM Tgt directLocals directExit) with
    | .br2 => (do
      let _i6 ← Zig.callC (next p1)
      pure .ret)
    | e => pure e) : Zig.CM Tgt directLocals directExit).run' (default : directLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] direct

structure host_directLocals where
  x : Zig.Ptr
  deriving Inhabited

inductive host_directExit where
  | ret (v : BitVec 32)
  | br4 (v : Zig.ThreadId)

def host_direct (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).x
    let i2 ← Zig.callRC (atomic_Value_u32_init (0 : BitVec 32))
    let _i3 ← Zig.store (α := atomic_Value_u32) 4 i1 i2
    match ← ((do
      let i5 ← pure (i1, p0)
      let i6 ← Zig.spawnC (Tgt.direct i5)
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let i9 ← Zig.callRC (Zig.unwrapPayload i6)
        pure (.br4 i9))
      else (do
        let _i11 ← Zig.callRC (Zig.unwrapErr i6)
        pure (.ret (4 : BitVec 32)))) : Zig.CM Tgt host_directLocals host_directExit) with
    | .br4 v4 => (do
      let i13 ← Zig.callC (attempt i1 p0)
      let _i14 ← Zig.joinC v4
      pure (.ret i13))
    | e => pure e) : Zig.CM Tgt host_directLocals host_directExit).run' { (default : host_directLocals) with x := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] host_direct

structure nextByLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive nextByExit where
  | ret (v : BitVec 32)

def nextBy (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let s2 ← Zig.allocStack 1 1
  let e ← ((do
    let i2 ← pure (← get).b
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 8) 1 i3 (0 : BitVec 8)
    let i5 ← pure (i2)
    let _i6 ← (if p0 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callSharedC (air2lean_model_1 p1 i5 (1 : BitVec 64)) else throw .illegal)
    let i7 ← Zig.callMC (Zig.load (BitVec 8) 1 (i2.elem 1 (0 : BitVec 64)))
    let i8 ← Zig.intCast false false 32 i7 (safe := false)
    pure (.ret i8)) : Zig.CM Tgt nextByLocals nextByExit).run' { (default : nextByLocals) with b := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] nextBy

structure indirectLocals where
  deriving Inhabited

inductive indirectExit where
  | ret
  | br3

def indirect (p0 : Zig.Ptr) (p1 : BitVec 32) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure p0
      let _i5 ← Zig.atomicStoreC Zig.AtomicOrder.release 4 i4 (1 : BitVec 32)
      pure .br3) : Zig.CM Tgt indirectLocals indirectExit) with
    | .br3 => (do
      let _i7 ← Zig.callC (nextBy p2 p1)
      pure .ret)
    | e => pure e) : Zig.CM Tgt indirectLocals indirectExit).run' (default : indirectLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] indirect

structure host_indirectLocals where
  x : Zig.Ptr
  read : Zig.Ptr
  deriving Inhabited

inductive host_indirectExit where
  | ret (v : BitVec 32)
  | br6 (v : Zig.ThreadId)

def host_indirect (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).x
    let i2 ← Zig.callRC (atomic_Value_u32_init (0 : BitVec 32))
    let _i3 ← Zig.store (α := atomic_Value_u32) 4 i1 i2
    let _i5 ← modify (fun s => { s with read := (⟨some 0, 0⟩ : Zig.Ptr) })
    match ← ((do
      let i7 ← pure ((← get).read)
      let i8 ← pure (i1, p0, i7)
      let i9 ← Zig.spawnC (Tgt.indirect i8)
      let i10 ← pure (Zig.isNonErr i9)
      if i10 then (do
        let i12 ← Zig.callRC (Zig.unwrapPayload i9)
        pure (.br6 i12))
      else (do
        let _i14 ← Zig.callRC (Zig.unwrapErr i9)
        pure (.ret (4 : BitVec 32)))) : Zig.CM Tgt host_indirectLocals host_indirectExit) with
    | .br6 v6 => (do
      let i16 ← Zig.callC (attempt i1 p0)
      let _i17 ← Zig.joinC v6
      pure (.ret i16))
    | e => pure e) : Zig.CM Tgt host_indirectLocals host_indirectExit).run' { (default : host_indirectLocals) with x := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] host_indirect

structure host_queryLocals where
  x : Zig.Ptr
  deriving Inhabited

inductive host_queryExit where
  | ret (v : BitVec 32)
  | br4 (v : Zig.ThreadId)
  | br13

def host_query (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).x
    let i2 ← Zig.callRC (atomic_Value_u32_init (0 : BitVec 32))
    let _i3 ← Zig.store (α := atomic_Value_u32) 4 i1 i2
    match ← ((do
      let i5 ← pure (i1, p0)
      let i6 ← Zig.spawnC (Tgt.after i5)
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let i9 ← Zig.callRC (Zig.unwrapPayload i6)
        pure (.br4 i9))
      else (do
        let _i11 ← Zig.callRC (Zig.unwrapErr i6)
        pure (.ret (4 : BitVec 32)))) : Zig.CM Tgt host_queryLocals host_queryExit) with
    | .br4 v4 => (do
      match ← ((do
        let i14 ← pure i1
        let _i15 ← Zig.atomicStoreC Zig.AtomicOrder.release 4 i14 (1 : BitVec 32)
        pure .br13) : Zig.CM Tgt host_queryLocals host_queryExit) with
      | .br13 => (do
        let i17 ← Zig.callSharedC (air2lean_model_0 p0)
        let _i18 ← Zig.joinC v4
        pure (.ret i17))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt host_queryLocals host_queryExit).run' { (default : host_queryLocals) with x := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] host_query

structure twiceLocals where
  deriving Inhabited

inductive twiceExit where
  | ret

def twice (p0 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i1 ← Zig.callC (next p0)
    let _i2 ← Zig.callC (next p0)
    pure .ret) : Zig.CM Tgt twiceLocals twiceExit).run' (default : twiceLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] twice

structure host_twiceLocals where
  deriving Inhabited

inductive host_twiceExit where
  | ret (v : BitVec 32)
  | br1 (v : Zig.ThreadId)

def host_twice (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0)
      let i3 ← Zig.spawnC (Tgt.twice i2)
      let i4 ← pure (Zig.isNonErr i3)
      if i4 then (do
        let i6 ← Zig.callRC (Zig.unwrapPayload i3)
        pure (.br1 i6))
      else (do
        let _i8 ← Zig.callRC (Zig.unwrapErr i3)
        pure (.ret (4 : BitVec 32)))) : Zig.CM Tgt host_twiceLocals host_twiceExit) with
    | .br1 v1 => (do
      let i10 ← Zig.callC (next p0)
      let _i11 ← Zig.joinC v1
      pure (.ret i10))
    | e => pure e) : Zig.CM Tgt host_twiceLocals host_twiceExit).run' (default : host_twiceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] host_twice

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .direct a =>
    let (capture0, capture1) := a
    discard (direct capture0 capture1)
  | .indirect a =>
    let (capture0, capture1, capture2) := a
    discard (indirect capture0 capture1 capture2)
  | .after a =>
    let (capture0, capture1) := a
    discard (after capture0 capture1)
  | .twice a => discard (twice a)

attribute [zig_run] dispatch

end AddressReuse.Host