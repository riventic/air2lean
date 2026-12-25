-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"apple_m1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["aes","aggressive_fma","alternate_sextload_cvt_f32_pattern","altnzcv","am","arith_bcc_fusion","arith_cbz_fusion","ccdp","ccidx","ccpp","complxnum","contextidr_el2","crc","disable_latency_sched_heuristic","dit","dotprod","el2vmsa","el3","flagm","fp16fml","fp_armv8","fptoint","fullfp16","fuse_address","fuse_aes","fuse_arith_logic","fuse_crypto_eor","fuse_csel","fuse_literals","jsconv","lor","lse","lse2","mpam","neon","nv","pan","pan_rwv","pauth","perfmon","predres","ras","rcpc","rcpc_immo","rdm","sb","sel2","sha2","sha3","specrestrict","ssbs","store_pair_suppress","tlb_rmi","tracev8_4","uaops","v8_1a","v8_2a","v8_3a","v8_4a","v8a","vh","zcm_fpr64","zcm_gpr64","zcz","zcz_gp"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-macos.13.0...15.6-none","zig_version":"0.16.0"}}
import ZigLean


namespace Sync.Gen.V0_16_0.H_64617277696e

inductive Io_Mutex_State where
  | unlocked
  | locked_once
  | contended
  deriving Repr, Inhabited, DecidableEq

def Io_Mutex_State.toBits : Io_Mutex_State → BitVec 32
  | .unlocked => (0 : BitVec 32)
  | .locked_once => (1 : BitVec 32)
  | .contended => (2 : BitVec 32)

def Io_Mutex_State.tags : Zig.TagTree Io_Mutex_State :=
  (.node (.node .nil 0 .unlocked .nil) 1 .locked_once (.node .nil 2 .contended .nil))

def Io_Mutex_State.ofInt? (v : Int) : Option Io_Mutex_State := Zig.TagTree.find? Io_Mutex_State.tags v

def Io_Mutex_State.isNamed (_ : Io_Mutex_State) : Bool := true

instance : Zig.Packed Io_Mutex_State 32 where
  toBits := Io_Mutex_State.toBits
  ofBits b := (Io_Mutex_State.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Mutex_State.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Mutex_State where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match Io_Mutex_State.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure atomic_Value_Io_Mutex_State where
  raw : Io_Mutex_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_Io_Mutex_State :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_Io_Mutex_State) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_Io_Mutex_State)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Io_Mutex_State)))

structure Io_Mutex where
  state : atomic_Value_Io_Mutex_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Mutex :=
  Zig.Enc.record 4 4 (fun (v : Io_Mutex) => (v.state)) (fun t => ({ state := t } : Io_Mutex)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (atomic_Value_Io_Mutex_State)))

structure Io_Condition_State where
  waiters : BitVec 16
  signals : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_Condition_State 32 where
  toBits v := ((Zig.Packed.toBits v.waiters).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.signals).setWidth 32 <<< 16)
  ofBits b := { waiters := Zig.Packed.get b 0, signals := Zig.Packed.get b 16 }

instance : Zig.Enc Io_Condition_State where
  size := 4
  align := 4
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure atomic_Value_Io_Condition_State where
  raw : Io_Condition_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_Io_Condition_State :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_Io_Condition_State) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_Io_Condition_State)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Io_Condition_State)))

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Io_Condition where
  state : atomic_Value_Io_Condition_State
  epoch : atomic_Value_u32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Condition :=
  Zig.Enc.record 8 4 (fun (v : Io_Condition) => (v.state, v.epoch)) (fun t => ({ state := t.1, epoch := t.2 } : Io_Condition)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_Io_Condition_State)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (atomic_Value_u32))))

structure Io_Semaphore where
  mutex : Io_Mutex
  cond : Io_Condition
  permits : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Semaphore :=
  Zig.Enc.record 24 8 (fun (v : Io_Semaphore) => (v.mutex, v.cond, v.permits)) (fun t => ({ mutex := t.1, cond := t.2.1, permits := t.2.2 } : Io_Semaphore)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 12 (inferInstance : Zig.Enc (Io_Condition)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))))

structure Io_RwLock where
  state : BitVec 64
  mutex : Io_Mutex
  semaphore : Io_Semaphore
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_RwLock :=
  Zig.Enc.record 40 8 (fun (v : Io_RwLock) => (v.state, v.mutex, v.semaphore)) (fun t => ({ state := t.1, mutex := t.2.1, semaphore := t.2.2 } : Io_RwLock)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Io_Semaphore)))))

structure Shared where
  io : Zig.Io
  l : Io_RwLock
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Shared :=
  Zig.Enc.record 64 8 (fun (v : Shared) => (v.io, v.l, v.n)) (fun t => ({ io := t.1, l := t.2.1, n := t.2.2 } : Shared)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_RwLock)) (Zig.Enc.Parts.last 56 (inferInstance : Zig.Enc (BitVec 32)))))

structure SemCounter where
  io : Zig.Io
  s : Io_Semaphore
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SemCounter :=
  Zig.Enc.record 48 8 (fun (v : SemCounter) => (v.io, v.s, v.n)) (fun t => ({ io := t.1, s := t.2.1, n := t.2.2 } : SemCounter)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Semaphore)) (Zig.Enc.Parts.last 40 (inferInstance : Zig.Enc (BitVec 32)))))

structure Gate where
  io : Zig.Io
  m : Io_Mutex
  c : Io_Condition
  «open» : Bool
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Gate :=
  Zig.Enc.record 40 8 (fun (v : Gate) => (v.io, v.m, v.c, v.«open», v.n)) (fun t => ({ io := t.1, m := t.2.1, c := t.2.2.1, «open» := t.2.2.2.1, n := t.2.2.2.2 } : Gate)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 20 (inferInstance : Zig.Enc (Io_Condition)) (Zig.Enc.Parts.cons 32 (Zig.boolEncLoose) (Zig.Enc.Parts.last 28 (inferInstance : Zig.Enc (BitVec 32)))))))

structure Counter where
  io : Zig.Io
  m : Io_Mutex
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Counter :=
  Zig.Enc.record 24 8 (fun (v : Counter) => (v.io, v.m, v.n)) (fun t => ({ io := t.1, m := t.2.1, n := t.2.2 } : Counter)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.last 20 (inferInstance : Zig.Enc (BitVec 32)))))

inductive Io_Event where
  | unset
  | waiting
  | is_set
  deriving Repr, Inhabited, DecidableEq

def Io_Event.toBits : Io_Event → BitVec 32
  | .unset => (0 : BitVec 32)
  | .waiting => (1 : BitVec 32)
  | .is_set => (2 : BitVec 32)

def Io_Event.tags : Zig.TagTree Io_Event :=
  (.node (.node .nil 0 .unset .nil) 1 .waiting (.node .nil 2 .is_set .nil))

def Io_Event.ofInt? (v : Int) : Option Io_Event := Zig.TagTree.find? Io_Event.tags v

def Io_Event.isNamed (_ : Io_Event) : Bool := true

instance : Zig.Packed Io_Event 32 where
  toBits := Io_Event.toBits
  ofBits b := (Io_Event.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Event.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Event where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match Io_Event.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Box where
  io : Zig.Io
  m : Io_Mutex
  c : Io_Condition
  ready : Bool
  done : Io_Event
  v : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Box :=
  Zig.Enc.record 40 8 (fun (v : Box) => (v.io, v.m, v.c, v.ready, v.done, v.v)) (fun t => ({ io := t.1, m := t.2.1, c := t.2.2.1, ready := t.2.2.2.1, done := t.2.2.2.2.1, v := t.2.2.2.2.2 } : Box)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 20 (inferInstance : Zig.Enc (Io_Condition)) (Zig.Enc.Parts.cons 36 (Zig.boolEncLoose) (Zig.Enc.Parts.cons 28 (inferInstance : Zig.Enc (Io_Event)) (Zig.Enc.Parts.last 32 (inferInstance : Zig.Enc (BitVec 32))))))))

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
  | gateWaiter (a : Zig.Ptr)
  | producer (a : Zig.Ptr)
  | producerAll (a : Zig.Ptr)
  | work (a : Zig.Ptr)
  | writer (a : Zig.Ptr)
  | semWork (a : Zig.Ptr)

structure Io_Condition_broadcastLocals where
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_broadcastExit where
  | ret
  | br5 (v : Io_Condition_State)
  | br27 (v : Option (Io_Condition_State))
  | br19 (v : Io_Condition_State)
  | br36 (v : BitVec 32)
  | br12
  | br10
  | rep11

def Io_Condition_broadcast.again11 : Io_Condition_broadcastExit → Bool
  | .rep11 => true
  | _ => false

def Io_Condition_broadcast.loop11 (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i14 ← pure (((← get).prev_state).waiters)
    let i16 ← pure (((← get).prev_state).signals)
    let i17 ← pure (Zig.gt false i14 i16)
    if i17 then (do
      match ← ((do
        let i20 ← pure p0
        let i21 ← pure ((← get).prev_state)
        let i23 ← pure (((← get).prev_state).waiters)
        let i25 ← pure (((← get).prev_state).waiters)
        let i26 ← pure { waiters := i23, signals := i25 : Io_Condition_State }
        match ← ((do
          let i28 ← pure i20
          let i29 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 4 i28 i21 i26
          pure (.br27 i29)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
        | .br27 v27 => (do
          let i31 ← pure ((v27).isSome)
          if i31 then (do
            let i33 ← Zig.optPayload v27
            pure (.br19 i33))
          else (do
            let i35 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
            match ← ((do
              let i37 ← pure i35
              let i38 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i37 (1 : BitVec 32)
              pure (.br36 i38)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
            | .br36 _v36 => (do
              let i40 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
              let i41 ← pure i40
              let i42 ← pure (i41)
              let i44 ← pure (((← get).prev_state).waiters)
              let i46 ← pure (((← get).prev_state).signals)
              let i47 ← Zig.sub false i44 i46
              let i48 ← Zig.intCast false false 32 i47 (safe := false)
              let _i49 ← Zig.futexWakeC p1 i42 i48
              pure .ret)
            | e => pure e))
        | e => pure e) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
      | .br19 v19 => (do
        let _i51 ← modify (fun s => { s with prev_state := v19 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

-- air2lean-premises: {"IOM-01":[1]}
def Io_Condition_broadcast (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with prev_state := v5 })
      match ← ((do
        Zig.loop (Io_Condition_broadcast.loop11 p0 p1) Io_Condition_broadcast.again11) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
      | .br10 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit).run' (default : Io_Condition_broadcastLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_broadcast.loop11 Io_Condition_broadcast

structure Io_Condition_signalLocals where
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_signalExit where
  | ret
  | br5 (v : Io_Condition_State)
  | br28 (v : Option (Io_Condition_State))
  | br19 (v : Io_Condition_State)
  | br37 (v : BitVec 32)
  | br12
  | br10
  | rep11

def Io_Condition_signal.again11 : Io_Condition_signalExit → Bool
  | .rep11 => true
  | _ => false

def Io_Condition_signal.loop11 (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i14 ← pure (((← get).prev_state).waiters)
    let i16 ← pure (((← get).prev_state).signals)
    let i17 ← pure (Zig.gt false i14 i16)
    if i17 then (do
      match ← ((do
        let i20 ← pure p0
        let i21 ← pure ((← get).prev_state)
        let i23 ← pure (((← get).prev_state).waiters)
        let i25 ← pure (((← get).prev_state).signals)
        let i26 ← Zig.add false i25 (1 : BitVec 16)
        let i27 ← pure { waiters := i23, signals := i26 : Io_Condition_State }
        match ← ((do
          let i29 ← pure i20
          let i30 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 4 i29 i21 i27
          pure (.br28 i30)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
        | .br28 v28 => (do
          let i32 ← pure ((v28).isSome)
          if i32 then (do
            let i34 ← Zig.optPayload v28
            pure (.br19 i34))
          else (do
            let i36 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
            match ← ((do
              let i38 ← pure i36
              let i39 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i38 (1 : BitVec 32)
              pure (.br37 i39)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
            | .br37 _v37 => (do
              let i41 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
              let i42 ← pure i41
              let i43 ← pure (i42)
              let _i44 ← Zig.futexWakeC p1 i43 (1 : BitVec 32)
              pure .ret)
            | e => pure e))
        | e => pure e) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
      | .br19 v19 => (do
        let _i46 ← modify (fun s => { s with prev_state := v19 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

-- air2lean-premises: {"IOM-01":[1]}
def Io_Condition_signal (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with prev_state := v5 })
      match ← ((do
        Zig.loop (Io_Condition_signal.loop11 p0 p1) Io_Condition_signal.again11) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
      | .br10 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit).run' (default : Io_Condition_signalLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_signal.loop11 Io_Condition_signal

structure debug_assertLocals where
  deriving Inhabited

inductive debug_assertExit where
  | ret
  | br1

def debug_assert (p0 : Bool) : Zig.Result (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (!p0)
      if i2 then (do
        throw (.site debug_assertLocals 4 .unreachable))
      else (do
        pure .br1)) : Zig.M debug_assertLocals debug_assertExit) with
    | .br1 => (do
      pure .ret)
    | e => pure e) : Zig.M debug_assertLocals debug_assertExit).run' (default : debug_assertLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] debug_assert

structure Io_Mutex_unlockLocals where
  deriving Inhabited

inductive Io_Mutex_unlockExit where
  | ret
  | br3 (v : Io_Mutex_State)
  | br7

-- air2lean-premises: {"IOM-01":[1]}
def Io_Mutex_unlock (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    match ← ((do
      let i4 ← pure i2
      let i5 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.release 4 i4 Io_Mutex_State.unlocked
      pure (.br3 i5)) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit) with
    | .br3 v3 => (do
      match ← ((do
        match v3 with
        | .unlocked => (do
          throw (.site Io_Mutex_unlockLocals 11 .unreachable))
        | .locked_once => (do
          pure .br7)
        | .contended => (do
          let i14 ← pure p0
          let i15 ← pure i14
          let i16 ← pure (i15)
          let _i17 ← Zig.futexWakeC p1 i16 (1 : BitVec 32)
          pure .br7)) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit) with
      | .br7 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit).run' (default : Io_Mutex_unlockLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Mutex_unlock

structure Io_Mutex_lockUncancelableLocals where
  deriving Inhabited

inductive Io_Mutex_lockUncancelableExit where
  | ret
  | br4 (v : Option (Io_Mutex_State))
  | br2 (v : Io_Mutex_State)
  | br13
  | br26 (v : Io_Mutex_State)
  | br24
  | br22
  | rep23

def Io_Mutex_lockUncancelable.again23 : Io_Mutex_lockUncancelableExit → Bool
  | .rep23 => true
  | _ => false

def Io_Mutex_lockUncancelable.loop23 (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i25 ← pure p0
    match ← ((do
      let i27 ← pure i25
      let i28 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.acquire 4 i27 Io_Mutex_State.contended
      pure (.br26 i28)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
    | .br26 v26 => (do
      let i30 ← pure (v26 != Io_Mutex_State.unlocked)
      if i30 then (do
        let i32 ← pure p0
        let i33 ← pure i32
        let i34 ← pure (i33)
        let _i35 ← Zig.futexWaitC p1 i34 Io_Mutex_State.contended
        pure .br24)
      else (do
        pure .br22))
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
  | .br24 => (do
    pure .rep23)
  | e => pure e

-- air2lean-premises: {"IOM-01":[1]}
def Io_Mutex_lockUncancelable (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p0
      match ← ((do
        let i5 ← pure i3
        let i6 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i5 Io_Mutex_State.unlocked Io_Mutex_State.locked_once
        pure (.br4 i6)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
      | .br4 v4 => (do
        let i8 ← pure ((v4).isSome)
        if i8 then (do
          let i10 ← Zig.optPayload v4
          pure (.br2 i10))
        else (do
          pure .ret))
      | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
    | .br2 v2 => (do
      match ← ((do
        let i14 ← pure (v2 == Io_Mutex_State.contended)
        if i14 then (do
          let i16 ← pure p0
          let i17 ← pure i16
          let i18 ← pure (i17)
          let _i19 ← Zig.futexWaitC p1 i18 Io_Mutex_State.contended
          pure .br13)
        else (do
          pure .br13)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
      | .br13 => (do
        match ← ((do
          Zig.loop (Io_Mutex_lockUncancelable.loop23 p0 p1) Io_Mutex_lockUncancelable.again23) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
        | .br22 => (do
          pure .ret)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit).run' (default : Io_Mutex_lockUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Mutex_lockUncancelable.loop23 Io_Mutex_lockUncancelable

structure Io_Condition_waitInnerLocals where
  epoch : BitVec 32
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_waitInnerExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br7 (v : BitVec 32)
  | br14 (v : Io_Condition_State)
  | br12
  | br25 (v : Except Zig.ErrName (Unit))
  | br41 (v : BitVec 32)
  | br50 (v : Io_Condition_State)
  | br72 (v : Option (Io_Condition_State))
  | br62 (v : Io_Condition_State)
  | br57
  | br55
  | br46
  | br87
  | br94 (v : Io_Condition_State)
  | br24
  | rep56
  | rep23

def Io_Condition_waitInner.again56 : Io_Condition_waitInnerExit → Bool
  | .rep56 => true
  | _ => false

def Io_Condition_waitInner.again23 : Io_Condition_waitInnerExit → Bool
  | .rep23 => true
  | _ => false

def Io_Condition_waitInner.loop56 (p0 : Zig.Ptr) (p1 : Zig.Io) (p2 : Zig.Ptr) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i59 ← pure (((← get).prev_state).signals)
    let i60 ← pure (Zig.gt false i59 (0 : BitVec 16))
    if i60 then (do
      match ← ((do
        let i63 ← pure p0
        let i64 ← pure ((← get).prev_state)
        let i66 ← pure (((← get).prev_state).waiters)
        let i67 ← Zig.sub false i66 (1 : BitVec 16)
        let i69 ← pure (((← get).prev_state).signals)
        let i70 ← Zig.sub false i69 (1 : BitVec 16)
        let i71 ← pure { waiters := i67, signals := i70 : Io_Condition_State }
        match ← ((do
          let i73 ← pure i63
          let i74 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i73 i64 i71
          pure (.br72 i74)) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
        | .br72 v72 => (do
          let i76 ← pure ((v72).isSome)
          if i76 then (do
            let i78 ← Zig.optPayload v72
            pure (.br62 i78))
          else (do
            let _i80 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
            pure (.ret (.ok () : Except Zig.ErrName (Unit)))))
        | e => pure e) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
      | .br62 v62 => (do
        let _i82 ← modify (fun s => { s with prev_state := v62 })
        pure .br57)
      | e => pure e)
    else (do
      pure .br55)) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
  | .br57 => (do
    pure .rep56)
  | e => pure e

def Io_Condition_waitInner.loop23 (p0 : Zig.Ptr) (p1 : Zig.Io) (p2 : Zig.Ptr) (p3 : Bool) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit := do
  Zig.callMC Zig.tick
  match ← ((do
    match ← ((do
      if p3 then (do
        let i27 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let i28 ← pure i27
        let i29 ← pure (i28)
        let i30 ← pure ((← get).epoch)
        let _i31 ← Zig.futexWaitC p1 i29 i30
        pure (.br25 (.ok () : Except Zig.ErrName (Unit))))
      else (do
        let i33 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let i34 ← pure i33
        let i35 ← pure (i34)
        let i36 ← pure ((← get).epoch)
        let i37 ← Zig.futexWaitCancelableC p1 i35 i36
        pure (.br25 i37))) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
    | .br25 v25 => (do
      let i39 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i40 ← pure (i39)
      match ← ((do
        let i42 ← pure i40
        let i43 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i42
        pure (.br41 i43)) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
      | .br41 v41 => (do
        let _i45 ← modify (fun s => { s with epoch := v41 })
        match ← ((do
          let i48 ← pure p0
          let i49 ← pure (i48)
          match ← ((do
            let i51 ← pure i49
            let i52 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i51
            pure (.br50 i52)) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
          | .br50 v50 => (do
            let _i54 ← modify (fun s => { s with prev_state := v50 })
            match ← ((do
              Zig.loop (Io_Condition_waitInner.loop56 p0 p1 p2) Io_Condition_waitInner.again56) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
            | .br55 => (do
              pure .br46)
            | e => pure e)
          | e => pure e) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
        | .br46 => (do
          match ← ((do
            let i88 ← pure (Zig.isNonErr v25)
            if i88 then (do
              pure .br87)
            else (do
              let _i91 ← Zig.callRC (Zig.unwrapErr v25)
              let i92 ← Zig.callRC (Zig.unwrapErr v25)
              let i93 ← pure p0
              match ← ((do
                let i95 ← pure i93
                let i96 ← Zig.atomicRmwAsC Zig.RmwOp.sub Zig.AtomicOrder.relaxed 4 i95 (Zig.Packed.ofBits (1 : BitVec 32) : Io_Condition_State)
                pure (.br94 i96)) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
              | .br94 v94 => (do
                let i98 ← pure ((v94).waiters)
                let i99 ← pure (Zig.gt false i98 (0 : BitVec 16))
                let _i100 ← Zig.callRC (debug_assert i99)
                let _i101 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
                let i102 ← pure ((.error i92) : Except Zig.ErrName (Unit))
                pure (.ret i102))
              | e => pure e)) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
          | .br87 => (do
            pure .br24)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
  | .br24 => (do
    pure .rep23)
  | e => pure e

-- air2lean-premises: {"IOM-01":[1]}
def Io_Condition_waitInner (p0 : Zig.Ptr) (p1 : Zig.Io) (p2 : Zig.Ptr) (p3 : Bool) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i6 ← pure (i5)
    match ← ((do
      let i8 ← pure i6
      let i9 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i8
      pure (.br7 i9)) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
    | .br7 v7 => (do
      let _i11 ← modify (fun s => { s with epoch := v7 })
      match ← ((do
        let i13 ← pure p0
        match ← ((do
          let i15 ← pure i13
          let i16 ← Zig.atomicRmwAsC Zig.RmwOp.add Zig.AtomicOrder.relaxed 4 i15 (Zig.Packed.ofBits (1 : BitVec 32) : Io_Condition_State)
          pure (.br14 i16)) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
        | .br14 v14 => (do
          let i18 ← pure ((v14).waiters)
          let i19 ← pure (Zig.lt false i18 (65535 : BitVec 16))
          let _i20 ← Zig.callRC (debug_assert i19)
          pure .br12)
        | e => pure e) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit) with
      | .br12 => (do
        let _i22 ← Zig.callC (Io_Mutex_unlock p2 p1)
        Zig.loop (Io_Condition_waitInner.loop23 p0 p1 p2 p3) Io_Condition_waitInner.again23)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitInnerLocals Io_Condition_waitInnerExit).run' (default : Io_Condition_waitInnerLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Condition_waitInner.loop56 Io_Condition_waitInner.loop23 Io_Condition_waitInner

structure Io_Condition_waitLocals where
  deriving Inhabited

inductive Io_Condition_waitExit where
  | ret (v : Except Zig.ErrName (Unit))

-- air2lean-premises: {"IOM-01":[1]}
def Io_Condition_wait (p0 : Zig.Ptr) (p1 : Zig.Io) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_Condition_waitInner p0 p1 p2 false)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (Unit))
      pure (.ret i6))
    | .ok _v4 => (do
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt Io_Condition_waitLocals Io_Condition_waitExit).run' (default : Io_Condition_waitLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Condition_wait

structure Io_Condition_waitUncancelableLocals where
  deriving Inhabited

inductive Io_Condition_waitUncancelableExit where
  | ret
  | br5

-- air2lean-premises: {"IOM-01":[1]}
def Io_Condition_waitUncancelable (p0 : Zig.Ptr) (p1 : Zig.Io) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_Condition_waitInner p0 p1 p2 true)
    let i4 ← pure (Zig.isNonErr i3)
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        let i8 ← Zig.callRC (Zig.unwrapErr i3)
        if i8 == "Canceled" then (do
          let _i12 ← pure (i8)
          throw (.site Io_Condition_waitUncancelableLocals 13 .panic))
        else (do
          throw (.site Io_Condition_waitUncancelableLocals 10 .panic)))) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit).run' (default : Io_Condition_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_waitUncancelable

structure Io_Event_setLocals where
  deriving Inhabited

inductive Io_Event_setExit where
  | ret
  | br3

-- air2lean-premises: {"IOM-01":[1]}
def Io_Event_set (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.release 4 p0 Io_Event.is_set
    match ← ((do
      match i2 with
      | .waiting => (do
        let i7 ← pure (p0)
        let _i8 ← Zig.futexWakeC p1 i7 (4294967295 : BitVec 32)
        pure .br3)
      | .unset | .is_set => (do
        pure .br3)) : Zig.CM Tgt Io_Event_setLocals Io_Event_setExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_Event_setLocals Io_Event_setExit).run' (default : Io_Event_setLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Event_set

structure Io_Event_waitUncancelableLocals where
  deriving Inhabited

inductive Io_Event_waitUncancelableExit where
  | ret
  | br7
  | br2
  | br18
  | rep17

def Io_Event_waitUncancelable.again17 : Io_Event_waitUncancelableExit → Bool
  | .rep17 => true
  | _ => false

def Io_Event_waitUncancelable.loop17 (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i19 ← pure (p0)
    let _i20 ← Zig.futexWaitC p1 i19 Io_Event.waiting
    let i21 ← pure (p0)
    let i22 ← Zig.atomicLoadAsC (Io_Event) Zig.AtomicOrder.acquire 4 i21
    match i22 with
    | .unset => (do
      throw (.site Io_Event_waitUncancelableLocals 26 .unreachable))
    | .waiting => (do
      pure .br18)
    | .is_set => (do
      pure .ret)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
  | .br18 => (do
    pure .rep17)
  | e => pure e

-- air2lean-premises: {"IOM-01":[1]}
def Io_Event_waitUncancelable (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.acquire 4 p0 Io_Event.unset Io_Event.waiting
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        match ← ((do
          match i6 with
          | .unset => (do
            throw (.site Io_Event_waitUncancelableLocals 11 .unreachable))
          | .waiting => (do
            pure .br7)
          | .is_set => (do
            pure .ret)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
        | .br7 => (do
          pure .br2)
        | e => pure e)
      else (do
        pure .br2)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br2 => (do
      Zig.loop (Io_Event_waitUncancelable.loop17 p0 p1) Io_Event_waitUncancelable.again17)
    | e => pure e) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit).run' (default : Io_Event_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Event_waitUncancelable.loop17 Io_Event_waitUncancelable

structure Io_Mutex_lockLocals where
  deriving Inhabited

inductive Io_Mutex_lockExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br4 (v : Option (Io_Mutex_State))
  | br2 (v : Io_Mutex_State)
  | br13
  | br30 (v : Io_Mutex_State)
  | br28
  | br26
  | rep27

def Io_Mutex_lock.again27 : Io_Mutex_lockExit → Bool
  | .rep27 => true
  | _ => false

def Io_Mutex_lock.loop27 (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.CM Tgt Io_Mutex_lockLocals Io_Mutex_lockExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i29 ← pure p0
    match ← ((do
      let i31 ← pure i29
      let i32 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.acquire 4 i31 Io_Mutex_State.contended
      pure (.br30 i32)) : Zig.CM Tgt Io_Mutex_lockLocals Io_Mutex_lockExit) with
    | .br30 v30 => (do
      let i34 ← pure (v30 != Io_Mutex_State.unlocked)
      if i34 then (do
        let i36 ← pure p0
        let i37 ← pure i36
        let i38 ← pure (i37)
        let i39 ← Zig.futexWaitCancelableC p1 i38 Io_Mutex_State.contended
        match i39 with
        | .error _ => (do
          let i41 ← Zig.callRC (Zig.unwrapErr i39)
          let i42 ← pure ((.error i41) : Except Zig.ErrName (Unit))
          pure (.ret i42))
        | .ok _v40 => (do
          pure .br28))
      else (do
        pure .br26))
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockLocals Io_Mutex_lockExit) with
  | .br28 => (do
    pure .rep27)
  | e => pure e

-- air2lean-premises: {"IOM-01":[1]}
def Io_Mutex_lock (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p0
      match ← ((do
        let i5 ← pure i3
        let i6 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i5 Io_Mutex_State.unlocked Io_Mutex_State.locked_once
        pure (.br4 i6)) : Zig.CM Tgt Io_Mutex_lockLocals Io_Mutex_lockExit) with
      | .br4 v4 => (do
        let i8 ← pure ((v4).isSome)
        if i8 then (do
          let i10 ← Zig.optPayload v4
          pure (.br2 i10))
        else (do
          pure (.ret (.ok () : Except Zig.ErrName (Unit)))))
      | e => pure e) : Zig.CM Tgt Io_Mutex_lockLocals Io_Mutex_lockExit) with
    | .br2 v2 => (do
      match ← ((do
        let i14 ← pure (v2 == Io_Mutex_State.contended)
        if i14 then (do
          let i16 ← pure p0
          let i17 ← pure i16
          let i18 ← pure (i17)
          let i19 ← Zig.futexWaitCancelableC p1 i18 Io_Mutex_State.contended
          match i19 with
          | .error _ => (do
            let i21 ← Zig.callRC (Zig.unwrapErr i19)
            let i22 ← pure ((.error i21) : Except Zig.ErrName (Unit))
            pure (.ret i22))
          | .ok _v20 => (do
            pure .br13))
        else (do
          pure .br13)) : Zig.CM Tgt Io_Mutex_lockLocals Io_Mutex_lockExit) with
      | .br13 => (do
        match ← ((do
          Zig.loop (Io_Mutex_lock.loop27 p0 p1) Io_Mutex_lock.again27) : Zig.CM Tgt Io_Mutex_lockLocals Io_Mutex_lockExit) with
        | .br26 => (do
          pure (.ret (.ok () : Except Zig.ErrName (Unit))))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockLocals Io_Mutex_lockExit).run' (default : Io_Mutex_lockLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Mutex_lock.loop27 Io_Mutex_lock

structure Io_Mutex_tryLockLocals where
  deriving Inhabited

inductive Io_Mutex_tryLockExit where
  | ret (v : Bool)
  | br2 (v : Option (Io_Mutex_State))

def Io_Mutex_tryLock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    match ← ((do
      let i3 ← pure i1
      let i4 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i3 Io_Mutex_State.unlocked Io_Mutex_State.locked_once
      pure (.br2 i4)) : Zig.CM Tgt Io_Mutex_tryLockLocals Io_Mutex_tryLockExit) with
    | .br2 v2 => (do
      let i6 ← pure ((v2).isNone)
      pure (.ret i6))
    | e => pure e) : Zig.CM Tgt Io_Mutex_tryLockLocals Io_Mutex_tryLockExit).run' (default : Io_Mutex_tryLockLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Mutex_tryLock

structure Io_RwLock_lockSharedUncancelableLocals where
  state : BitVec 64
  deriving Inhabited

inductive Io_RwLock_lockSharedUncancelableExit where
  | ret
  | br15 (v : BitVec 64)
  | br9
  | br7
  | rep8

def Io_RwLock_lockSharedUncancelable.again8 : Io_RwLock_lockSharedUncancelableExit → Bool
  | .rep8 => true
  | _ => false

def Io_RwLock_lockSharedUncancelable.loop8 (p0 : Zig.Ptr) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i10 ← pure ((← get).state)
    let i11 ← pure (i10 &&& (4294967295 : BitVec 64))
    let i12 ← pure (i11)
    let i13 ← pure (i12 == (0 : BitVec 64))
    if i13 then (do
      match ← ((do
        let i16 ← pure p0
        let i17 ← pure ((← get).state)
        let i18 ← pure ((← get).state)
        let i19 ← Zig.add false i18 (4294967296 : BitVec 64)
        let i20 ← Zig.cmpxchgWeakC Zig.AtomicOrder.seqCst Zig.AtomicOrder.seqCst 8 i16 i17 i19
        let i21 ← pure ((i20).isSome)
        if i21 then (do
          let i23 ← Zig.optPayload i20
          pure (.br15 i23))
        else (do
          pure .ret)) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit) with
      | .br15 v15 => (do
        let _i26 ← modify (fun s => { s with state := v15 })
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

-- air2lean-premises: {"IOM-01":[1]}
def Io_RwLock_lockSharedUncancelable (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    let i5 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.seqCst 8 i4
    let _i6 ← modify (fun s => { s with state := i5 })
    match ← ((do
      Zig.loop (Io_RwLock_lockSharedUncancelable.loop8 p0) Io_RwLock_lockSharedUncancelable.again8) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit) with
    | .br7 => (do
      let i30 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
      let _i31 ← Zig.callC (Io_Mutex_lockUncancelable i30 p1)
      let i32 ← pure p0
      let _i33 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i32 (4294967296 : BitVec 64)
      let i34 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
      let _i35 ← Zig.callC (Io_Mutex_unlock i34 p1)
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit).run' (default : Io_RwLock_lockSharedUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_RwLock_lockSharedUncancelable.loop8 Io_RwLock_lockSharedUncancelable

structure Io_Semaphore_waitUncancelableLocals where
  deriving Inhabited

inductive Io_Semaphore_waitUncancelableExit where
  | ret
  | br6
  | br4
  | br22
  | rep5

def Io_Semaphore_waitUncancelable.again5 : Io_Semaphore_waitUncancelableExit → Bool
  | .rep5 => true
  | _ => false

def Io_Semaphore_waitUncancelable.loop5 (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← pure p0
    let i8 ← Zig.load (BitVec 64) 8 i7
    let i9 ← pure (i8)
    let i10 ← pure (i9 == (0 : BitVec 64))
    if i10 then (do
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
      let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let _i14 ← Zig.callC (Io_Condition_waitUncancelable i12 p1 i13)
      pure .br6)
    else (do
      pure .br4)) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

-- air2lean-premises: {"IOM-01":[1]}
def Io_Semaphore_waitUncancelable (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    match ← ((do
      Zig.loop (Io_Semaphore_waitUncancelable.loop5 p0 p1) Io_Semaphore_waitUncancelable.again5) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit) with
    | .br4 => (do
      let i18 ← pure p0
      let i19 ← Zig.load (BitVec 64) 8 i18
      let i20 ← Zig.sub false i19 (1 : BitVec 64)
      let _i21 ← Zig.store (α := BitVec 64) 8 i18 i20
      match ← ((do
        let i23 ← pure p0
        let i24 ← Zig.load (BitVec 64) 8 i23
        let i25 ← pure (i24)
        let i26 ← pure (Zig.gt false i25 (0 : BitVec 64))
        if i26 then (do
          let i28 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
          let _i29 ← Zig.callC (Io_Condition_signal i28 p1)
          pure .br22)
        else (do
          pure .br22)) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit) with
      | .br22 => (do
        let i32 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
        let _i33 ← Zig.callC (Io_Mutex_unlock i32 p1)
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit).run' (default : Io_Semaphore_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Semaphore_waitUncancelable.loop5 Io_Semaphore_waitUncancelable

structure Io_RwLock_lockUncancelableLocals where
  deriving Inhabited

inductive Io_RwLock_lockUncancelableExit where
  | ret
  | br8

-- air2lean-premises: {"IOM-01":[1]}
def Io_RwLock_lockUncancelable (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i2 (2 : BitVec 64)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i5 ← Zig.callC (Io_Mutex_lockUncancelable i4 p1)
    let i6 ← pure p0
    let i7 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i6 (18446744073709551615 : BitVec 64)
    match ← ((do
      let i9 ← pure (i7 &&& (9223372032559808512 : BitVec 64))
      let i10 ← pure (i9)
      let i11 ← pure (i10 != (0 : BitVec 64))
      if i11 then (do
        let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
        let _i14 ← Zig.callC (Io_Semaphore_waitUncancelable i13 p1)
        pure .br8)
      else (do
        pure .br8)) : Zig.CM Tgt Io_RwLock_lockUncancelableLocals Io_RwLock_lockUncancelableExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_RwLock_lockUncancelableLocals Io_RwLock_lockUncancelableExit).run' (default : Io_RwLock_lockUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_RwLock_lockUncancelable

structure Io_RwLock_unlockLocals where
  deriving Inhabited

inductive Io_RwLock_unlockExit where
  | ret

-- air2lean-premises: {"IOM-01":[1]}
def Io_RwLock_unlock (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.atomicRmwC Zig.RmwOp.and false Zig.AtomicOrder.seqCst 8 i2 (18446744073709551614 : BitVec 64)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i5 ← Zig.callC (Io_Mutex_unlock i4 p1)
    pure .ret) : Zig.CM Tgt Io_RwLock_unlockLocals Io_RwLock_unlockExit).run' (default : Io_RwLock_unlockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_RwLock_unlock

structure Io_Semaphore_postLocals where
  deriving Inhabited

inductive Io_Semaphore_postExit where
  | ret

-- air2lean-premises: {"IOM-01":[1]}
def Io_Semaphore_post (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    let i4 ← pure p0
    let i5 ← Zig.load (BitVec 64) 8 i4
    let i6 ← Zig.add false i5 (1 : BitVec 64)
    let _i7 ← Zig.store (α := BitVec 64) 8 i4 i6
    let i8 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
    let _i9 ← Zig.callC (Io_Condition_signal i8 p1)
    let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i11 ← Zig.callC (Io_Mutex_unlock i10 p1)
    pure .ret) : Zig.CM Tgt Io_Semaphore_postLocals Io_Semaphore_postExit).run' (default : Io_Semaphore_postLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_Semaphore_post

structure Io_RwLock_unlockSharedLocals where
  deriving Inhabited

inductive Io_RwLock_unlockSharedExit where
  | ret
  | br8 (v : Bool)
  | br4

-- air2lean-premises: {"IOM-01":[1]}
def Io_RwLock_unlockShared (p0 : Zig.Ptr) (p1 : Zig.Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.atomicRmwC Zig.RmwOp.sub false Zig.AtomicOrder.seqCst 8 i2 (4294967296 : BitVec 64)
    match ← ((do
      let i5 ← pure (i3 &&& (9223372032559808512 : BitVec 64))
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (4294967296 : BitVec 64))
      match ← ((do
        if i7 then (do
          let i10 ← pure (i3 &&& (1 : BitVec 64))
          let i11 ← pure (i10)
          let i12 ← pure (i11 != (0 : BitVec 64))
          pure (.br8 i12))
        else (do
          pure (.br8 false))) : Zig.CM Tgt Io_RwLock_unlockSharedLocals Io_RwLock_unlockSharedExit) with
      | .br8 v8 => (do
        if v8 then (do
          let i16 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
          let _i17 ← Zig.callC (Io_Semaphore_post i16 p1)
          pure .br4)
        else (do
          pure .br4))
      | e => pure e) : Zig.CM Tgt Io_RwLock_unlockSharedLocals Io_RwLock_unlockSharedExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_RwLock_unlockSharedLocals Io_RwLock_unlockSharedExit).run' (default : Io_RwLock_unlockSharedLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_RwLock_unlockShared

structure gateOpenLocals where
  deriving Inhabited

inductive gateOpenExit where
  | ret

-- air2lean-premises: {"IOM-01":[0]}
def gateOpen (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i6 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i5 true)
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i8 ← pure p0
    let i9 ← Zig.load (Zig.Io) 8 i8
    let _i10 ← Zig.callC (Io_Mutex_unlock i7 i9)
    let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i12 ← pure p0
    let i13 ← Zig.load (Zig.Io) 8 i12
    let _i14 ← Zig.callC (Io_Condition_broadcast i11 i13)
    pure .ret) : Zig.CM Tgt gateOpenLocals gateOpenExit).run' (default : gateOpenLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] gateOpen

structure gateWaiterLocals where
  deriving Inhabited

inductive gateWaiterExit where
  | ret
  | br7
  | br5
  | rep6

def gateWaiter.again6 : gateWaiterExit → Bool
  | .rep6 => true
  | _ => false

def gateWaiter.loop6 (p0 : Zig.Ptr) : Zig.CM Tgt gateWaiterLocals gateWaiterExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i8 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let i9 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i8)
    let i10 ← pure (!i9)
    if i10 then (do
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
      let i13 ← pure p0
      let i14 ← Zig.load (Zig.Io) 8 i13
      let i15 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let _i16 ← Zig.callC (Io_Condition_waitUncancelable i12 i14 i15)
      pure .br7)
    else (do
      pure .br5)) : Zig.CM Tgt gateWaiterLocals gateWaiterExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

-- air2lean-premises: {"IOM-01":[0]}
def gateWaiter (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    match ← ((do
      Zig.loop (gateWaiter.loop6 p0) gateWaiter.again6) : Zig.CM Tgt gateWaiterLocals gateWaiterExit) with
    | .br5 => (do
      let i20 ← Zig.callMC (Zig.ptrProject p0 (·.add 28))
      let i21 ← Zig.load (BitVec 32) 4 i20
      let i22 ← Zig.add false i21 (1 : BitVec 32)
      let _i23 ← Zig.store (α := BitVec 32) 4 i20 i22
      let i24 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i25 ← pure p0
      let i26 ← Zig.load (Zig.Io) 8 i25
      let _i27 ← Zig.callC (Io_Mutex_unlock i24 i26)
      pure .ret)
    | e => pure e) : Zig.CM Tgt gateWaiterLocals gateWaiterExit).run' (default : gateWaiterLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] gateWaiter.loop6 gateWaiter

structure gatePairLocals where
  g : Zig.Ptr
  deriving Inhabited

inductive gatePairExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br19 (v : Zig.ThreadId)

-- air2lean-premises: {"IOM-01":[0]}
def gatePair (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 40 8
  let e ← ((do
    let i1 ← pure (← get).g
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := Io_Condition) 4 i6 ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition)
    let i8 ← Zig.callMC (Zig.ptrProject i1 (·.add 32))
    let _i9 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i8 false)
    let i10 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
    let _i11 ← Zig.store (α := BitVec 32) 4 i10 (0 : BitVec 32)
    let i12 ← pure (i1)
    let i13 ← Zig.spawnC (Tgt.gateWaiter i12)
    match i13 with
    | .error _ => (do
      let i15 ← Zig.callRC (Zig.unwrapErr i13)
      let i16 ← pure (i15)
      let i17 ← pure ((.error i16) : Except Zig.ErrName (BitVec 32))
      pure (.ret i17))
    | .ok v14 => (do
      match ← ((do
        let i20 ← pure (i1)
        let i21 ← Zig.spawnC (Tgt.gateWaiter i20)
        let i22 ← pure (Zig.isNonErr i21)
        if i22 then (do
          let i24 ← Zig.callRC (Zig.unwrapPayload i21)
          pure (.br19 i24))
        else (do
          let _i26 ← Zig.callRC (Zig.unwrapErr i21)
          let i27 ← Zig.callRC (Zig.unwrapErr i21)
          let _i28 ← Zig.callC (gateOpen i1)
          let _i29 ← Zig.joinC v14
          let i30 ← pure (i27)
          let i31 ← pure ((.error i30) : Except Zig.ErrName (BitVec 32))
          pure (.ret i31))) : Zig.CM Tgt gatePairLocals gatePairExit) with
      | .br19 v19 => (do
        let _i33 ← Zig.callC (gateOpen i1)
        let _i34 ← Zig.joinC v14
        let _i35 ← Zig.joinC v19
        let i36 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
        let i37 ← Zig.load (BitVec 32) 4 i36
        let i38 ← pure ((.ok i37) : Except Zig.ErrName (BitVec 32))
        pure (.ret i38))
      | e => pure e)) : Zig.CM Tgt gatePairLocals gatePairExit).run' { (default : gatePairLocals) with g := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] gatePair

structure producerLocals where
  deriving Inhabited

inductive producerExit where
  | ret

-- air2lean-premises: {"IOM-01":[0]}
def producer (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i6 ← Zig.store (α := BitVec 32) 4 i5 (7 : BitVec 32)
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 36))
    let _i8 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i7 true)
    let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i10 ← pure p0
    let i11 ← Zig.load (Zig.Io) 8 i10
    let _i12 ← Zig.callC (Io_Mutex_unlock i9 i11)
    let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i14 ← pure p0
    let i15 ← Zig.load (Zig.Io) 8 i14
    let _i16 ← Zig.callC (Io_Condition_signal i13 i15)
    let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 28))
    let i18 ← pure p0
    let i19 ← Zig.load (Zig.Io) 8 i18
    let _i20 ← Zig.callC (Io_Event_set i17 i19)
    pure .ret) : Zig.CM Tgt producerLocals producerExit).run' (default : producerLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] producer

structure handoffLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive handoffExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br25
  | br23
  | rep24

def handoff.again24 : handoffExit → Bool
  | .rep24 => true
  | _ => false

def handoff.loop24 (p0 : Zig.Io) (i1 : Zig.Ptr) : Zig.CM Tgt handoffLocals handoffExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i26 ← Zig.callMC (Zig.ptrProject i1 (·.add 36))
    let i27 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i26)
    let i28 ← pure (!i27)
    if i28 then (do
      let i30 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
      let i31 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
      let _i32 ← Zig.callC (Io_Condition_waitUncancelable i30 p0 i31)
      pure .br25)
    else (do
      pure .br23)) : Zig.CM Tgt handoffLocals handoffExit) with
  | .br25 => (do
    pure .rep24)
  | e => pure e

-- air2lean-premises: {"IOM-01":[0]}
def handoff (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 40 8
  let e ← ((do
    let i1 ← pure (← get).b
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := Io_Condition) 4 i6 ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition)
    let i8 ← Zig.callMC (Zig.ptrProject i1 (·.add 36))
    let _i9 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i8 false)
    let i10 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
    let _i11 ← Zig.store (α := Io_Event) 4 i10 Io_Event.unset
    let i12 ← Zig.callMC (Zig.ptrProject i1 (·.add 32))
    let _i13 ← Zig.store (α := BitVec 32) 4 i12 (0 : BitVec 32)
    let i14 ← pure (i1)
    let i15 ← Zig.spawnC (Tgt.producer i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (BitVec 32))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
      let _i22 ← Zig.callC (Io_Mutex_lockUncancelable i21 p0)
      match ← ((do
        Zig.loop (handoff.loop24 p0 i1) handoff.again24) : Zig.CM Tgt handoffLocals handoffExit) with
      | .br23 => (do
        let i36 ← Zig.callMC (Zig.ptrProject i1 (·.add 32))
        let i37 ← Zig.load (BitVec 32) 4 i36
        let i38 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
        let _i39 ← Zig.callC (Io_Mutex_unlock i38 p0)
        let i40 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
        let _i41 ← Zig.callC (Io_Event_waitUncancelable i40 p0)
        let _i42 ← Zig.joinC v16
        let i43 ← pure ((.ok i37) : Except Zig.ErrName (BitVec 32))
        pure (.ret i43))
      | e => pure e)) : Zig.CM Tgt handoffLocals handoffExit).run' { (default : handoffLocals) with b := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] handoff.loop24 handoff

structure producerAllLocals where
  deriving Inhabited

inductive producerAllExit where
  | ret

-- air2lean-premises: {"IOM-01":[0]}
def producerAll (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i6 ← Zig.store (α := BitVec 32) 4 i5 (7 : BitVec 32)
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 36))
    let _i8 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i7 true)
    let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i10 ← pure p0
    let i11 ← Zig.load (Zig.Io) 8 i10
    let _i12 ← Zig.callC (Io_Mutex_unlock i9 i11)
    let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i14 ← pure p0
    let i15 ← Zig.load (Zig.Io) 8 i14
    let _i16 ← Zig.callC (Io_Condition_broadcast i13 i15)
    let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 28))
    let i18 ← pure p0
    let i19 ← Zig.load (Zig.Io) 8 i18
    let _i20 ← Zig.callC (Io_Event_set i17 i19)
    pure .ret) : Zig.CM Tgt producerAllLocals producerAllExit).run' (default : producerAllLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] producerAll

structure handoffAllLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive handoffAllExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br25
  | br23
  | rep24

def handoffAll.again24 : handoffAllExit → Bool
  | .rep24 => true
  | _ => false

def handoffAll.loop24 (p0 : Zig.Io) (i1 : Zig.Ptr) : Zig.CM Tgt handoffAllLocals handoffAllExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i26 ← Zig.callMC (Zig.ptrProject i1 (·.add 36))
    let i27 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i26)
    let i28 ← pure (!i27)
    if i28 then (do
      let i30 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
      let i31 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
      let _i32 ← Zig.callC (Io_Condition_waitUncancelable i30 p0 i31)
      pure .br25)
    else (do
      pure .br23)) : Zig.CM Tgt handoffAllLocals handoffAllExit) with
  | .br25 => (do
    pure .rep24)
  | e => pure e

-- air2lean-premises: {"IOM-01":[0]}
def handoffAll (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 40 8
  let e ← ((do
    let i1 ← pure (← get).b
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := Io_Condition) 4 i6 ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition)
    let i8 ← Zig.callMC (Zig.ptrProject i1 (·.add 36))
    let _i9 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i8 false)
    let i10 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
    let _i11 ← Zig.store (α := Io_Event) 4 i10 Io_Event.unset
    let i12 ← Zig.callMC (Zig.ptrProject i1 (·.add 32))
    let _i13 ← Zig.store (α := BitVec 32) 4 i12 (0 : BitVec 32)
    let i14 ← pure (i1)
    let i15 ← Zig.spawnC (Tgt.producerAll i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (BitVec 32))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
      let _i22 ← Zig.callC (Io_Mutex_lockUncancelable i21 p0)
      match ← ((do
        Zig.loop (handoffAll.loop24 p0 i1) handoffAll.again24) : Zig.CM Tgt handoffAllLocals handoffAllExit) with
      | .br23 => (do
        let i36 ← Zig.callMC (Zig.ptrProject i1 (·.add 32))
        let i37 ← Zig.load (BitVec 32) 4 i36
        let i38 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
        let _i39 ← Zig.callC (Io_Mutex_unlock i38 p0)
        let i40 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
        let _i41 ← Zig.callC (Io_Event_waitUncancelable i40 p0)
        let _i42 ← Zig.joinC v16
        let i43 ← pure ((.ok i37) : Except Zig.ErrName (BitVec 32))
        pure (.ret i43))
      | e => pure e)) : Zig.CM Tgt handoffAllLocals handoffAllExit).run' { (default : handoffAllLocals) with b := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] handoffAll.loop24 handoffAll

structure workLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive workExit where
  | ret
  | br6
  | br3
  | rep4

def work.again4 : workExit → Bool
  | .rep4 => true
  | _ => false

def work.loop4 (p0 : Zig.Ptr) : Zig.CM Tgt workLocals workExit := do
  Zig.callMC Zig.tick
  let i5 ← pure ((← get).local1)
  match ← ((do
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i7 (2 : BitVec 64))
    if i8 then (do
      let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i11 ← pure p0
      let i12 ← Zig.load (Zig.Io) 8 i11
      let _i13 ← Zig.callC (Io_Mutex_lockUncancelable i10 i12)
      let i14 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
      let i15 ← Zig.load (BitVec 32) 4 i14
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← Zig.store (α := BitVec 32) 4 i14 i16
      let i18 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i19 ← pure p0
      let i20 ← Zig.load (Zig.Io) 8 i19
      let _i21 ← Zig.callC (Io_Mutex_unlock i18 i20)
      pure .br6)
    else (do
      pure .br3)) : Zig.CM Tgt workLocals workExit) with
  | .br6 => (do
    let i24 ← Zig.add false i5 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local1 := i24 })
    pure .rep4)
  | e => pure e

-- air2lean-premises: {"IOM-01":[0]}
def work (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (work.loop4 p0) work.again4) : Zig.CM Tgt workLocals workExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt workLocals workExit).run' (default : workLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] work.loop4 work

structure mutexCounterLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive mutexCounterExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

-- air2lean-premises: {"IOM-01":[0]}
def mutexCounter (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).c
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (0 : BitVec 32)
    let i8 ← pure (i1)
    let i9 ← Zig.spawnC (Tgt.work i8)
    match i9 with
    | .error _ => (do
      let i11 ← Zig.callRC (Zig.unwrapErr i9)
      let i12 ← pure (i11)
      let i13 ← pure ((.error i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))
    | .ok v10 => (do
      let _i15 ← Zig.callC (work i1)
      let _i16 ← Zig.joinC v10
      let i17 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
      let i18 ← Zig.load (BitVec 32) 4 i17
      let i19 ← pure ((.ok i18) : Except Zig.ErrName (BitVec 32))
      pure (.ret i19))) : Zig.CM Tgt mutexCounterLocals mutexCounterExit).run' { (default : mutexCounterLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] mutexCounter

structure readSharedLocals where
  deriving Inhabited

inductive readSharedExit where
  | ret (v : BitVec 32)

-- air2lean-premises: {"IOM-01":[0]}
def readShared (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_RwLock_lockSharedUncancelable i1 i3)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 56))
    let i6 ← Zig.load (BitVec 32) 4 i5
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i8 ← pure p0
    let i9 ← Zig.load (Zig.Io) 8 i8
    let _i10 ← Zig.callC (Io_RwLock_unlockShared i7 i9)
    pure (.ret i6)) : Zig.CM Tgt readSharedLocals readSharedExit).run' (default : readSharedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] readShared

structure writerLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive writerExit where
  | ret
  | br6
  | br3
  | rep4

def writer.again4 : writerExit → Bool
  | .rep4 => true
  | _ => false

def writer.loop4 (p0 : Zig.Ptr) : Zig.CM Tgt writerLocals writerExit := do
  Zig.callMC Zig.tick
  let i5 ← pure ((← get).local1)
  match ← ((do
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i7 (2 : BitVec 64))
    if i8 then (do
      let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i11 ← pure p0
      let i12 ← Zig.load (Zig.Io) 8 i11
      let _i13 ← Zig.callC (Io_RwLock_lockUncancelable i10 i12)
      let i14 ← Zig.callMC (Zig.ptrProject p0 (·.add 56))
      let i15 ← Zig.load (BitVec 32) 4 i14
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← Zig.store (α := BitVec 32) 4 i14 i16
      let i18 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i19 ← pure p0
      let i20 ← Zig.load (Zig.Io) 8 i19
      let _i21 ← Zig.callC (Io_RwLock_unlock i18 i20)
      pure .br6)
    else (do
      pure .br3)) : Zig.CM Tgt writerLocals writerExit) with
  | .br6 => (do
    let i24 ← Zig.add false i5 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local1 := i24 })
    pure .rep4)
  | e => pure e

-- air2lean-premises: {"IOM-01":[0]}
def writer (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (writer.loop4 p0) writer.again4) : Zig.CM Tgt writerLocals writerExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt writerLocals writerExit).run' (default : writerLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] writer.loop4 writer

structure rwLockReadLocals where
  sh : Zig.Ptr
  deriving Inhabited

inductive rwLockReadExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

-- air2lean-premises: {"IOM-01":[0]}
def rwLockRead (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 64 8
  let e ← ((do
    let i1 ← pure (← get).sh
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_RwLock) 8 i4 ({ state := (0 : BitVec 64), mutex := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), semaphore := ({ mutex := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), cond := ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition), permits := (0 : BitVec 64) } : Io_Semaphore) } : Io_RwLock)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 56))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (0 : BitVec 32)
    let i8 ← pure (i1)
    let i9 ← Zig.spawnC (Tgt.writer i8)
    match i9 with
    | .error _ => (do
      let i11 ← Zig.callRC (Zig.unwrapErr i9)
      let i12 ← pure (i11)
      let i13 ← pure ((.error i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))
    | .ok v10 => (do
      let i15 ← Zig.callC (readShared i1)
      let _i16 ← Zig.joinC v10
      let i17 ← Zig.mul false (10 : BitVec 32) i15
      let i18 ← Zig.callC (readShared i1)
      let i19 ← Zig.add false i17 i18
      let i20 ← pure ((.ok i19) : Except Zig.ErrName (BitVec 32))
      pure (.ret i20))) : Zig.CM Tgt rwLockReadLocals rwLockReadExit).run' { (default : rwLockReadLocals) with sh := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] rwLockRead

structure rwLockSnapshotPairLocals where
  sh : Zig.Ptr
  deriving Inhabited

inductive rwLockSnapshotPairExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

-- air2lean-premises: {"IOM-01":[0]}
def rwLockSnapshotPair (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 64 8
  let e ← ((do
    let i1 ← pure (← get).sh
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_RwLock) 8 i4 ({ state := (0 : BitVec 64), mutex := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), semaphore := ({ mutex := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), cond := ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition), permits := (0 : BitVec 64) } : Io_Semaphore) } : Io_RwLock)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 56))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (0 : BitVec 32)
    let i8 ← pure (i1)
    let i9 ← Zig.spawnC (Tgt.writer i8)
    match i9 with
    | .error _ => (do
      let i11 ← Zig.callRC (Zig.unwrapErr i9)
      let i12 ← pure (i11)
      let i13 ← pure ((.error i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))
    | .ok v10 => (do
      let i15 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
      let _i16 ← Zig.callC (Io_RwLock_lockSharedUncancelable i15 p0)
      let i17 ← Zig.callMC (Zig.ptrProject i1 (·.add 56))
      let i18 ← Zig.load (BitVec 32) 4 i17
      let i19 ← Zig.callMC (Zig.ptrProject i1 (·.add 56))
      let i20 ← Zig.load (BitVec 32) 4 i19
      let i21 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
      let _i22 ← Zig.callC (Io_RwLock_unlockShared i21 p0)
      let _i23 ← Zig.joinC v10
      let i24 ← Zig.mul false (10 : BitVec 32) i18
      let i25 ← Zig.add false i24 i20
      let i26 ← pure ((.ok i25) : Except Zig.ErrName (BitVec 32))
      pure (.ret i26))) : Zig.CM Tgt rwLockSnapshotPairLocals rwLockSnapshotPairExit).run' { (default : rwLockSnapshotPairLocals) with sh := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] rwLockSnapshotPair

structure semWorkLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive semWorkExit where
  | ret
  | br6
  | br3
  | rep4

def semWork.again4 : semWorkExit → Bool
  | .rep4 => true
  | _ => false

def semWork.loop4 (p0 : Zig.Ptr) : Zig.CM Tgt semWorkLocals semWorkExit := do
  Zig.callMC Zig.tick
  let i5 ← pure ((← get).local1)
  match ← ((do
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i7 (2 : BitVec 64))
    if i8 then (do
      let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i11 ← pure p0
      let i12 ← Zig.load (Zig.Io) 8 i11
      let _i13 ← Zig.callC (Io_Semaphore_waitUncancelable i10 i12)
      let i14 ← Zig.callMC (Zig.ptrProject p0 (·.add 40))
      let i15 ← Zig.load (BitVec 32) 4 i14
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← Zig.store (α := BitVec 32) 4 i14 i16
      let i18 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i19 ← pure p0
      let i20 ← Zig.load (Zig.Io) 8 i19
      let _i21 ← Zig.callC (Io_Semaphore_post i18 i20)
      pure .br6)
    else (do
      pure .br3)) : Zig.CM Tgt semWorkLocals semWorkExit) with
  | .br6 => (do
    let i24 ← Zig.add false i5 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local1 := i24 })
    pure .rep4)
  | e => pure e

-- air2lean-premises: {"IOM-01":[0]}
def semWork (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (semWork.loop4 p0) semWork.again4) : Zig.CM Tgt semWorkLocals semWorkExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt semWorkLocals semWorkExit).run' (default : semWorkLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] semWork.loop4 semWork

structure semaphoreCounterLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive semaphoreCounterExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

-- air2lean-premises: {"IOM-01":[0]}
def semaphoreCounter (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 48 8
  let e ← ((do
    let i1 ← pure (← get).c
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Semaphore) 8 i4 ({ mutex := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), cond := ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition), permits := (1 : BitVec 64) } : Io_Semaphore)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 40))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (0 : BitVec 32)
    let i8 ← pure (i1)
    let i9 ← Zig.spawnC (Tgt.semWork i8)
    match i9 with
    | .error _ => (do
      let i11 ← Zig.callRC (Zig.unwrapErr i9)
      let i12 ← pure (i11)
      let i13 ← pure ((.error i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))
    | .ok v10 => (do
      let _i15 ← Zig.callC (semWork i1)
      let _i16 ← Zig.joinC v10
      let i17 ← Zig.callMC (Zig.ptrProject i1 (·.add 40))
      let i18 ← Zig.load (BitVec 32) 4 i17
      let i19 ← pure ((.ok i18) : Except Zig.ErrName (BitVec 32))
      pure (.ret i19))) : Zig.CM Tgt semaphoreCounterLocals semaphoreCounterExit).run' { (default : semaphoreCounterLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] semaphoreCounter

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .gateWaiter a => discard (gateWaiter a)
  | .producer a => discard (producer a)
  | .producerAll a => discard (producerAll a)
  | .work a => discard (work a)
  | .writer a => discard (writer a)
  | .semWork a => discard (semWork a)

attribute [zig_run] dispatch

end Sync.Gen.V0_16_0.H_64617277696e