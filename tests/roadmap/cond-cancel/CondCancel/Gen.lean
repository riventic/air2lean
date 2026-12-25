-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace CondCancel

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

structure Shared where
  io : Zig.Io
  m : Io_Mutex
  c : Io_Condition
  ready : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Shared :=
  Zig.Enc.record 32 8 (fun (v : Shared) => (v.io, v.m, v.c, v.ready)) (fun t => ({ io := t.1, m := t.2.1, c := t.2.2.1, ready := t.2.2.2 } : Shared)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 20 (inferInstance : Zig.Enc (Io_Condition)) (Zig.Enc.Parts.last 28 (Zig.boolEncLoose)))))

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
  | nudge (a : Zig.Ptr)
  | waitReady (a : Zig.Ptr)
  | waitOnce_task (taskGroup : Zig.Ptr) (a : Zig.Ptr)
  | waitOrQuit_task (taskGroup : Zig.Ptr) (a : Zig.Ptr)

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

structure waitOnceLocals where
  deriving Inhabited

inductive waitOnceExit where
  | ret
  | br5

-- air2lean-premises: {"IOM-01":[0]}
def waitOnce (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    match ← ((do
      let i6 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
      let i7 ← pure p0
      let i8 ← Zig.load (Zig.Io) 8 i7
      let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i10 ← Zig.callC (Io_Condition_wait i6 i8 i9)
      let i11 ← pure (Zig.isNonErr i10)
      if i11 then (do
        pure .br5)
      else (do
        let _i14 ← Zig.callRC (Zig.unwrapErr i10)
        pure .br5)) : Zig.CM Tgt waitOnceLocals waitOnceExit) with
    | .br5 => (do
      let i16 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i17 ← pure p0
      let i18 ← Zig.load (Zig.Io) 8 i17
      let _i19 ← Zig.callC (Io_Mutex_unlock i16 i18)
      pure .ret)
    | e => pure e) : Zig.CM Tgt waitOnceLocals waitOnceExit).run' (default : waitOnceLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] waitOnce

structure nudgeLocals where
  deriving Inhabited

inductive nudgeExit where
  | ret

-- air2lean-premises: {"IOM-01":[0]}
def nudge (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Condition_signal i1 i3)
    pure .ret) : Zig.CM Tgt nudgeLocals nudgeExit).run' (default : nudgeLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] nudge

structure waitReadyLocals where
  deriving Inhabited

inductive waitReadyExit where
  | ret
  | br7
  | br5
  | rep6

def waitReady.again6 : waitReadyExit → Bool
  | .rep6 => true
  | _ => false

def waitReady.loop6 (p0 : Zig.Ptr) : Zig.CM Tgt waitReadyLocals waitReadyExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i8 ← Zig.callMC (Zig.ptrProject p0 (·.add 28))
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
      pure .br5)) : Zig.CM Tgt waitReadyLocals waitReadyExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

-- air2lean-premises: {"IOM-01":[0]}
def waitReady (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    match ← ((do
      Zig.loop (waitReady.loop6 p0) waitReady.again6) : Zig.CM Tgt waitReadyLocals waitReadyExit) with
    | .br5 => (do
      let i20 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i21 ← pure p0
      let i22 ← Zig.load (Zig.Io) 8 i21
      let _i23 ← Zig.callC (Io_Mutex_unlock i20 i22)
      pure .ret)
    | e => pure e) : Zig.CM Tgt waitReadyLocals waitReadyExit).run' (default : waitReadyLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] waitReady.loop6 waitReady

structure cancelThenWaitLocals where
  s : Zig.Ptr
  g : Zig.Ptr
  deriving Inhabited

inductive cancelThenWaitExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br19 (v : Zig.ThreadId)

-- air2lean-premises: {"IOM-01":[0]}
def cancelThenWait (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 32 8
  let s10 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).s
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := Io_Condition) 4 i6 ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition)
    let i8 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
    let _i9 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i8 false)
    let i10 ← pure (← get).g
    let _i11 ← Zig.store (α := Zig.IoGroup) 8 i10 Zig.IoGroup.init
    let i12 ← pure (i1)
    let i13 ← Zig.groupConcurrentC i10 p0 (Tgt.waitOnce_task i10 i12)
    match i13 with
    | .error _ => (do
      let i15 ← Zig.callRC (Zig.unwrapErr i13)
      let i16 ← pure (i15)
      let i17 ← pure ((.error i16) : Except Zig.ErrName (BitVec 32))
      pure (.ret i17))
    | .ok _v14 => (do
      match ← ((do
        let i20 ← pure (i1)
        let i21 ← Zig.spawnC (Tgt.nudge i20)
        let i22 ← pure (Zig.isNonErr i21)
        if i22 then (do
          let i24 ← Zig.callRC (Zig.unwrapPayload i21)
          pure (.br19 i24))
        else (do
          let _i26 ← Zig.callRC (Zig.unwrapErr i21)
          let i27 ← Zig.callRC (Zig.unwrapErr i21)
          let _i28 ← Zig.groupCancelC i10 p0
          let i29 ← pure (i27)
          let i30 ← pure ((.error i29) : Except Zig.ErrName (BitVec 32))
          pure (.ret i30))) : Zig.CM Tgt cancelThenWaitLocals cancelThenWaitExit) with
      | .br19 v19 => (do
        let _i32 ← Zig.groupCancelC i10 p0
        let _i33 ← Zig.joinC v19
        let i34 ← pure (i1)
        let i35 ← Zig.spawnC (Tgt.waitReady i34)
        match i35 with
        | .error _ => (do
          let i37 ← Zig.callRC (Zig.unwrapErr i35)
          let i38 ← pure (i37)
          let i39 ← pure ((.error i38) : Except Zig.ErrName (BitVec 32))
          pure (.ret i39))
        | .ok v36 => (do
          let i41 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
          let _i42 ← Zig.callC (Io_Mutex_lockUncancelable i41 p0)
          let i43 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
          let _i44 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i43 true)
          let i45 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
          let _i46 ← Zig.callC (Io_Mutex_unlock i45 p0)
          let i47 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
          let _i48 ← Zig.callC (Io_Condition_signal i47 p0)
          let _i49 ← Zig.joinC v36
          pure (.ret (.ok (1 : BitVec 32) : Except Zig.ErrName (BitVec 32)))))
      | e => pure e)) : Zig.CM Tgt cancelThenWaitLocals cancelThenWaitExit).run' { (default : cancelThenWaitLocals) with s := s1, g := s10 }
  Zig.free s10
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cancelThenWait

structure waitOrQuitLocals where
  deriving Inhabited

inductive waitOrQuitExit where
  | ret
  | br12
  | br7
  | br5
  | rep6

def waitOrQuit.again6 : waitOrQuitExit → Bool
  | .rep6 => true
  | _ => false

def waitOrQuit.loop6 (p0 : Zig.Ptr) : Zig.CM Tgt waitOrQuitLocals waitOrQuitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i8 ← Zig.callMC (Zig.ptrProject p0 (·.add 28))
    let i9 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i8)
    let i10 ← pure (!i9)
    if i10 then (do
      match ← ((do
        let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
        let i14 ← pure p0
        let i15 ← Zig.load (Zig.Io) 8 i14
        let i16 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
        let i17 ← Zig.callC (Io_Condition_wait i13 i15 i16)
        let i18 ← pure (Zig.isNonErr i17)
        if i18 then (do
          pure .br12)
        else (do
          let _i21 ← Zig.callRC (Zig.unwrapErr i17)
          let i22 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
          let i23 ← pure p0
          let i24 ← Zig.load (Zig.Io) 8 i23
          let _i25 ← Zig.callC (Io_Mutex_unlock i22 i24)
          pure .ret)) : Zig.CM Tgt waitOrQuitLocals waitOrQuitExit) with
      | .br12 => (do
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.CM Tgt waitOrQuitLocals waitOrQuitExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

-- air2lean-premises: {"IOM-01":[0]}
def waitOrQuit (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    match ← ((do
      Zig.loop (waitOrQuit.loop6 p0) waitOrQuit.again6) : Zig.CM Tgt waitOrQuitLocals waitOrQuitExit) with
    | .br5 => (do
      let i30 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i31 ← pure p0
      let i32 ← Zig.load (Zig.Io) 8 i31
      let _i33 ← Zig.callC (Io_Mutex_unlock i30 i32)
      pure .ret)
    | e => pure e) : Zig.CM Tgt waitOrQuitLocals waitOrQuitExit).run' (default : waitOrQuitLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] waitOrQuit.loop6 waitOrQuit

structure cancelWhileSignaledLocals where
  s : Zig.Ptr
  g : Zig.Ptr
  deriving Inhabited

inductive cancelWhileSignaledExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

-- air2lean-premises: {"IOM-01":[0]}
def cancelWhileSignaled (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 32 8
  let s10 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).s
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := Io_Condition) 4 i6 ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition)
    let i8 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
    let _i9 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i8 false)
    let i10 ← pure (← get).g
    let _i11 ← Zig.store (α := Zig.IoGroup) 8 i10 Zig.IoGroup.init
    let i12 ← pure (i1)
    let i13 ← Zig.groupConcurrentC i10 p0 (Tgt.waitOrQuit_task i10 i12)
    match i13 with
    | .error _ => (do
      let i15 ← Zig.callRC (Zig.unwrapErr i13)
      let i16 ← pure (i15)
      let i17 ← pure ((.error i16) : Except Zig.ErrName (BitVec 32))
      pure (.ret i17))
    | .ok _v14 => (do
      let _i19 ← Zig.callC (nudge i1)
      let _i20 ← Zig.groupCancelC i10 p0
      pure (.ret (.ok (1 : BitVec 32) : Except Zig.ErrName (BitVec 32))))) : Zig.CM Tgt cancelWhileSignaledLocals cancelWhileSignaledExit).run' { (default : cancelWhileSignaledLocals) with s := s1, g := s10 }
  Zig.free s10
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] cancelWhileSignaled

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .nudge a => discard (nudge a)
  | .waitReady a => discard (waitReady a)
  | .waitOnce_task taskGroup a => Zig.ConcM.groupTask taskGroup (discard (waitOnce a))
  | .waitOrQuit_task taskGroup a => Zig.ConcM.groupTask taskGroup (discard (waitOrQuit a))

attribute [zig_run] dispatch

end CondCancel