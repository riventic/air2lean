-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace TwoLocks.Mutant.LockOrder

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

structure Pair where
  io : Zig.Io
  a : Io_Mutex
  x : BitVec 32
  b : Io_Mutex
  y : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Pair :=
  Zig.Enc.record 32 8 (fun (v : Pair) => (v.io, v.a, v.x, v.b, v.y)) (fun t => ({ io := t.1, a := t.2.1, x := t.2.2.1, b := t.2.2.2.1, y := t.2.2.2.2 } : Pair)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 20 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.last 28 (inferInstance : Zig.Enc (BitVec 32)))))))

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
  | work (a : Zig.Ptr)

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

structure bothLocals where
  deriving Inhabited

inductive bothExit where
  | ret

-- air2lean-premises: {"IOM-01":[0]}
def both (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i6 ← Zig.load (BitVec 32) 4 i5
    let i7 ← Zig.add false i6 (1 : BitVec 32)
    let _i8 ← Zig.store (α := BitVec 32) 4 i5 i7
    let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i10 ← pure p0
    let i11 ← Zig.load (Zig.Io) 8 i10
    let _i12 ← Zig.callC (Io_Mutex_lockUncancelable i9 i11)
    let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 28))
    let i14 ← Zig.load (BitVec 32) 4 i13
    let i15 ← Zig.add false i14 (1 : BitVec 32)
    let _i16 ← Zig.store (α := BitVec 32) 4 i13 i15
    let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i18 ← pure p0
    let i19 ← Zig.load (Zig.Io) 8 i18
    let _i20 ← Zig.callC (Io_Mutex_unlock i17 i19)
    let i21 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i22 ← pure p0
    let i23 ← Zig.load (Zig.Io) 8 i22
    let _i24 ← Zig.callC (Io_Mutex_unlock i21 i23)
    pure .ret) : Zig.CM Tgt bothLocals bothExit).run' (default : bothLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] both

structure innerLocals where
  deriving Inhabited

inductive innerExit where
  | ret

-- air2lean-premises: {"IOM-01":[0]}
def inner (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i6 ← pure p0
    let i7 ← Zig.load (Zig.Io) 8 i6
    let _i8 ← Zig.callC (Io_Mutex_lockUncancelable i5 i7)
    let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 28))
    let i10 ← Zig.load (BitVec 32) 4 i9
    let i11 ← Zig.add false i10 (1 : BitVec 32)
    let _i12 ← Zig.store (α := BitVec 32) 4 i9 i11
    let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i14 ← pure p0
    let i15 ← Zig.load (Zig.Io) 8 i14
    let _i16 ← Zig.callC (Io_Mutex_unlock i13 i15)
    let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i18 ← pure p0
    let i19 ← Zig.load (Zig.Io) 8 i18
    let _i20 ← Zig.callC (Io_Mutex_unlock i17 i19)
    pure .ret) : Zig.CM Tgt innerLocals innerExit).run' (default : innerLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] inner

structure readLocals where
  deriving Inhabited

inductive readExit where
  | ret (v : BitVec 32)

-- air2lean-premises: {"IOM-01":[0]}
def read (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Io) 8 i2
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i1 i3)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i6 ← Zig.load (BitVec 32) 4 i5
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i8 ← pure p0
    let i9 ← Zig.load (Zig.Io) 8 i8
    let _i10 ← Zig.callC (Io_Mutex_lockUncancelable i7 i9)
    let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 28))
    let i12 ← Zig.load (BitVec 32) 4 i11
    let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i14 ← pure p0
    let i15 ← Zig.load (Zig.Io) 8 i14
    let _i16 ← Zig.callC (Io_Mutex_unlock i13 i15)
    let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i18 ← pure p0
    let i19 ← Zig.load (Zig.Io) 8 i18
    let _i20 ← Zig.callC (Io_Mutex_unlock i17 i19)
    let i21 ← Zig.mul false (10 : BitVec 32) i6
    let i22 ← Zig.add false i21 i12
    pure (.ret i22)) : Zig.CM Tgt readLocals readExit).run' (default : readLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] read

structure workLocals where
  deriving Inhabited

inductive workExit where
  | ret

-- air2lean-premises: {"IOM-01":[0]}
def work (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i1 ← Zig.callC (both p0)
    let _i2 ← Zig.callC (inner p0)
    pure .ret) : Zig.CM Tgt workLocals workExit).run' (default : workLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] work

structure twoLocksLocals where
  p : Zig.Ptr
  deriving Inhabited

inductive twoLocksExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

-- air2lean-premises: {"IOM-01":[0]}
def twoLocks (p0 : Zig.Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 32 8
  let e ← ((do
    let i1 ← pure (← get).p
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (0 : BitVec 32)
    let i8 ← Zig.callMC (Zig.ptrProject i1 (·.add 24))
    let _i9 ← Zig.store (α := Io_Mutex) 4 i8 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i10 ← Zig.callMC (Zig.ptrProject i1 (·.add 28))
    let _i11 ← Zig.store (α := BitVec 32) 4 i10 (0 : BitVec 32)
    let i12 ← pure (i1)
    let i13 ← Zig.spawnC (Tgt.work i12)
    match i13 with
    | .error _ => (do
      let i15 ← Zig.callRC (Zig.unwrapErr i13)
      let i16 ← pure (i15)
      let i17 ← pure ((.error i16) : Except Zig.ErrName (BitVec 32))
      pure (.ret i17))
    | .ok v14 => (do
      let _i19 ← Zig.callC (work i1)
      let _i20 ← Zig.joinC v14
      let i21 ← Zig.callC (read i1)
      let i22 ← pure ((.ok i21) : Except Zig.ErrName (BitVec 32))
      pure (.ret i22))) : Zig.CM Tgt twoLocksLocals twoLocksExit).run' { (default : twoLocksLocals) with p := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] twoLocks

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .work a => discard (work a)

attribute [zig_run] dispatch

end TwoLocks.Mutant.LockOrder