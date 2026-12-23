-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace PointerWidth.Atomics.V0_16_0.X64

structure P where
  lo : BitVec 4
  hi : BitVec 12
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed P 16 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 16 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 16 <<< 4)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 4 }

instance : Zig.Enc P where
  size := 2
  align := 2
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

inductive E where
  | a
  | b
  | c
  deriving Repr, Inhabited, DecidableEq

def E.toBits : E → BitVec 8
  | .a => (0 : BitVec 8)
  | .b => (1 : BitVec 8)
  | .c => (2 : BitVec 8)

def E.tags : Zig.TagTree E :=
  (.node (.node .nil 0 .a .nil) 1 .b (.node .nil 2 .c .nil))

def E.ofInt? (v : Int) : Option E := Zig.TagTree.find? E.tags v

def E.isNamed (_ : E) : Bool := true

instance : Zig.Packed E 8 where
  toBits := E.toBits
  ofBits b := (E.ofInt? (Zig.val false b)).getD default
  valid b := (E.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc E where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    match E.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure atomic_Value_usize where
  raw : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_usize :=
  Zig.Enc.record 8 8 (fun (v : atomic_Value_usize) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_usize)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

inductive Io_Threaded_Thread_Status__enum_1 where
  | none
  | parked
  | blocked
  | blocked_alertable
  | canceling
  | canceled
  | blocked_canceling
  | blocked_alertable_canceling
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_Thread_Status__enum_1.toBits : Io_Threaded_Thread_Status__enum_1 → BitVec 3
  | .none => (0 : BitVec 3)
  | .parked => (1 : BitVec 3)
  | .blocked => (3 : BitVec 3)
  | .blocked_alertable => (2 : BitVec 3)
  | .canceling => (6 : BitVec 3)
  | .canceled => (7 : BitVec 3)
  | .blocked_canceling => (5 : BitVec 3)
  | .blocked_alertable_canceling => (4 : BitVec 3)

def Io_Threaded_Thread_Status__enum_1.tags : Zig.TagTree Io_Threaded_Thread_Status__enum_1 :=
  (.node (.node (.node (.node .nil 0 .none .nil) 1 .parked .nil) 2 .blocked_alertable (.node .nil 3 .blocked .nil)) 4 .blocked_alertable_canceling (.node (.node .nil 5 .blocked_canceling .nil) 6 .canceling (.node .nil 7 .canceled .nil)))

def Io_Threaded_Thread_Status__enum_1.ofInt? (v : Int) : Option Io_Threaded_Thread_Status__enum_1 := Zig.TagTree.find? Io_Threaded_Thread_Status__enum_1.tags v

def Io_Threaded_Thread_Status__enum_1.isNamed (_ : Io_Threaded_Thread_Status__enum_1) : Bool := true

instance : Zig.Packed Io_Threaded_Thread_Status__enum_1 3 where
  toBits := Io_Threaded_Thread_Status__enum_1.toBits
  ofBits b := (Io_Threaded_Thread_Status__enum_1.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Threaded_Thread_Status__enum_1.ofInt? (Zig.val false b)).isSome

structure Io_Threaded_AwaitableId where
  bits : BitVec 61
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_AwaitableId.null : Io_Threaded_AwaitableId := ⟨(0 : BitVec 61)⟩
def Io_Threaded_AwaitableId.all_ones : Io_Threaded_AwaitableId := ⟨(2305843009213693951 : BitVec 61)⟩

def Io_Threaded_AwaitableId.toBits (e : Io_Threaded_AwaitableId) : BitVec 61 := e.bits

def Io_Threaded_AwaitableId.ofInt? (v : Int) : Option Io_Threaded_AwaitableId :=
  if 0 ≤ v ∧ v ≤ 2305843009213693951 then Option.some ⟨BitVec.ofInt 61 v⟩ else Option.none

def Io_Threaded_AwaitableId.tags : Zig.TagTree Io_Threaded_AwaitableId :=
  (.node (.node .nil 0 .null .nil) 2305843009213693951 .all_ones .nil)

def Io_Threaded_AwaitableId.isNamed (e : Io_Threaded_AwaitableId) : Bool :=
  (Zig.TagTree.find? Io_Threaded_AwaitableId.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Io_Threaded_AwaitableId 61 where
  toBits := Io_Threaded_AwaitableId.toBits
  ofBits b := ⟨b⟩

structure Io_Threaded_Thread_Status where
  cancelation : Io_Threaded_Thread_Status__enum_1
  awaitable : Io_Threaded_AwaitableId
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_Threaded_Thread_Status 64 where
  toBits v := ((Zig.Packed.toBits v.cancelation).setWidth 64 <<< 0) ||| ((Zig.Packed.toBits v.awaitable).setWidth 64 <<< 3)
  ofBits b := { cancelation := Zig.Packed.get b 0, awaitable := Zig.Packed.get b 3 }
  valid b := Zig.Packed.validAt (Io_Threaded_Thread_Status__enum_1) b 0 && Zig.Packed.validAt (Io_Threaded_AwaitableId) b 3

structure atomic_Value_Io_Threaded_Thread_Status where
  raw : Io_Threaded_Thread_Status
  deriving Repr, Inhabited, DecidableEq

inductive Io_Threaded_Future_Status__enum_1 where
  | pending
  | pending_awaited
  | pending_canceled
  | done
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_Future_Status__enum_1.toBits : Io_Threaded_Future_Status__enum_1 → BitVec 2
  | .pending => (0 : BitVec 2)
  | .pending_awaited => (1 : BitVec 2)
  | .pending_canceled => (3 : BitVec 2)
  | .done => (2 : BitVec 2)

def Io_Threaded_Future_Status__enum_1.tags : Zig.TagTree Io_Threaded_Future_Status__enum_1 :=
  (.node (.node (.node .nil 0 .pending .nil) 1 .pending_awaited .nil) 2 .done (.node .nil 3 .pending_canceled .nil))

def Io_Threaded_Future_Status__enum_1.ofInt? (v : Int) : Option Io_Threaded_Future_Status__enum_1 := Zig.TagTree.find? Io_Threaded_Future_Status__enum_1.tags v

def Io_Threaded_Future_Status__enum_1.isNamed (_ : Io_Threaded_Future_Status__enum_1) : Bool := true

instance : Zig.Packed Io_Threaded_Future_Status__enum_1 2 where
  toBits := Io_Threaded_Future_Status__enum_1.toBits
  ofBits b := (Io_Threaded_Future_Status__enum_1.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Threaded_Future_Status__enum_1.ofInt? (Zig.val false b)).isSome

structure Io_Threaded_Thread_PackedPtr where
  bits : BitVec 62
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_Thread_PackedPtr.null : Io_Threaded_Thread_PackedPtr := ⟨(0 : BitVec 62)⟩
def Io_Threaded_Thread_PackedPtr.all_ones : Io_Threaded_Thread_PackedPtr := ⟨(4611686018427387903 : BitVec 62)⟩

def Io_Threaded_Thread_PackedPtr.toBits (e : Io_Threaded_Thread_PackedPtr) : BitVec 62 := e.bits

def Io_Threaded_Thread_PackedPtr.ofInt? (v : Int) : Option Io_Threaded_Thread_PackedPtr :=
  if 0 ≤ v ∧ v ≤ 4611686018427387903 then Option.some ⟨BitVec.ofInt 62 v⟩ else Option.none

def Io_Threaded_Thread_PackedPtr.tags : Zig.TagTree Io_Threaded_Thread_PackedPtr :=
  (.node (.node .nil 0 .null .nil) 4611686018427387903 .all_ones .nil)

def Io_Threaded_Thread_PackedPtr.isNamed (e : Io_Threaded_Thread_PackedPtr) : Bool :=
  (Zig.TagTree.find? Io_Threaded_Thread_PackedPtr.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Io_Threaded_Thread_PackedPtr 62 where
  toBits := Io_Threaded_Thread_PackedPtr.toBits
  ofBits b := ⟨b⟩

structure Io_Threaded_Future_Status where
  tag : Io_Threaded_Future_Status__enum_1
  thread : Io_Threaded_Thread_PackedPtr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_Threaded_Future_Status 64 where
  toBits v := ((Zig.Packed.toBits v.tag).setWidth 64 <<< 0) ||| ((Zig.Packed.toBits v.thread).setWidth 64 <<< 2)
  ofBits b := { tag := Zig.Packed.get b 0, thread := Zig.Packed.get b 2 }
  valid b := Zig.Packed.validAt (Io_Threaded_Future_Status__enum_1) b 0 && Zig.Packed.validAt (Io_Threaded_Thread_PackedPtr) b 2

structure atomic_Value_Io_Threaded_Future_Status where
  raw : Io_Threaded_Future_Status
  deriving Repr, Inhabited, DecidableEq

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: atomics.wb
  ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.Enc.encode (false : Bool)), 1, .global),
  -- 1: atomics.we
  (Zig.Enc.encode (E.a : E), 1, .global),
  -- 2: atomics.w32s
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 3: atomics.wi
  (Zig.Enc.encode ((0 : BitVec 64) : BitVec 64), 8, .global),
  -- 4: atomics.wp
  (Zig.Enc.encode ((Zig.Packed.ofBits (0 : BitVec 16) : P) : P), 2, .global),
  -- 5: atomics.w16
  (Zig.Enc.encode ((0 : BitVec 16) : BitVec 16), 2, .global),
  -- 6: atomics.w32
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 7: atomics.w8
  (Zig.Enc.encode ((0 : BitVec 8) : BitVec 8), 1, .global),
  -- 8: atomics.wu
  (Zig.Enc.encode ((0 : BitVec 64) : BitVec 64), 8, .global),
  -- 9: atomics.av
  (Zig.Enc.encode (({ raw := (0 : BitVec 64) } : atomic_Value_usize) : atomic_Value_usize), 8, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

structure atomic_Value_Io_Threaded_Future_Status_initLocals where
  local1 : atomic_Value_Io_Threaded_Future_Status
  deriving Inhabited

inductive atomic_Value_Io_Threaded_Future_Status_initExit where
  | ret (v : atomic_Value_Io_Threaded_Future_Status)

def atomic_Value_Io_Threaded_Future_Status_init (p0 : Io_Threaded_Future_Status) : Zig.Result (atomic_Value_Io_Threaded_Future_Status) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with raw := p0 } })
    pure (.ret (← get).local1)) : Zig.M atomic_Value_Io_Threaded_Future_Status_initLocals atomic_Value_Io_Threaded_Future_Status_initExit).run' (default : atomic_Value_Io_Threaded_Future_Status_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] atomic_Value_Io_Threaded_Future_Status_init

structure atomic_Value_Io_Threaded_Thread_Status_initLocals where
  local1 : atomic_Value_Io_Threaded_Thread_Status
  deriving Inhabited

inductive atomic_Value_Io_Threaded_Thread_Status_initExit where
  | ret (v : atomic_Value_Io_Threaded_Thread_Status)

def atomic_Value_Io_Threaded_Thread_Status_init (p0 : Io_Threaded_Thread_Status) : Zig.Result (atomic_Value_Io_Threaded_Thread_Status) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with raw := p0 } })
    pure (.ret (← get).local1)) : Zig.M atomic_Value_Io_Threaded_Thread_Status_initLocals atomic_Value_Io_Threaded_Thread_Status_initExit).run' (default : atomic_Value_Io_Threaded_Thread_Status_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] atomic_Value_Io_Threaded_Thread_Status_init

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

structure boolOpsLocals where
  deriving Inhabited

inductive boolOpsExit where
  | ret (v : BitVec 8)

def boolOps (p0 : Bool) : Zig.ConcM Tgt (BitVec 8) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreAsC Zig.AtomicOrder.seqCst 1 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let i2 ← pure (!p0)
    let i3 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.seqCst 1 (⟨some 0, 0⟩ : Zig.Ptr) i2
    let i4 ← pure (if i3 then 1 else 0 : BitVec 1)
    let i5 ← Zig.intCast false false 8 i4 (safe := false)
    let i6 ← Zig.mul false i5 (2 : BitVec 8)
    let i7 ← Zig.atomicLoadAsC (Bool) Zig.AtomicOrder.seqCst 1 (⟨some 0, 0⟩ : Zig.Ptr)
    let i8 ← pure (if i7 then 1 else 0 : BitVec 1)
    let i9 ← Zig.intCast false false 8 i8 (safe := false)
    let i10 ← Zig.add false i6 i9
    pure (.ret i10)) : Zig.CM Tgt boolOpsLocals boolOpsExit).run' (default : boolOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] boolOps

structure enumOpsLocals where
  deriving Inhabited

inductive enumOpsExit where
  | ret (v : BitVec 8)
  | br8 (v : BitVec 8)

def enumOps  : Zig.ConcM Tgt (BitVec 8) := do
  let e ← ((do
    let _i0 ← Zig.atomicStoreAsC Zig.AtomicOrder.seqCst 1 (⟨some 1, 0⟩ : Zig.Ptr) E.b
    let i1 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.seqCst 1 (⟨some 1, 0⟩ : Zig.Ptr) E.c
    let i2 ← Zig.cmpxchgAsC Zig.AtomicOrder.seqCst Zig.AtomicOrder.seqCst 1 (⟨some 1, 0⟩ : Zig.Ptr) E.c E.a
    let i3 ← pure (E.toBits i1)
    let i4 ← Zig.mul false i3 (16 : BitVec 8)
    let i5 ← Zig.atomicLoadAsC (E) Zig.AtomicOrder.seqCst 1 (⟨some 1, 0⟩ : Zig.Ptr)
    let i6 ← pure (E.toBits i5)
    let i7 ← Zig.add false i4 i6
    match ← ((do
      let i9 ← pure ((i2).isNone)
      if i9 then (do
        pure (.br8 (0 : BitVec 8)))
      else (do
        pure (.br8 (128 : BitVec 8)))) : Zig.CM Tgt enumOpsLocals enumOpsExit) with
    | .br8 v8 => (do
      let i13 ← Zig.add false i7 v8
      pure (.ret i13))
    | e => pure e) : Zig.CM Tgt enumOpsLocals enumOpsExit).run' (default : enumOpsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] enumOps

structure i32MinLocals where
  deriving Inhabited

inductive i32MinExit where
  | ret (v : BitVec 32)

def i32Min (p0 : BitVec 32) (p1 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 4 (⟨some 2, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicRmwC Zig.RmwOp.min true Zig.AtomicOrder.seqCst 4 (⟨some 2, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.seqCst 4 (⟨some 2, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.CM Tgt i32MinLocals i32MinExit).run' (default : i32MinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] i32Min

structure isizeMaxMinLocals where
  deriving Inhabited

inductive isizeMaxMinExit where
  | ret (v : BitVec 64)

def isizeMaxMin (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i3 ← Zig.atomicStoreC Zig.AtomicOrder.relaxed 8 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let _i4 ← Zig.atomicRmwC Zig.RmwOp.max true Zig.AtomicOrder.relaxed 8 (⟨some 3, 0⟩ : Zig.Ptr) p1
    let _i5 ← Zig.atomicRmwC Zig.RmwOp.min true Zig.AtomicOrder.relaxed 8 (⟨some 3, 0⟩ : Zig.Ptr) p2
    let i6 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.relaxed 8 (⟨some 3, 0⟩ : Zig.Ptr)
    pure (.ret i6)) : Zig.CM Tgt isizeMaxMinLocals isizeMaxMinExit).run' (default : isizeMaxMinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] isizeMaxMin

structure packedOpsLocals where
  deriving Inhabited

inductive packedOpsExit where
  | ret (v : BitVec 16)

def packedOps (p0 : BitVec 4) (p1 : BitVec 12) : Zig.ConcM Tgt (BitVec 16) := do
  let e ← ((do
    let i2 ← pure { lo := p0, hi := p1 : P }
    let _i3 ← Zig.atomicStoreAsC Zig.AtomicOrder.seqCst 2 (⟨some 4, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.atomicLoadAsC (P) Zig.AtomicOrder.seqCst 2 (⟨some 4, 0⟩ : Zig.Ptr)
    let i5 ← pure ((i4).hi)
    let i6 ← Zig.intCast false false 16 i5 (safe := false)
    let i7 ← Zig.mul false i6 (16 : BitVec 16)
    let i8 ← pure ((i4).lo)
    let i9 ← Zig.intCast false false 16 i8 (safe := false)
    let i10 ← Zig.add false i7 i9
    pure (.ret i10)) : Zig.CM Tgt packedOpsLocals packedOpsExit).run' (default : packedOpsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] packedOps

structure u16BitsLocals where
  deriving Inhabited

inductive u16BitsExit where
  | ret (v : BitVec 16)

def u16Bits (p0 : BitVec 16) (p1 : BitVec 16) : Zig.ConcM Tgt (BitVec 16) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 2 (⟨some 5, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicRmwC Zig.RmwOp.xor false Zig.AtomicOrder.seqCst 2 (⟨some 5, 0⟩ : Zig.Ptr) p1
    let _i4 ← Zig.atomicRmwC Zig.RmwOp.or false Zig.AtomicOrder.seqCst 2 (⟨some 5, 0⟩ : Zig.Ptr) (257 : BitVec 16)
    let _i5 ← Zig.atomicRmwC Zig.RmwOp.and false Zig.AtomicOrder.seqCst 2 (⟨some 5, 0⟩ : Zig.Ptr) (32759 : BitVec 16)
    let i6 ← Zig.atomicLoadC (n := 16) Zig.AtomicOrder.seqCst 2 (⟨some 5, 0⟩ : Zig.Ptr)
    pure (.ret i6)) : Zig.CM Tgt u16BitsLocals u16BitsExit).run' (default : u16BitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] u16Bits

structure u32MaxXchgLocals where
  deriving Inhabited

inductive u32MaxXchgExit where
  | ret (v : BitVec 32)

def u32MaxXchg (p0 : BitVec 32) (p1 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 4 (⟨some 6, 0⟩ : Zig.Ptr) p0
    let i3 ← Zig.atomicRmwC Zig.RmwOp.max false Zig.AtomicOrder.seqCst 4 (⟨some 6, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.atomicRmwC Zig.RmwOp.xchg false Zig.AtomicOrder.seqCst 4 (⟨some 6, 0⟩ : Zig.Ptr) (7 : BitVec 32)
    let i5 ← pure (i3 ^^^ i4)
    let i6 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.seqCst 4 (⟨some 6, 0⟩ : Zig.Ptr)
    let i7 ← pure (i5 ^^^ i6)
    pure (.ret i7)) : Zig.CM Tgt u32MaxXchgLocals u32MaxXchgExit).run' (default : u32MaxXchgLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] u32MaxXchg

structure u8NandLocals where
  deriving Inhabited

inductive u8NandExit where
  | ret (v : BitVec 8)

def u8Nand (p0 : BitVec 8) (p1 : BitVec 8) : Zig.ConcM Tgt (BitVec 8) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 1 (⟨some 7, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicRmwC Zig.RmwOp.nand false Zig.AtomicOrder.seqCst 1 (⟨some 7, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.atomicLoadC (n := 8) Zig.AtomicOrder.relaxed 1 (⟨some 7, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.CM Tgt u8NandLocals u8NandExit).run' (default : u8NandLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] u8Nand

structure usizeAddLocals where
  deriving Inhabited

inductive usizeAddExit where
  | ret (v : BitVec 64)

def usizeAdd (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.CM Tgt usizeAddLocals usizeAddExit).run' (default : usizeAddLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] usizeAdd

structure usizeBytesLocals where
  deriving Inhabited

inductive usizeBytesExit where
  | ret (v : BitVec 64)

def usizeBytes (p0 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (BitVec 8) 1 (⟨some 8, 0⟩ : Zig.Ptr)
    let i3 ← Zig.intCast false false 64 i2 (safe := false)
    let i4 ← Zig.add false (2048 : BitVec 64) i3
    pure (.ret i4)) : Zig.CM Tgt usizeBytesLocals usizeBytesExit).run' (default : usizeBytesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] usizeBytes

structure usizeCasLocals where
  deriving Inhabited

inductive usizeCasExit where
  | ret (v : BitVec 64)
  | br3
  | br9 (v : BitVec 64)

def usizeCas (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr) p0
    match ← ((do
      let i4 ← Zig.cmpxchgC Zig.AtomicOrder.seqCst Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr) p0 p1
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        pure (.ret (1 : BitVec 64)))
      else (do
        pure .br3)) : Zig.CM Tgt usizeCasLocals usizeCasExit) with
    | .br3 => (do
      match ← ((do
        let i10 ← Zig.cmpxchgC Zig.AtomicOrder.seqCst Zig.AtomicOrder.relaxed 8 (⟨some 8, 0⟩ : Zig.Ptr) p0 p0
        let i11 ← pure ((i10).isSome)
        if i11 then (do
          let i13 ← Zig.optPayload i10
          pure (.br9 i13))
        else (do
          pure (.br9 (2 : BitVec 64)))) : Zig.CM Tgt usizeCasLocals usizeCasExit) with
      | .br9 v9 => (do
        pure (.ret v9))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt usizeCasLocals usizeCasExit).run' (default : usizeCasLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] usizeCas

structure usizeCasWeakLocals where
  deriving Inhabited

inductive usizeCasWeakExit where
  | ret (v : BitVec 64)
  | br3 (v : BitVec 64)

def usizeCasWeak (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 8 (⟨some 8, 0⟩ : Zig.Ptr) p0
    match ← ((do
      let i4 ← pure (Zig.addWrap p0 (1 : BitVec 64))
      let i5 ← Zig.cmpxchgWeakC Zig.AtomicOrder.acqRel Zig.AtomicOrder.relaxed 8 (⟨some 8, 0⟩ : Zig.Ptr) i4 p1
      let i6 ← pure ((i5).isSome)
      if i6 then (do
        let i8 ← Zig.optPayload i5
        pure (.br3 i8))
      else (do
        pure (.br3 (0 : BitVec 64)))) : Zig.CM Tgt usizeCasWeakLocals usizeCasWeakExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.CM Tgt usizeCasWeakLocals usizeCasWeakExit).run' (default : usizeCasWeakLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] usizeCasWeak

structure usizeSubLocals where
  deriving Inhabited

inductive usizeSubExit where
  | ret (v : BitVec 64)

def usizeSub (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreC Zig.AtomicOrder.release 8 (⟨some 8, 0⟩ : Zig.Ptr) p0
    let i3 ← Zig.atomicRmwC Zig.RmwOp.sub false Zig.AtomicOrder.acqRel 8 (⟨some 8, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.acquire 8 (⟨some 8, 0⟩ : Zig.Ptr)
    let i5 ← pure (i3 ^^^ i4)
    pure (.ret i5)) : Zig.CM Tgt usizeSubLocals usizeSubExit).run' (default : usizeSubLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] usizeSub

structure valueFetchLocals where
  deriving Inhabited

inductive valueFetchExit where
  | ret (v : BitVec 64)
  | br2
  | br5 (v : BitVec 64)
  | br8 (v : BitVec 64)
  | br11 (v : BitVec 64)

def valueFetch (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let _i3 ← Zig.atomicStoreC Zig.AtomicOrder.seqCst 8 (⟨some 9, 0⟩ : Zig.Ptr) p0
      pure .br2) : Zig.CM Tgt valueFetchLocals valueFetchExit) with
    | .br2 => (do
      match ← ((do
        let i6 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.relaxed 8 (⟨some 9, 0⟩ : Zig.Ptr) p1
        pure (.br5 i6)) : Zig.CM Tgt valueFetchLocals valueFetchExit) with
      | .br5 _v5 => (do
        match ← ((do
          let i9 ← Zig.atomicRmwC Zig.RmwOp.sub false Zig.AtomicOrder.release 8 (⟨some 9, 0⟩ : Zig.Ptr) (1 : BitVec 64)
          pure (.br8 i9)) : Zig.CM Tgt valueFetchLocals valueFetchExit) with
        | .br8 v8 => (do
          match ← ((do
            let i12 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.acquire 8 (⟨some 9, 0⟩ : Zig.Ptr)
            pure (.br11 i12)) : Zig.CM Tgt valueFetchLocals valueFetchExit) with
          | .br11 v11 => (do
            let i14 ← pure (Zig.addWrap v8 v11)
            pure (.ret i14))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt valueFetchLocals valueFetchExit).run' (default : valueFetchLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] valueFetch

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end PointerWidth.Atomics.V0_16_0.X64