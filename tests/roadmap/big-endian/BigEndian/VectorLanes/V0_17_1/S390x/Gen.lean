-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"arch11","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["dfp_packed_conversion","dfp_zoned_conversion","distinct_ops","enhanced_dat_2","execution_hint","fast_serialization","fp_extension","high_word","interlocked_access1","load_and_trap","load_and_zero_rightmost_byte","load_store_on_cond","load_store_on_cond_2","message_security_assist_extension3","message_security_assist_extension4","message_security_assist_extension5","miscellaneous_extensions","population_count","processor_assist","reset_reference_bits_multiple","transactional_execution","vector"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"s390x-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace BigEndian.VectorLanes.V0_17_1.S390x

open scoped Zig.BigEndian

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure arrayLaneLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive arrayLaneExit where
  | ret (v : BitVec 12)

def arrayLane (p0 : Zig.Vec (BitVec 12) 3) (p1 : Zig.Vec (BitVec 12) 3) : Zig.MemM (BitVec 12) := do
  let s2 ← Zig.allocStack 16 8
  let e ← ((do
    let i2 ← pure (← get).a
    let i3 ← pure i2
    let _i4 ← Zig.store (α := Zig.Vec (BitVec 12) 3) 8 i3 p0
    let i5 ← Zig.callM (Zig.ptrProject i2 (·.elem 8 (1 : BitVec 64)))
    let _i6 ← Zig.store (α := Zig.Vec (BitVec 12) 3) 8 i5 p1
    let i7 ← Zig.callM (Zig.ptrProject i2 (·.elem 8 (1 : BitVec 64)))
    let i8 ← pure i7
    let i9 ← Zig.loadLaneOf .big (BitVec 12) 5 2 12 i8
    pure (.ret i9)) : Zig.MM arrayLaneLocals arrayLaneExit).run' { (default : arrayLaneLocals) with a := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] arrayLane

structure boolLaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive boolLaneExit where
  | ret (v : Bool)

def boolLane (p0 : Zig.Vec (Bool) 5) : Zig.MemM (Bool) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← Zig.store (α := Zig.Vec (Bool) 5) 1 i1 p0
    let i3 ← pure i1
    let i4 ← Zig.loadLaneOf .big (Bool) 1 1 1 i3
    pure (.ret i4)) : Zig.MM boolLaneLocals boolLaneExit).run' { (default : boolLaneLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] boolLane

structure boolSetLaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive boolSetLaneExit where
  | ret (v : Zig.Vec (Bool) 16)

def boolSetLane (p0 : Zig.Vec (Bool) 16) (p1 : Bool) : Zig.MemM (Zig.Vec (Bool) 16) := do
  let s2 ← Zig.allocStack 2 2
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := Zig.Vec (Bool) 16) 2 i2 p0
    let i4 ← pure i2
    let _i5 ← Zig.storeLaneOf .big (α := Bool) 2 1 0 i4 p1
    let i6 ← Zig.load (Zig.Vec (Bool) 16) 2 i2
    pure (.ret i6)) : Zig.MM boolSetLaneLocals boolSetLaneExit).run' { (default : boolSetLaneLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] boolSetLane

structure buildDownLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive buildDownExit where
  | ret (v : Zig.Vec (BitVec 9) 4)

def buildDown (p0 : BitVec 9) (p1 : BitVec 9) (p2 : BitVec 9) (p3 : BitVec 9) : Zig.MemM (Zig.Vec (BitVec 9) 4) := do
  let s4 ← Zig.allocStack 8 8
  let e ← ((do
    let i4 ← pure (← get).v
    let _i5 ← Zig.storeUndef (Zig.Vec (BitVec 9) 4) 8 i4
    let i6 ← pure i4
    let _i7 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 0 i6 p3
    let i8 ← pure i4
    let _i9 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 9 i8 p2
    let i10 ← pure i4
    let _i11 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 18 i10 p1
    let i12 ← pure i4
    let _i13 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 27 i12 p0
    let i14 ← Zig.load (Zig.Vec (BitVec 9) 4) 8 i4
    pure (.ret i14)) : Zig.MM buildDownLocals buildDownExit).run' { (default : buildDownLocals) with v := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] buildDown

structure buildInitLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive buildInitExit where
  | ret (v : Zig.Vec (BitVec 9) 4)

def buildInit (p0 : BitVec 9) (p1 : BitVec 9) (p2 : BitVec 9) (p3 : BitVec 9) : Zig.MemM (Zig.Vec (BitVec 9) 4) := do
  let s4 ← Zig.allocStack 8 8
  let e ← ((do
    let i4 ← pure (← get).v
    let i5 ← pure i4
    let _i6 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 27 i5 p0
    let i7 ← pure i4
    let _i8 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 18 i7 p1
    let i9 ← pure i4
    let _i10 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 9 i9 p2
    let i11 ← pure i4
    let _i12 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 0 i11 p3
    let i13 ← Zig.load (Zig.Vec (BitVec 9) 4) 8 i4
    pure (.ret i13)) : Zig.MM buildInitLocals buildInitExit).run' { (default : buildInitLocals) with v := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] buildInit

structure buildUpLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive buildUpExit where
  | ret (v : Zig.Vec (BitVec 9) 4)

def buildUp (p0 : BitVec 9) (p1 : BitVec 9) (p2 : BitVec 9) (p3 : BitVec 9) : Zig.MemM (Zig.Vec (BitVec 9) 4) := do
  let s4 ← Zig.allocStack 8 8
  let e ← ((do
    let i4 ← pure (← get).v
    let _i5 ← Zig.storeUndef (Zig.Vec (BitVec 9) 4) 8 i4
    let i6 ← pure i4
    let _i7 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 27 i6 p0
    let i8 ← pure i4
    let _i9 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 18 i8 p1
    let i10 ← pure i4
    let _i11 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 9 i10 p2
    let i12 ← pure i4
    let _i13 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 0 i12 p3
    let i14 ← Zig.load (Zig.Vec (BitVec 9) 4) 8 i4
    pure (.ret i14)) : Zig.MM buildUpLocals buildUpExit).run' { (default : buildUpLocals) with v := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] buildUp

structure i9LaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i9LaneExit where
  | ret (v : BitVec 9)

def i9Lane (p0 : Zig.Vec (BitVec 9) 2) : Zig.MemM (BitVec 9) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← Zig.store (α := Zig.Vec (BitVec 9) 2) 4 i1 p0
    let i3 ← pure i1
    let i4 ← Zig.loadLaneOf .big (BitVec 9) 3 2 9 i3
    pure (.ret i4)) : Zig.MM i9LaneLocals i9LaneExit).run' { (default : i9LaneLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] i9Lane

structure i9SetLaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i9SetLaneExit where
  | ret (v : Zig.Vec (BitVec 9) 2)

def i9SetLane (p0 : Zig.Vec (BitVec 9) 2) (p1 : BitVec 9) : Zig.MemM (Zig.Vec (BitVec 9) 2) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := Zig.Vec (BitVec 9) 2) 4 i2 p0
    let i4 ← pure i2
    let _i5 ← Zig.storeLaneOf .big (α := BitVec 9) 3 2 0 i4 p1
    let i6 ← Zig.load (Zig.Vec (BitVec 9) 2) 4 i2
    pure (.ret i6)) : Zig.MM i9SetLaneLocals i9SetLaneExit).run' { (default : i9SetLaneLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] i9SetLane

structure u12LaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u12LaneExit where
  | ret (v : BitVec 12)

def u12Lane (p0 : Zig.Vec (BitVec 12) 3) : Zig.MemM (BitVec 12) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← Zig.store (α := Zig.Vec (BitVec 12) 3) 8 i1 p0
    let i3 ← pure i1
    let i4 ← Zig.loadLaneOf .big (BitVec 12) 5 2 24 i3
    pure (.ret i4)) : Zig.MM u12LaneLocals u12LaneExit).run' { (default : u12LaneLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] u12Lane

structure u12SetLaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u12SetLaneExit where
  | ret (v : Zig.Vec (BitVec 12) 3)

def u12SetLane (p0 : Zig.Vec (BitVec 12) 3) (p1 : BitVec 12) : Zig.MemM (Zig.Vec (BitVec 12) 3) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := Zig.Vec (BitVec 12) 3) 8 i2 p0
    let i4 ← pure i2
    let _i5 ← Zig.storeLaneOf .big (α := BitVec 12) 5 2 0 i4 p1
    let i6 ← Zig.load (Zig.Vec (BitVec 12) 3) 8 i2
    pure (.ret i6)) : Zig.MM u12SetLaneLocals u12SetLaneExit).run' { (default : u12SetLaneLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u12SetLane

structure u16SetLaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u16SetLaneExit where
  | ret (v : Zig.Vec (BitVec 16) 3)

def u16SetLane (p0 : Zig.Vec (BitVec 16) 3) (p1 : BitVec 16) : Zig.MemM (Zig.Vec (BitVec 16) 3) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := Zig.Vec (BitVec 16) 3) 8 i2 p0
    let i4 ← pure i2
    let _i5 ← Zig.storeLaneOf .big (α := BitVec 16) 6 2 32 i4 p1
    let i6 ← Zig.load (Zig.Vec (BitVec 16) 3) 8 i2
    pure (.ret i6)) : Zig.MM u16SetLaneLocals u16SetLaneExit).run' { (default : u16SetLaneLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u16SetLane

structure u1SetLaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u1SetLaneExit where
  | ret (v : Zig.Vec (BitVec 1) 8)

def u1SetLane (p0 : Zig.Vec (BitVec 1) 8) (p1 : BitVec 1) : Zig.MemM (Zig.Vec (BitVec 1) 8) := do
  let s2 ← Zig.allocStack 1 1
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := Zig.Vec (BitVec 1) 8) 1 i2 p0
    let i4 ← pure i2
    let _i5 ← Zig.storeLaneOf .big (α := BitVec 1) 1 1 1 i4 p1
    let i6 ← Zig.load (Zig.Vec (BitVec 1) 8) 1 i2
    pure (.ret i6)) : Zig.MM u1SetLaneLocals u1SetLaneExit).run' { (default : u1SetLaneLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u1SetLane

structure u24LaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u24LaneExit where
  | ret (v : BitVec 24)

def u24Lane (p0 : Zig.Vec (BitVec 24) 2) : Zig.MemM (BitVec 24) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← Zig.store (α := Zig.Vec (BitVec 24) 2) 8 i1 p0
    let i3 ← pure i1
    let i4 ← Zig.loadLaneOf .big (BitVec 24) 6 4 0 i3
    pure (.ret i4)) : Zig.MM u24LaneLocals u24LaneExit).run' { (default : u24LaneLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] u24Lane

structure u4LaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u4LaneExit where
  | ret (v : BitVec 4)

def u4Lane (p0 : Zig.Vec (BitVec 4) 4) : Zig.MemM (BitVec 4) := do
  let s1 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← Zig.store (α := Zig.Vec (BitVec 4) 4) 2 i1 p0
    let i3 ← pure i1
    let i4 ← Zig.loadLaneOf .big (BitVec 4) 2 1 0 i3
    pure (.ret i4)) : Zig.MM u4LaneLocals u4LaneExit).run' { (default : u4LaneLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] u4Lane

structure u4SetLaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u4SetLaneExit where
  | ret (v : Zig.Vec (BitVec 4) 4)

def u4SetLane (p0 : Zig.Vec (BitVec 4) 4) (p1 : BitVec 4) : Zig.MemM (Zig.Vec (BitVec 4) 4) := do
  let s2 ← Zig.allocStack 2 2
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := Zig.Vec (BitVec 4) 4) 2 i2 p0
    let i4 ← pure i2
    let _i5 ← Zig.storeLaneOf .big (α := BitVec 4) 2 1 12 i4 p1
    let i6 ← Zig.load (Zig.Vec (BitVec 4) 4) 2 i2
    pure (.ret i6)) : Zig.MM u4SetLaneLocals u4SetLaneExit).run' { (default : u4SetLaneLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u4SetLane

structure u9LaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u9LaneExit where
  | ret (v : BitVec 9)

def u9Lane (p0 : Zig.Vec (BitVec 9) 4) : Zig.MemM (BitVec 9) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← Zig.store (α := Zig.Vec (BitVec 9) 4) 8 i1 p0
    let i3 ← pure i1
    let i4 ← Zig.loadLaneOf .big (BitVec 9) 5 2 9 i3
    pure (.ret i4)) : Zig.MM u9LaneLocals u9LaneExit).run' { (default : u9LaneLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] u9Lane

structure u9SetLaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u9SetLaneExit where
  | ret (v : Zig.Vec (BitVec 9) 4)

def u9SetLane (p0 : Zig.Vec (BitVec 9) 4) (p1 : BitVec 9) : Zig.MemM (Zig.Vec (BitVec 9) 4) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := Zig.Vec (BitVec 9) 4) 8 i2 p0
    let i4 ← pure i2
    let _i5 ← Zig.storeLaneOf .big (α := BitVec 9) 5 2 18 i4 p1
    let i6 ← Zig.load (Zig.Vec (BitVec 9) 4) 8 i2
    pure (.ret i6)) : Zig.MM u9SetLaneLocals u9SetLaneExit).run' { (default : u9SetLaneLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u9SetLane

end BigEndian.VectorLanes.V0_17_1.S390x