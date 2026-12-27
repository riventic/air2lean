-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace NanBits.V0_14_1

structure FU where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def FU.get_f (u : FU) : Zig.Result (Zig.F32) := Zig.Raw.get (Zig.F32) u.bytes

def FU.set_f (v : Zig.F32) (u : FU) : FU :=
  ⟨Zig.Raw.set u.bytes v⟩

def FU.get_i (u : FU) : Zig.Result (BitVec 32) := Zig.Raw.get (BitVec 32) u.bytes

def FU.set_i (v : BitVec 32) (u : FU) : FU :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc FU where
  size := 4
  align := 4
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

structure FS where
  f : Zig.F32
  k : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc FS :=
  Zig.Enc.record 8 4 (fun (v : FS) => (v.f, v.k)) (fun t => ({ f := t.1, k := t.2 } : FS)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.F32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

inductive FUTag where
  | f
  | i
  deriving Repr, Inhabited, DecidableEq

def FUTag.toBits : FUTag → BitVec 1
  | .f => (0 : BitVec 1)
  | .i => (1 : BitVec 1)

def FUTag.tags : Zig.TagTree FUTag :=
  (.node (.node .nil 0 .f .nil) 1 .i .nil)

def FUTag.ofInt? (v : Int) : Option FUTag := Zig.TagTree.find? FUTag.tags v

def FUTag.isNamed (_ : FUTag) : Bool := true

instance : Zig.Packed FUTag 1 where
  toBits := FUTag.toBits
  ofBits b := (FUTag.ofInt? (Zig.val false b)).getD default
  valid b := (FUTag.ofInt? (Zig.val false b)).isSome

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: nan_bits.gnan
  ((Zig.Enc.encode (2141192193 : BitVec 32)), 4, .global),
  -- 1: nan_bits.g32
  (Zig.Enc.encode ((Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) : Zig.F32), 4, .global),
  -- 2: nan_bits.g64
  (Zig.Enc.encode ((Zig.Float.ofBits (0 : BitVec 64) : Zig.F64) : Zig.F64), 8, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure arrayCastLocals where
  deriving Inhabited

inductive arrayCastExit where
  | ret (v : BitVec 64)

def arrayCast (p0 : Zig.F32) (p1 : Zig.F32) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.div p0 p1)
    let i3 ← pure (#v[i2, (Zig.Float.ofBits (1065353216 : BitVec 32) : Zig.F32)] : Vector (Zig.F32) 2)
    let i4 ← Zig.reprCast (BitVec 64) (i3 : Vector (Zig.F32) 2)
    pure (.ret i4)) : Zig.M arrayCastLocals arrayCastExit).run' (default : arrayCastLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] arrayCast

structure constGlobalLocals where
  deriving Inhabited

inductive constGlobalExit where
  | ret (v : BitVec 32)

def constGlobal  : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i0 ← Zig.load (BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr)
    pure (.ret i0)) : Zig.MM constGlobalLocals constGlobalExit).run' (default : constGlobalLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] constGlobal

structure constStoreLocals where
  deriving Inhabited

inductive constStoreExit where
  | ret (v : BitVec 32)

def constStore  : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i0 ← Zig.storeBytes (⟨some 1, 0⟩ : Zig.Ptr) 4 (Zig.Enc.encode (2141192194 : BitVec 32))
    let i1 ← Zig.load (BitVec 32) 4 (⟨some 1, 0⟩ : Zig.Ptr)
    pure (.ret i1)) : Zig.MM constStoreLocals constStoreExit).run' (default : constStoreLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] constStore

structure copyBytesLocals where
  local3 : Zig.Ptr
  i : Zig.Ptr
  deriving Inhabited

inductive copyBytesExit where
  | ret (v : BitVec 32)
  | br17

def copyBytes (p0 : Zig.F32) (p1 : Zig.F32) : Zig.MemM (BitVec 32) := do
  let s3 ← Zig.allocStack 4 4
  let s6 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (Zig.Float.div p0 p1)
    let i3 ← pure (← get).local3
    let _i4 ← Zig.store (α := Zig.F32) 4 i3 i2
    let i5 ← pure (i3)
    let i6 ← pure (← get).i
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (0 : BitVec 32)
    let i8 ← pure (i6)
    let i9 ← pure (i5)
    let i10 ← pure (i8)
    let i11 ← pure (i9)
    let i12 ← Zig.callM (Zig.ptrProject i11 (·.elem 1 (4 : BitVec 64)))
    let i13 ← Zig.callM (Zig.ptrProject i10 (·.elem 1 (4 : BitVec 64)))
    let i14 ← Zig.callM (Zig.ptrLe i12 i10)
    let i15 ← Zig.callM (Zig.ptrLe i13 i9)
    let i16 ← pure (i14 || i15)
    match ← ((do
      if i16 then (do
        pure .br17)
      else (do
        throw (.site copyBytesLocals 20 .panic))) : Zig.MM copyBytesLocals copyBytesExit) with
    | .br17 => (do
      let _i22 ← Zig.callM (Zig.memcpy 1 1 1 i8 i9 (4 : BitVec 64) (4 : BitVec 64))
      let i23 ← Zig.load (BitVec 32) 4 i6
      pure (.ret i23))
    | e => pure e) : Zig.MM copyBytesLocals copyBytesExit).run' { (default : copyBytesLocals) with local3 := s3, i := s6 }
  Zig.free s6
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] copyBytes

structure finiteBitsLocals where
  deriving Inhabited

inductive finiteBitsExit where
  | ret (v : BitVec 32)

def finiteBits (p0 : Zig.F32) (p1 : Zig.F32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.div p0 p1)
    let _i3 ← Zig.store (α := Zig.F32) 4 (⟨some 1, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.load (BitVec 32) 4 (⟨some 1, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.MM finiteBitsLocals finiteBitsExit).run' (default : finiteBitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] finiteBits

structure laneStoreLocals where
  deriving Inhabited

inductive laneStoreExit where
  | ret (v : BitVec 32)

def laneStore (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.F32) (p3 : Zig.F32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i4 ← pure p0
    let i5 ← pure (Zig.Float.div p2 p3)
    let _i6 ← Zig.store (α := Zig.F32) 4 i4 i5
    let i7 ← Zig.load (BitVec 32) 4 p1
    pure (.ret i7)) : Zig.MM laneStoreLocals laneStoreExit).run' (default : laneStoreLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] laneStore

structure reloadIsNaNLocals where
  deriving Inhabited

inductive reloadIsNaNExit where
  | ret (v : Bool)

def reloadIsNaN (p0 : Zig.F32) (p1 : Zig.F32) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.div p0 p1)
    let _i3 ← Zig.store (α := Zig.F32) 4 (⟨some 1, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.load (Zig.F32) 4 (⟨some 1, 0⟩ : Zig.Ptr)
    let i5 ← Zig.load (Zig.F32) 4 (⟨some 1, 0⟩ : Zig.Ptr)
    let i6 ← pure (Zig.Float.ne i4 i5)
    pure (.ret i6)) : Zig.MM reloadIsNaNLocals reloadIsNaNExit).run' (default : reloadIsNaNLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] reloadIsNaN

structure storeLoadLocals where
  deriving Inhabited

inductive storeLoadExit where
  | ret (v : BitVec 32)

def storeLoad (p0 : Zig.F32) (p1 : Zig.F32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.div p0 p1)
    let _i3 ← Zig.store (α := Zig.F32) 4 (⟨some 1, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.load (BitVec 32) 4 (⟨some 1, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.MM storeLoadLocals storeLoadExit).run' (default : storeLoadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] storeLoad

structure storeLoad64Locals where
  deriving Inhabited

inductive storeLoad64Exit where
  | ret (v : BitVec 64)

def storeLoad64 (p0 : Zig.F64) (p1 : Zig.F64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.div p0 p1)
    let _i3 ← Zig.store (α := Zig.F64) 8 (⟨some 2, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.load (BitVec 64) 8 (⟨some 2, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.MM storeLoad64Locals storeLoad64Exit).run' (default : storeLoad64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] storeLoad64

structure structViewLocals where
  local2 : Zig.Ptr
  deriving Inhabited

inductive structViewExit where
  | ret (v : BitVec 64)

def structView (p0 : Zig.F32) (p1 : Zig.F32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← pure (← get).local2
    let i3 ← pure i2
    let i4 ← pure (Zig.Float.div p0 p1)
    let _i5 ← Zig.store (α := Zig.F32) 4 i3 i4
    let i6 ← Zig.callM (Zig.ptrProject i2 (·.add 4))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (7 : BitVec 32)
    let i8 ← pure (i2)
    let i9 ← pure (i8)
    let i10 ← Zig.load (BitVec 64) 4 i9
    pure (.ret i10)) : Zig.MM structViewLocals structViewExit).run' { (default : structViewLocals) with local2 := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] structView

structure sumBitsLocals where
  deriving Inhabited

inductive sumBitsExit where
  | ret (v : BitVec 32)

def sumBits (p0 : Zig.F32) (p1 : Zig.F32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.add p0 p1)
    let _i3 ← Zig.store (α := Zig.F32) 4 (⟨some 1, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.load (BitVec 32) 4 (⟨some 1, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.MM sumBitsLocals sumBitsExit).run' (default : sumBitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sumBits

structure unionViewLocals where
  local2 : FU
  deriving Inhabited

inductive unionViewExit where
  | ret (v : BitVec 32)

def unionView (p0 : Zig.F32) (p1 : Zig.F32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i4 ← pure (Zig.Float.div p0 p1)
    let _i5 ← modify (fun s => { s with local2 := (FU.set_f (i4) s.local2) })
    let i8 ← pure ((← get).local2)
    let i9 ← Zig.call (FU.get_i i8)
    pure (.ret i9)) : Zig.M unionViewLocals unionViewExit).run' (default : unionViewLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionView

structure vectorCastLocals where
  deriving Inhabited

inductive vectorCastExit where
  | ret (v : BitVec 64)

def vectorCast (p0 : Zig.F32) (p1 : Zig.F32) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← pure (Zig.Float.div p0 p1)
    let i3 ← pure ((⟨#v[i2, (Zig.Float.ofBits (1065353216 : BitVec 32) : Zig.F32)]⟩ : Zig.Vec (Zig.F32) 2))
    let i4 ← Zig.reprCast (BitVec 64) (i3 : Zig.Vec (Zig.F32) 2)
    pure (.ret i4)) : Zig.M vectorCastLocals vectorCastExit).run' (default : vectorCastLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] vectorCast

end NanBits.V0_14_1