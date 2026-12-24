-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"arch11","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["dfp_packed_conversion","dfp_zoned_conversion","distinct_ops","enhanced_dat_2","execution_hint","fast_serialization","fp_extension","high_word","interlocked_access1","load_and_trap","load_and_zero_rightmost_byte","load_store_on_cond","load_store_on_cond_2","message_security_assist_extension3","message_security_assist_extension4","message_security_assist_extension5","miscellaneous_extensions","population_count","processor_assist","reset_reference_bits_multiple","transactional_execution","vector"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"s390x-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace BigEndian.PackedBits.V0_17_1.S390x

open scoped Zig.BigEndian

structure Halves where
  lo : BitVec 8
  hi : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Halves 16 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 16 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 16 <<< 8)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 8 }

instance : Zig.Enc Halves where
  size := 2
  align := 2
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure U where
  bytes : Vector Zig.Byte 2
  deriving Repr, Inhabited, DecidableEq

def U.get_a (u : U) : Zig.Result (BitVec 16) := Zig.PackedU.getOf .big 16 (BitVec 16) u.bytes

def U.set_a (v : BitVec 16) (u : U) : U :=
  ⟨Zig.PackedU.setOf .big 16 u.bytes v⟩

def U.get_b (u : U) : Zig.Result (BitVec 16) := Zig.PackedU.getOf .big 16 (BitVec 16) u.bytes

def U.set_b (v : BitVec 16) (u : U) : U :=
  ⟨Zig.PackedU.setOf .big 16 u.bytes v⟩

def U.get_h (u : U) : Zig.Result (Zig.F16) := Zig.PackedU.getOf .big 16 (Zig.F16) u.bytes

def U.set_h (v : Zig.F16) (u : U) : U :=
  ⟨Zig.PackedU.setOf .big 16 u.bytes v⟩

def U.get_s (u : U) : Zig.Result (Halves) := Zig.PackedU.getOf .big 16 (Halves) u.bytes

def U.set_s (v : Halves) (u : U) : U :=
  ⟨Zig.PackedU.setOf .big 16 u.bytes v⟩

instance : Zig.Packed U 16 where
  toBits u := Zig.PackedU.bitsAt .big 16 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytesOf .big b)⟩
  mask u := Zig.PackedU.maskAt .big 16 u.bytes.toArray

instance : Zig.Enc U where
  size := 2
  align := 2
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

structure SU where
  u : U
  z : BitVec 8
  w : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed SU 32 where
  toBits v := ((Zig.Packed.toBits v.u).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.z).setWidth 32 <<< 16) ||| ((Zig.Packed.toBits v.w).setWidth 32 <<< 24)
  ofBits b := { u := Zig.Packed.get b 0, z := Zig.Packed.get b 16, w := Zig.Packed.get b 24 }
  mask v := ((Zig.Packed.mask v.u).setWidth 32 <<< 0) ||| ((BitVec.allOnes 8).setWidth 32 <<< 16) ||| ((BitVec.allOnes 8).setWidth 32 <<< 24)

instance : Zig.Enc SU where
  size := 4
  align := 4
  encode v := Zig.Packed.encodeOf .big v
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure S where
  h : Zig.F16
  x : BitVec 8
  y : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed S 32 where
  toBits v := ((Zig.Packed.toBits v.h).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.x).setWidth 32 <<< 16) ||| ((Zig.Packed.toBits v.y).setWidth 32 <<< 24)
  ofBits b := { h := Zig.Packed.get b 0, x := Zig.Packed.get b 16, y := Zig.Packed.get b 24 }
  mask v := ((Zig.Packed.mask v.h).setWidth 32 <<< 0) ||| ((BitVec.allOnes 8).setWidth 32 <<< 16) ||| ((BitVec.allOnes 8).setWidth 32 <<< 24)

instance : Zig.Enc S where
  size := 4
  align := 4
  encode v := Zig.Packed.encodeOf .big v
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure N where
  bytes : Vector Zig.Byte 2
  deriving Repr, Inhabited, DecidableEq

def N.get_a (u : N) : Zig.Result (BitVec 12) := (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .big false 12; Zig.PackedU.getOf .big 12 (BitVec 12) u.bytes)

def N.set_a (v : BitVec 12) (u : N) : N :=
  (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .big false 12; ⟨Zig.PackedU.setOf .big 12 u.bytes v⟩)

def N.get_b (u : N) : Zig.Result (BitVec 12) := (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .big true 12; Zig.PackedU.getOf .big 12 (BitVec 12) u.bytes)

def N.set_b (v : BitVec 12) (u : N) : N :=
  (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .big true 12; ⟨Zig.PackedU.setOf .big 12 u.bytes v⟩)

instance : Zig.Packed N 12 where
  toBits u := Zig.PackedU.bitsAt .big 12 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytesOf .big b)⟩
  mask u := Zig.PackedU.maskAt .big 12 u.bytes.toArray

instance : Zig.Enc N where
  size := 2
  align := 2
  encode v := Zig.Packed.encodeOf .big v
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure halfBytesLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive halfBytesExit where
  | ret (v : Vector (BitVec 8) 2)

def halfBytes (p0 : Zig.F16) : Zig.MemM (Vector (BitVec 8) 2) := do
  let s1 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← pure (← get).u
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.F16) 2 i2 p0
    let i4 ← pure (i1)
    let i5 ← Zig.load (Vector (BitVec 8) 2) 1 i4
    pure (.ret i5)) : Zig.MM halfBytesLocals halfBytesExit).run' { (default : halfBytesLocals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] halfBytes

structure nestedBytesLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive nestedBytesExit where
  | ret (v : Vector (BitVec 8) 4)

def nestedBytes (p0 : BitVec 16) (p1 : BitVec 8) : Zig.MemM (Vector (BitVec 8) 4) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← pure i2
    let i4 ← pure i3
    let _i5 ← Zig.storeBitsOf .big (α := BitVec 16) 4 4 0 i4 p0
    let i6 ← pure i2
    let _i7 ← Zig.storeBitsOf .big (α := BitVec 8) 4 4 16 i6 p1
    let i8 ← pure i2
    let _i9 ← Zig.storeBitsOf .big (α := BitVec 8) 4 4 24 i8 (119 : BitVec 8)
    let i10 ← pure (i2)
    let i11 ← Zig.load (Vector (BitVec 8) 4) 1 i10
    pure (.ret i11)) : Zig.MM nestedBytesLocals nestedBytesExit).run' { (default : nestedBytesLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] nestedBytes

structure nestedStoreLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive nestedStoreExit where
  | ret (v : BitVec 8)
  | br6

def nestedStore (p0 : SU) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := SU) 4 i2 p0
    let i4 ← pure (i2)
    let i5 ← pure (Zig.lt false p1 (4 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site nestedStoreLocals 9 .outOfBounds))) : Zig.MM nestedStoreLocals nestedStoreExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i4.elem 1 p1))
      pure (.ret i11))
    | e => pure e) : Zig.MM nestedStoreLocals nestedStoreExit).run' { (default : nestedStoreLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nestedStore

structure nibbleByteLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive nibbleByteExit where
  | ret (v : BitVec 8)
  | br7

def nibbleByte (p0 : BitVec 12) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 2 2
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .big false 12; Zig.store (α := BitVec 12) 2 i3 p0)
    let i5 ← pure (i2)
    let i6 ← pure (Zig.lt false p1 (2 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site nibbleByteLocals 10 .outOfBounds))) : Zig.MM nibbleByteLocals nibbleByteExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkIndex (2 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i5.elem 1 p1))
      pure (.ret i12))
    | e => pure e) : Zig.MM nibbleByteLocals nibbleByteExit).run' { (default : nibbleByteLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nibbleByte

structure structBytesLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive structBytesExit where
  | ret (v : Vector (BitVec 8) 4)

def structBytes (p0 : Zig.F16) (p1 : BitVec 8) (p2 : BitVec 8) : Zig.MemM (Vector (BitVec 8) 4) := do
  let s3 ← Zig.allocStack 4 4
  let e ← ((do
    let i3 ← pure (← get).s
    let i4 ← pure i3
    let _i5 ← Zig.storeBitsOf .big (α := Zig.F16) 4 4 0 i4 p0
    let i6 ← pure i3
    let _i7 ← Zig.storeBitsOf .big (α := BitVec 8) 4 4 16 i6 p1
    let i8 ← pure i3
    let _i9 ← Zig.storeBitsOf .big (α := BitVec 8) 4 4 24 i8 p2
    let i10 ← pure (i3)
    let i11 ← Zig.load (Vector (BitVec 8) 4) 1 i10
    pure (.ret i11)) : Zig.MM structBytesLocals structBytesExit).run' { (default : structBytesLocals) with s := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v

attribute [zig_run] structBytes

structure structFromBytesLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive structFromBytesExit where
  | ret (v : BitVec 8)

def structFromBytes (p0 : Vector (BitVec 8) 4) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).s
    let _i2 ← Zig.storeUndef (S) 4 i1
    let i3 ← pure (i1)
    let _i4 ← Zig.store (α := Vector (BitVec 8) 4) 1 i3 p0
    let i5 ← pure i1
    let i6 ← Zig.loadBitsOf .big (BitVec 8) 4 4 16 i5
    pure (.ret i6)) : Zig.MM structFromBytesLocals structFromBytesExit).run' { (default : structFromBytesLocals) with s := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] structFromBytes

structure structStoreLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive structStoreExit where
  | ret (v : BitVec 8)
  | br6

def structStore (p0 : S) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := S) 4 i2 p0
    let i4 ← pure (i2)
    let i5 ← pure (Zig.lt false p1 (4 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site structStoreLocals 9 .outOfBounds))) : Zig.MM structStoreLocals structStoreExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i4.elem 1 p1))
      pure (.ret i11))
    | e => pure e) : Zig.MM structStoreLocals structStoreExit).run' { (default : structStoreLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] structStore

structure unionBytesLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive unionBytesExit where
  | ret (v : Vector (BitVec 8) 2)

def unionBytes (p0 : BitVec 16) : Zig.MemM (Vector (BitVec 8) 2) := do
  let s1 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← pure (← get).u
    let i2 ← pure i1
    let _i3 ← Zig.store (α := BitVec 16) 2 i2 p0
    let i4 ← pure (i1)
    let i5 ← Zig.load (Vector (BitVec 8) 2) 1 i4
    pure (.ret i5)) : Zig.MM unionBytesLocals unionBytesExit).run' { (default : unionBytesLocals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unionBytes

structure unionFromBytesLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive unionFromBytesExit where
  | ret (v : BitVec 16)

def unionFromBytes (p0 : Vector (BitVec 8) 2) : Zig.MemM (BitVec 16) := do
  let s1 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U) 2 i1
    let i3 ← pure (i1)
    let _i4 ← Zig.store (α := Vector (BitVec 8) 2) 1 i3 p0
    let i5 ← pure i1
    let i6 ← Zig.load (BitVec 16) 2 i5
    pure (.ret i6)) : Zig.MM unionFromBytesLocals unionFromBytesExit).run' { (default : unionFromBytesLocals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unionFromBytes

structure unionLowLocals where
  local1 : Zig.Ptr
  deriving Inhabited

inductive unionLowExit where
  | ret (v : BitVec 8)

def unionLow (p0 : BitVec 16) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← pure (← get).local1
    let i2 ← pure i1
    let _i3 ← Zig.store (α := BitVec 16) 2 i2 p0
    let i4 ← pure (i1)
    let i5 ← pure i4
    let i6 ← pure i5
    let i7 ← Zig.loadBitsOf .big (BitVec 8) 2 2 0 i6
    pure (.ret i7)) : Zig.MM unionLowLocals unionLowExit).run' { (default : unionLowLocals) with local1 := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unionLow

structure unionWriteLowLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive unionWriteLowExit where
  | ret (v : BitVec 16)

def unionWriteLow (p0 : BitVec 16) (p1 : BitVec 8) : Zig.MemM (BitVec 16) := do
  let s2 ← Zig.allocStack 2 2
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 16) 2 i3 p0
    let i5 ← pure i2
    let i6 ← pure i5
    let _i7 ← Zig.storeBitsOf .big (α := BitVec 8) 2 2 0 i6 p1
    let i8 ← pure i2
    let i9 ← Zig.load (BitVec 16) 2 i8
    pure (.ret i9)) : Zig.MM unionWriteLowLocals unionWriteLowExit).run' { (default : unionWriteLowLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] unionWriteLow

end BigEndian.PackedBits.V0_17_1.S390x