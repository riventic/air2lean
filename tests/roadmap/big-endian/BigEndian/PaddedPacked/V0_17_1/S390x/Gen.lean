-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"arch11","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["dfp_packed_conversion","dfp_zoned_conversion","distinct_ops","enhanced_dat_2","execution_hint","fast_serialization","fp_extension","high_word","interlocked_access1","load_and_trap","load_and_zero_rightmost_byte","load_store_on_cond","load_store_on_cond_2","message_security_assist_extension3","message_security_assist_extension4","message_security_assist_extension5","miscellaneous_extensions","population_count","processor_assist","reset_reference_bits_multiple","transactional_execution","vector"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"s390x-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace BigEndian.PaddedPacked.V0_17_1.S390x

open scoped Zig.BigEndian

structure P24 where
  a : BitVec 8
  b : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed P24 24 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 24 <<< 0) ||| ((Zig.Packed.toBits v.b).setWidth 24 <<< 8)
  ofBits b := { a := Zig.Packed.get b 0, b := Zig.Packed.get b 8 }

instance : Zig.Enc P24 where
  size := 4
  align := 4
  encode v := (Zig.backingEncExt .big 24).encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 24 ← (Zig.backingEncExt .big 24).decode bs
    Zig.Packed.ofBits? b

structure U24 where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def U24.get_a (u : U24) : Zig.Result (BitVec 24) := (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .big false 24; Zig.PackedU.getOf .big 32 (BitVec 24) u.bytes)

def U24.set_a (v : BitVec 24) (u : U24) : U24 :=
  (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .big false 24; ⟨Zig.PackedU.setOf .big 32 u.bytes v⟩)

def U24.get_b (u : U24) : Zig.Result (BitVec 24) := (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .big true 24; Zig.PackedU.getOf .big 32 (BitVec 24) u.bytes)

def U24.set_b (v : BitVec 24) (u : U24) : U24 :=
  (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .big true 24; ⟨Zig.PackedU.setOf .big 32 u.bytes v⟩)

def U24.get_s (u : U24) : Zig.Result (P24) := Zig.PackedU.getOf .big 32 (P24) u.bytes

def U24.set_s (v : P24) (u : U24) : U24 :=
  ⟨Zig.PackedU.setOf .big 32 u.bytes v⟩

instance : Zig.Packed U24 24 where
  toBits u := Zig.PackedU.bitsOf 24 (Zig.PackedU.leBytes .big 32 u.bytes.toArray)
  ofBits b := ⟨Zig.Raw.ofArray 4 (Zig.PackedU.leBytes .big 32 (Zig.padTo 4 (Zig.intBytes b)))⟩
  mask u := Zig.PackedU.maskOf 24 (Zig.PackedU.leBytes .big 32 u.bytes.toArray)

instance : Zig.Enc U24 where
  size := 4
  align := 4
  encode v := Zig.Packed.encodeExt .big v
  decode bs := do pure ⟨← Zig.PackedU.decodeExt .big 24 4 bs⟩

structure P40 where
  a : BitVec 8
  b : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed P40 40 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 40 <<< 0) ||| ((Zig.Packed.toBits v.b).setWidth 40 <<< 8)
  ofBits b := { a := Zig.Packed.get b 0, b := Zig.Packed.get b 8 }

instance : Zig.Enc P40 where
  size := 8
  align := 8
  encode v := (Zig.backingEncExt .big 40).encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 40 ← (Zig.backingEncExt .big 40).decode bs
    Zig.Packed.ofBits? b

structure P17 where
  lo : BitVec 8
  hi : BitVec 8
  top : BitVec 1
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed P17 17 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 17 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 17 <<< 8) ||| ((Zig.Packed.toBits v.top).setWidth 17 <<< 16)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 8, top := Zig.Packed.get b 16 }

instance : Zig.Enc P17 where
  size := 4
  align := 4
  encode v := (Zig.backingEncExt .big 17).encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 17 ← (Zig.backingEncExt .big 17).decode bs
    Zig.Packed.ofBits? b

structure I24 where
  a : BitVec 8
  b : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed I24 24 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 24 <<< 0) ||| ((Zig.Packed.toBits v.b).setWidth 24 <<< 8)
  ofBits b := { a := Zig.Packed.get b 0, b := Zig.Packed.get b 8 }

instance : Zig.Enc I24 where
  size := 4
  align := 4
  encode v := (Zig.backingEncExt .big 24).encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 24 ← (Zig.backingEncExt .big 24).decode bs
    Zig.Packed.ofBits? b

structure F24 where
  h : Zig.F16
  x : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed F24 24 where
  toBits v := ((Zig.Packed.toBits v.h).setWidth 24 <<< 0) ||| ((Zig.Packed.toBits v.x).setWidth 24 <<< 16)
  ofBits b := { h := Zig.Packed.get b 0, x := Zig.Packed.get b 16 }
  mask v := ((Zig.Packed.mask v.h).setWidth 24 <<< 0) ||| ((BitVec.allOnes 8).setWidth 24 <<< 16)

instance : Zig.Enc F24 where
  size := 4
  align := 4
  encode v := Zig.Packed.encodeExt .big v
  decode bs := do
    let b : BitVec 24 ← (Zig.backingEncExt .big 24).decode bs
    Zig.Packed.ofBits? b

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure aggregateCopyByteLocals where
  w : Zig.Ptr
  v : Zig.Ptr
  deriving Inhabited

inductive aggregateCopyByteExit where
  | ret (v : BitVec 8)
  | br11

def aggregateCopyByte (p0 : Vector (BitVec 8) 8) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 8 4
  let s7 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← pure (← get).w
    let _i3 ← Zig.storeUndef (Vector (P24) 2) 4 i2
    let i4 ← pure (i2)
    let _i5 ← Zig.store (α := Vector (BitVec 8) 8) 1 i4 p0
    let i6 ← Zig.load (Vector (P24) 2) 4 i2
    let i7 ← pure (← get).v
    let _i8 ← Zig.store (α := Vector (P24) 2) 4 i7 i6
    let i9 ← pure (i7)
    let i10 ← pure (Zig.lt false p1 (8 : BitVec 64))
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site aggregateCopyByteLocals 14 .outOfBounds))) : Zig.MM aggregateCopyByteLocals aggregateCopyByteExit) with
    | .br11 => (do
      let i16 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i9.elem 1 p1))
      pure (.ret i16))
    | e => pure e) : Zig.MM aggregateCopyByteLocals aggregateCopyByteExit).run' { (default : aggregateCopyByteLocals) with w := s2, v := s7 }
  Zig.free s7
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] aggregateCopyByte

structure arrayByteLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive arrayByteExit where
  | ret (v : BitVec 8)
  | br12

def arrayByte (p0 : BitVec 24) (p1 : BitVec 24) (p2 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s3 ← Zig.allocStack 8 4
  let e ← ((do
    let i3 ← pure (← get).s
    let i4 ← pure i3
    let i5 ← Zig.Packed.ofBits? (α := P24) p0
    let _i6 ← Zig.store (α := P24) 4 i4 i5
    let i7 ← Zig.callM (Zig.ptrProject i3 (·.elem 4 (1 : BitVec 64)))
    let i8 ← Zig.Packed.ofBits? (α := P24) p1
    let _i9 ← Zig.store (α := P24) 4 i7 i8
    let i10 ← pure (i3)
    let i11 ← pure (Zig.lt false p2 (8 : BitVec 64))
    match ← ((do
      if i11 then (do
        pure .br12)
      else (do
        throw (.site arrayByteLocals 15 .outOfBounds))) : Zig.MM arrayByteLocals arrayByteExit) with
    | .br12 => (do
      let i17 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) p2 >>= fun _ => Zig.load (BitVec 8) 1 (i10.elem 1 p2))
      pure (.ret i17))
    | e => pure e) : Zig.MM arrayByteLocals arrayByteExit).run' { (default : arrayByteLocals) with s := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] arrayByte

structure floatByteLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive floatByteExit where
  | ret (v : BitVec 8)
  | br6

def floatByte (p0 : F24) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := F24) 4 i2 p0
    let i4 ← pure (i2)
    let i5 ← pure (Zig.lt false p1 (4 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site floatByteLocals 9 .outOfBounds))) : Zig.MM floatByteLocals floatByteExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i4.elem 1 p1))
      pure (.ret i11))
    | e => pure e) : Zig.MM floatByteLocals floatByteExit).run' { (default : floatByteLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] floatByte

structure readFieldLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive readFieldExit where
  | ret (v : BitVec 16)

def readField (p0 : BitVec 24) : Zig.MemM (BitVec 16) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).s
    let i2 ← Zig.Packed.ofBits? (α := P24) p0
    let _i3 ← Zig.store (α := P24) 4 i1 i2
    let i4 ← pure i1
    let i5 ← Zig.loadBitsExt .big 3 (BitVec 16) 4 4 8 i4
    pure (.ret i5)) : Zig.MM readFieldLocals readFieldExit).run' { (default : readFieldLocals) with s := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] readField

structure signedByteLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive signedByteExit where
  | ret (v : BitVec 8)
  | br7

def signedByte (p0 : BitVec 24) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← Zig.Packed.ofBits? (α := I24) p0
    let _i4 ← Zig.store (α := I24) 4 i2 i3
    let i5 ← pure (i2)
    let i6 ← pure (Zig.lt false p1 (4 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site signedByteLocals 10 .outOfBounds))) : Zig.MM signedByteLocals signedByteExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i5.elem 1 p1))
      pure (.ret i12))
    | e => pure e) : Zig.MM signedByteLocals signedByteExit).run' { (default : signedByteLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] signedByte

structure structByteLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive structByteExit where
  | ret (v : BitVec 8)
  | br7

def structByte (p0 : BitVec 24) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← Zig.Packed.ofBits? (α := P24) p0
    let _i4 ← Zig.store (α := P24) 4 i2 i3
    let i5 ← pure (i2)
    let i6 ← pure (Zig.lt false p1 (4 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site structByteLocals 10 .outOfBounds))) : Zig.MM structByteLocals structByteExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i5.elem 1 p1))
      pure (.ret i12))
    | e => pure e) : Zig.MM structByteLocals structByteExit).run' { (default : structByteLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] structByte

structure structByte17Locals where
  s : Zig.Ptr
  deriving Inhabited

inductive structByte17Exit where
  | ret (v : BitVec 8)
  | br7

def structByte17 (p0 : BitVec 17) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← Zig.Packed.ofBits? (α := P17) p0
    let _i4 ← Zig.store (α := P17) 4 i2 i3
    let i5 ← pure (i2)
    let i6 ← pure (Zig.lt false p1 (4 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site structByte17Locals 10 .outOfBounds))) : Zig.MM structByte17Locals structByte17Exit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i5.elem 1 p1))
      pure (.ret i12))
    | e => pure e) : Zig.MM structByte17Locals structByte17Exit).run' { (default : structByte17Locals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] structByte17

structure structByte40Locals where
  s : Zig.Ptr
  deriving Inhabited

inductive structByte40Exit where
  | ret (v : BitVec 8)
  | br7

def structByte40 (p0 : BitVec 40) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← Zig.Packed.ofBits? (α := P40) p0
    let _i4 ← Zig.store (α := P40) 8 i2 i3
    let i5 ← pure (i2)
    let i6 ← pure (Zig.lt false p1 (8 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site structByte40Locals 10 .outOfBounds))) : Zig.MM structByte40Locals structByte40Exit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i5.elem 1 p1))
      pure (.ret i12))
    | e => pure e) : Zig.MM structByte40Locals structByte40Exit).run' { (default : structByte40Locals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] structByte40

structure structFromBytesLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive structFromBytesExit where
  | ret (v : BitVec 24)

def structFromBytes (p0 : Vector (BitVec 8) 4) : Zig.MemM (BitVec 24) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).s
    let _i2 ← Zig.storeUndef (P24) 4 i1
    let i3 ← pure (i1)
    let _i4 ← Zig.store (α := Vector (BitVec 8) 4) 1 i3 p0
    let i5 ← Zig.load (P24) 4 i1
    let i6 ← pure (Zig.Packed.toBits i5)
    pure (.ret i6)) : Zig.MM structFromBytesLocals structFromBytesExit).run' { (default : structFromBytesLocals) with s := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] structFromBytes

structure unionByteLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive unionByteExit where
  | ret (v : BitVec 8)
  | br7

def unionByte (p0 : BitVec 24) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .big false 24; Zig.store (α := BitVec 24) 4 i3 p0)
    let i5 ← pure (i2)
    let i6 ← pure (Zig.lt false p1 (4 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site unionByteLocals 10 .outOfBounds))) : Zig.MM unionByteLocals unionByteExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i5.elem 1 p1))
      pure (.ret i12))
    | e => pure e) : Zig.MM unionByteLocals unionByteExit).run' { (default : unionByteLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unionByte

structure unionCopyByteLocals where
  u : Zig.Ptr
  v : Zig.Ptr
  deriving Inhabited

inductive unionCopyByteExit where
  | ret (v : BitVec 8)
  | br11

def unionCopyByte (p0 : Vector (BitVec 8) 4) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let s7 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).u
    let _i3 ← Zig.storeUndef (U24) 4 i2
    let i4 ← pure (i2)
    let _i5 ← Zig.store (α := Vector (BitVec 8) 4) 1 i4 p0
    let i6 ← Zig.load (U24) 4 i2
    let i7 ← pure (← get).v
    let _i8 ← Zig.store (α := U24) 4 i7 i6
    let i9 ← pure (i7)
    let i10 ← pure (Zig.lt false p1 (4 : BitVec 64))
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site unionCopyByteLocals 14 .outOfBounds))) : Zig.MM unionCopyByteLocals unionCopyByteExit) with
    | .br11 => (do
      let i16 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i9.elem 1 p1))
      pure (.ret i16))
    | e => pure e) : Zig.MM unionCopyByteLocals unionCopyByteExit).run' { (default : unionCopyByteLocals) with u := s2, v := s7 }
  Zig.free s7
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unionCopyByte

structure unionFromBytesLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive unionFromBytesExit where
  | ret (v : BitVec 24)

def unionFromBytes (p0 : Vector (BitVec 8) 4) : Zig.MemM (BitVec 24) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U24) 4 i1
    let i3 ← pure (i1)
    let _i4 ← Zig.store (α := Vector (BitVec 8) 4) 1 i3 p0
    let i5 ← pure i1
    let i6 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .big true 24; Zig.load (BitVec 24) 4 i5)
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

def unionLow (p0 : BitVec 24) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).local1
    let i2 ← pure i1
    let _i3 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .big false 24; Zig.store (α := BitVec 24) 4 i2 p0)
    let i4 ← pure (i1)
    let i5 ← pure i4
    let i6 ← pure i5
    let i7 ← Zig.loadBitsExt .big 3 (BitVec 8) 4 4 0 i6
    pure (.ret i7)) : Zig.MM unionLowLocals unionLowExit).run' { (default : unionLowLocals) with local1 := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unionLow

structure writeFieldByteLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive writeFieldByteExit where
  | ret (v : BitVec 8)
  | br10

def writeFieldByte (p0 : BitVec 24) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s3 ← Zig.allocStack 4 4
  let e ← ((do
    let i3 ← pure (← get).s
    let i4 ← Zig.Packed.ofBits? (α := P24) p0
    let _i5 ← Zig.store (α := P24) 4 i3 i4
    let i6 ← pure i3
    let _i7 ← Zig.storeBitsExt .big 3 (α := BitVec 8) 4 4 0 i6 p1
    let i8 ← pure (i3)
    let i9 ← pure (Zig.lt false p2 (4 : BitVec 64))
    match ← ((do
      if i9 then (do
        pure .br10)
      else (do
        throw (.site writeFieldByteLocals 13 .outOfBounds))) : Zig.MM writeFieldByteLocals writeFieldByteExit) with
    | .br10 => (do
      let i15 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p2 >>= fun _ => Zig.load (BitVec 8) 1 (i8.elem 1 p2))
      pure (.ret i15))
    | e => pure e) : Zig.MM writeFieldByteLocals writeFieldByteExit).run' { (default : writeFieldByteLocals) with s := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] writeFieldByte

end BigEndian.PaddedPacked.V0_17_1.S390x