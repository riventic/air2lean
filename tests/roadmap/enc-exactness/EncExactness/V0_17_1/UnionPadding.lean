-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace EncExactness.V0_17_1.UnionPadding

structure E24 where
  bits : BitVec 24
  deriving Repr, Inhabited, DecidableEq

def E24.a : E24 := ⟨(5 : BitVec 24)⟩

def E24.toBits (e : E24) : BitVec 24 := e.bits

def E24.ofInt? (v : Int) : Option E24 :=
  if 0 ≤ v ∧ v ≤ 16777215 then Option.some ⟨BitVec.ofInt 24 v⟩ else Option.none

def E24.tags : Zig.TagTree E24 :=
  (.node .nil 5 .a .nil)

def E24.isNamed (e : E24) : Bool :=
  (Zig.TagTree.find? E24.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed E24 24 where
  toBits := E24.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc E24 where
  size := 4
  align := 4
  encode v := (Zig.intEncExt .little false 24).encode v.toBits
  decode bs := do
    let b : BitVec 24 ← (Zig.intEncExt .little false 24).decode bs
    pure ⟨b⟩

structure UE where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def UE.get_e (u : UE) : Zig.Result (E24) := Zig.PackedU.get (E24) u.bytes

def UE.set_e (v : E24) (u : UE) : UE :=
  ⟨Zig.PackedU.set u.bytes v⟩

def UE.get_i (u : UE) : Zig.Result (BitVec 24) := (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.PackedU.get (BitVec 24) u.bytes)

def UE.set_i (v : BitVec 24) (u : UE) : UE :=
  (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; ⟨Zig.PackedU.set u.bytes v⟩)

instance : Zig.Packed UE 24 where
  toBits u := Zig.PackedU.bitsOf 24 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 4 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 24 u.bytes.toArray

instance : Zig.Enc UE where
  size := 4
  align := 4
  encode v := Zig.Packed.encodeOf .little v
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

structure U8 where
  bytes : Vector Zig.Byte 1
  deriving Repr, Inhabited, DecidableEq

def U8.get_x (u : U8) : Zig.Result (BitVec 8) := Zig.PackedU.get (BitVec 8) u.bytes

def U8.set_x (v : BitVec 8) (u : U8) : U8 :=
  ⟨Zig.PackedU.set u.bytes v⟩

def U8.get_i (u : U8) : Zig.Result (BitVec 8) := Zig.PackedU.get (BitVec 8) u.bytes

def U8.set_i (v : BitVec 8) (u : U8) : U8 :=
  ⟨Zig.PackedU.set u.bytes v⟩

instance : Zig.Packed U8 8 where
  toBits u := Zig.PackedU.bitsOf 8 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 1 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 8 u.bytes.toArray

instance : Zig.Enc U8 where
  size := 1
  align := 1
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 1 bs⟩

structure U7 where
  bytes : Vector Zig.Byte 1
  deriving Repr, Inhabited, DecidableEq

def U7.get_x (u : U7) : Zig.Result (BitVec 7) := (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.PackedU.get (BitVec 7) u.bytes)

def U7.set_x (v : BitVec 7) (u : U7) : U7 :=
  (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; ⟨Zig.PackedU.set u.bytes v⟩)

def U7.get_i (u : U7) : Zig.Result (BitVec 7) := (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little true 7; Zig.PackedU.get (BitVec 7) u.bytes)

def U7.set_i (v : BitVec 7) (u : U7) : U7 :=
  (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little true 7; ⟨Zig.PackedU.set u.bytes v⟩)

instance : Zig.Packed U7 7 where
  toBits u := Zig.PackedU.bitsOf 7 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 1 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 7 u.bytes.toArray

instance : Zig.Enc U7 where
  size := 1
  align := 1
  encode v := Zig.Packed.encodeOf .little v
  decode bs := pure ⟨Zig.Raw.ofArray 1 bs⟩

structure U33 where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def U33.get_x (u : U33) : Zig.Result (BitVec 33) := (letI : Zig.Enc (BitVec 33) := Zig.intEncExt .little false 33; Zig.PackedU.get (BitVec 33) u.bytes)

def U33.set_x (v : BitVec 33) (u : U33) : U33 :=
  (letI : Zig.Enc (BitVec 33) := Zig.intEncExt .little false 33; ⟨Zig.PackedU.set u.bytes v⟩)

def U33.get_i (u : U33) : Zig.Result (BitVec 33) := (letI : Zig.Enc (BitVec 33) := Zig.intEncExt .little true 33; Zig.PackedU.get (BitVec 33) u.bytes)

def U33.set_i (v : BitVec 33) (u : U33) : U33 :=
  (letI : Zig.Enc (BitVec 33) := Zig.intEncExt .little true 33; ⟨Zig.PackedU.set u.bytes v⟩)

instance : Zig.Packed U33 33 where
  toBits u := Zig.PackedU.bitsOf 33 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 8 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 33 u.bytes.toArray

instance : Zig.Enc U33 where
  size := 8
  align := 8
  encode v := Zig.Packed.encodeOf .little v
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure U32 where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def U32.get_x (u : U32) : Zig.Result (BitVec 32) := Zig.PackedU.get (BitVec 32) u.bytes

def U32.set_x (v : BitVec 32) (u : U32) : U32 :=
  ⟨Zig.PackedU.set u.bytes v⟩

def U32.get_i (u : U32) : Zig.Result (BitVec 32) := Zig.PackedU.get (BitVec 32) u.bytes

def U32.set_i (v : BitVec 32) (u : U32) : U32 :=
  ⟨Zig.PackedU.set u.bytes v⟩

instance : Zig.Packed U32 32 where
  toBits u := Zig.PackedU.bitsOf 32 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 4 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 32 u.bytes.toArray

instance : Zig.Enc U32 where
  size := 4
  align := 4
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

structure U24 where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def U24.get_x (u : U24) : Zig.Result (BitVec 24) := (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.PackedU.get (BitVec 24) u.bytes)

def U24.set_x (v : BitVec 24) (u : U24) : U24 :=
  (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; ⟨Zig.PackedU.set u.bytes v⟩)

def U24.get_i (u : U24) : Zig.Result (BitVec 24) := (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.PackedU.get (BitVec 24) u.bytes)

def U24.set_i (v : BitVec 24) (u : U24) : U24 :=
  (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; ⟨Zig.PackedU.set u.bytes v⟩)

instance : Zig.Packed U24 24 where
  toBits u := Zig.PackedU.bitsOf 24 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 4 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 24 u.bytes.toArray

instance : Zig.Enc U24 where
  size := 4
  align := 4
  encode v := Zig.Packed.encodeOf .little v
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: union_padding.g24
  (Array.replicate (Zig.Enc.size (U24)) .undef, 4, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure globalSignedThenUnsigned24Locals where
  deriving Inhabited

inductive globalSignedThenUnsigned24Exit where
  | ret (v : BitVec 32)

def globalSignedThenUnsigned24 (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i1 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 (⟨some 0, 0⟩ : Zig.Ptr) p0)
    let i2 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (⟨some 0, 0⟩ : Zig.Ptr))
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    pure (.ret i3)) : Zig.MM globalSignedThenUnsigned24Locals globalSignedThenUnsigned24Exit).run' (default : globalSignedThenUnsigned24Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] globalSignedThenUnsigned24

structure initThenUnsigned24Locals where
  local1 : Zig.Ptr
  deriving Inhabited

inductive initThenUnsigned24Exit where
  | ret (v : BitVec 32)

def initThenUnsigned24 (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).local1
    let i2 ← pure i1
    let _i3 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 i2 p0)
    let i4 ← pure (i1)
    let i5 ← pure i4
    let i6 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 i5)
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    pure (.ret i7)) : Zig.MM initThenUnsigned24Locals initThenUnsigned24Exit).run' { (default : initThenUnsigned24Locals) with local1 := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] initThenUnsigned24

structure write24Locals where
  deriving Inhabited

inductive write24Exit where
  | ret

def write24 (p0 : Zig.Ptr) (p1 : BitVec 24) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 i2 p1)
    pure .ret) : Zig.MM write24Locals write24Exit).run' (default : write24Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] write24

structure pointerSignedThenUnsigned24Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive pointerSignedThenUnsigned24Exit where
  | ret (v : BitVec 32)

def pointerSignedThenUnsigned24 (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U24) 4 i1
    let _i3 ← Zig.callM (write24 i1 p0)
    let i4 ← pure i1
    let i5 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 i4)
    let i6 ← Zig.intCast false false 32 i5 (safe := false)
    pure (.ret i6)) : Zig.MM pointerSignedThenUnsigned24Locals pointerSignedThenUnsigned24Exit).run' { (default : pointerSignedThenUnsigned24Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] pointerSignedThenUnsigned24

structure sameField24Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive sameField24Exit where
  | ret (v : BitVec 32)

def sameField24 (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U24) 4 i1
    let i3 ← pure i1
    let _i4 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 i3 p0)
    let i5 ← pure i1
    let i6 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.load (BitVec 24) 4 i5)
    let i7 ← Zig.intCast true true 32 i6 (safe := false)
    pure (.ret i7)) : Zig.MM sameField24Locals sameField24Exit).run' { (default : sameField24Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] sameField24

structure signedThenEnumLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive signedThenEnumExit where
  | ret (v : BitVec 32)

def signedThenEnum (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (UE) 4 i1
    let i3 ← pure i1
    let _i4 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 i3 p0)
    let i5 ← pure i1
    let i6 ← Zig.load (E24) 4 i5
    let i7 ← pure (E24.toBits i6)
    let i8 ← Zig.intCast false false 32 i7 (safe := false)
    pure (.ret i8)) : Zig.MM signedThenEnumLocals signedThenEnumExit).run' { (default : signedThenEnumLocals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] signedThenEnum

structure signedThenUnsigned24Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive signedThenUnsigned24Exit where
  | ret (v : BitVec 32)

def signedThenUnsigned24 (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U24) 4 i1
    let i3 ← pure i1
    let _i4 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 i3 p0)
    let i5 ← pure i1
    let i6 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 i5)
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    pure (.ret i7)) : Zig.MM signedThenUnsigned24Locals signedThenUnsigned24Exit).run' { (default : signedThenUnsigned24Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] signedThenUnsigned24

structure signedThenUnsigned32Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive signedThenUnsigned32Exit where
  | ret (v : BitVec 32)

def signedThenUnsigned32 (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U32) 4 i1
    let i3 ← pure i1
    let _i4 ← Zig.store (α := BitVec 32) 4 i3 p0
    let i5 ← pure i1
    let i6 ← Zig.load (BitVec 32) 4 i5
    pure (.ret i6)) : Zig.MM signedThenUnsigned32Locals signedThenUnsigned32Exit).run' { (default : signedThenUnsigned32Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] signedThenUnsigned32

structure signedThenUnsigned33Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive signedThenUnsigned33Exit where
  | ret (v : BitVec 64)

def signedThenUnsigned33 (p0 : BitVec 33) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U33) 8 i1
    let i3 ← pure i1
    let _i4 ← (letI : Zig.Enc (BitVec 33) := Zig.intEncExt .little true 33; Zig.store (α := BitVec 33) 8 i3 p0)
    let i5 ← pure i1
    let i6 ← (letI : Zig.Enc (BitVec 33) := Zig.intEncExt .little false 33; Zig.load (BitVec 33) 8 i5)
    let i7 ← Zig.intCast false false 64 i6 (safe := false)
    pure (.ret i7)) : Zig.MM signedThenUnsigned33Locals signedThenUnsigned33Exit).run' { (default : signedThenUnsigned33Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] signedThenUnsigned33

structure signedThenUnsigned7Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive signedThenUnsigned7Exit where
  | ret (v : BitVec 32)

def signedThenUnsigned7 (p0 : BitVec 7) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U7) 1 i1
    let i3 ← pure i1
    let _i4 ← (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little true 7; Zig.store (α := BitVec 7) 1 i3 p0)
    let i5 ← pure i1
    let i6 ← (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.load (BitVec 7) 1 i5)
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    pure (.ret i7)) : Zig.MM signedThenUnsigned7Locals signedThenUnsigned7Exit).run' { (default : signedThenUnsigned7Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] signedThenUnsigned7

structure signedThenUnsigned8Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive signedThenUnsigned8Exit where
  | ret (v : BitVec 32)

def signedThenUnsigned8 (p0 : BitVec 8) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U8) 1 i1
    let i3 ← pure i1
    let _i4 ← Zig.store (α := BitVec 8) 1 i3 p0
    let i5 ← pure i1
    let i6 ← Zig.load (BitVec 8) 1 i5
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    pure (.ret i7)) : Zig.MM signedThenUnsigned8Locals signedThenUnsigned8Exit).run' { (default : signedThenUnsigned8Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] signedThenUnsigned8

structure unsignedThenSigned24Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive unsignedThenSigned24Exit where
  | ret (v : BitVec 32)

def unsignedThenSigned24 (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U24) 4 i1
    let i3 ← pure i1
    let _i4 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 i3 p0)
    let i5 ← pure i1
    let i6 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.load (BitVec 24) 4 i5)
    let i7 ← Zig.intCast true true 32 i6 (safe := false)
    pure (.ret i7)) : Zig.MM unsignedThenSigned24Locals unsignedThenSigned24Exit).run' { (default : unsignedThenSigned24Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unsignedThenSigned24

structure wholeCast24Locals where
  u : Zig.Ptr
  deriving Inhabited

inductive wholeCast24Exit where
  | ret (v : BitVec 32)

def wholeCast24 (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).u
    let _i2 ← Zig.storeUndef (U24) 4 i1
    let i3 ← pure i1
    let _i4 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 i3 p0)
    let i5 ← Zig.load (U24) 4 i1
    let i6 ← Zig.PackedU.get (BitVec 24) i5.bytes
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    pure (.ret i7)) : Zig.MM wholeCast24Locals wholeCast24Exit).run' { (default : wholeCast24Locals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] wholeCast24

end EncExactness.V0_17_1.UnionPadding