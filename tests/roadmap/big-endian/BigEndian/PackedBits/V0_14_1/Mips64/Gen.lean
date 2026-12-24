-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"muslabi64","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"mips64r2","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["fp64","gp64","mips1","mips2","mips3","mips32","mips32r2","mips3_32","mips3_32r2","mips4","mips4_32","mips4_32r2","mips5","mips5_32r2","mips64","mips64r2"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"mips64-linux.4.19...6.13.4-muslabi64","zig_version":"0.14.1"}}
import ZigLean


namespace BigEndian.PackedBits.V0_14_1.Mips64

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

def N.get_a (u : N) : Zig.Result (BitVec 12) := Zig.PackedU.getOf .big 12 (BitVec 12) u.bytes

def N.set_a (v : BitVec 12) (u : N) : N :=
  ⟨Zig.PackedU.setOf .big 12 u.bytes v⟩

def N.get_b (u : N) : Zig.Result (BitVec 12) := Zig.PackedU.getOf .big 12 (BitVec 12) u.bytes

def N.set_b (v : BitVec 12) (u : N) : N :=
  ⟨Zig.PackedU.setOf .big 12 u.bytes v⟩

instance : Zig.Packed N 12 where
  toBits u := Zig.PackedU.bitsAt .big 12 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytesOf .big b)⟩
  mask u := Zig.PackedU.maskAt .big 12 u.bytes.toArray

instance : Zig.Enc N where
  size := 2
  align := 2
  encode v := Zig.Packed.encodeOf .big v
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

inductive UTag where
  | a
  | b
  | h
  | s
  deriving Repr, Inhabited, DecidableEq

def UTag.toBits : UTag → BitVec 2
  | .a => (0 : BitVec 2)
  | .b => (1 : BitVec 2)
  | .h => (2 : BitVec 2)
  | .s => (3 : BitVec 2)

def UTag.tags : Zig.TagTree UTag :=
  (.node (.node (.node .nil 0 .a .nil) 1 .b .nil) 2 .h (.node .nil 3 .s .nil))

def UTag.ofInt? (v : Int) : Option UTag := Zig.TagTree.find? UTag.tags v

def UTag.isNamed (_ : UTag) : Bool := true

instance : Zig.Packed UTag 2 where
  toBits := UTag.toBits
  ofBits b := (UTag.ofInt? (Zig.val false b)).getD default
  valid b := (UTag.ofInt? (Zig.val false b)).isSome

inductive NTag where
  | a
  | b
  deriving Repr, Inhabited, DecidableEq

def NTag.toBits : NTag → BitVec 1
  | .a => (0 : BitVec 1)
  | .b => (1 : BitVec 1)

def NTag.tags : Zig.TagTree NTag :=
  (.node (.node .nil 0 .a .nil) 1 .b .nil)

def NTag.ofInt? (v : Int) : Option NTag := Zig.TagTree.find? NTag.tags v

def NTag.isNamed (_ : NTag) : Bool := true

instance : Zig.Packed NTag 1 where
  toBits := NTag.toBits
  ofBits b := (NTag.ofInt? (Zig.val false b)).getD default
  valid b := (NTag.ofInt? (Zig.val false b)).isSome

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
    let i5 ← pure (i1)
    let i6 ← Zig.load (Vector (BitVec 8) 2) 1 i5
    pure (.ret i6)) : Zig.MM halfBytesLocals halfBytesExit).run' { (default : halfBytesLocals) with u := s1 }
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
    let i7 ← pure i2
    let _i8 ← Zig.storeBitsOf .big (α := BitVec 8) 4 4 16 i7 p1
    let i9 ← pure i2
    let _i10 ← Zig.storeBitsOf .big (α := BitVec 8) 4 4 24 i9 (119 : BitVec 8)
    let i11 ← pure (i2)
    let i12 ← Zig.load (Vector (BitVec 8) 4) 1 i11
    pure (.ret i12)) : Zig.MM nestedBytesLocals nestedBytesExit).run' { (default : nestedBytesLocals) with s := s2 }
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
  | br8

def nibbleByte (p0 : BitVec 12) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 2 2
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 12) 2 i3 p0
    let i6 ← pure (i2)
    let i7 ← pure (Zig.lt false p1 (2 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site nibbleByteLocals 11 .outOfBounds))) : Zig.MM nibbleByteLocals nibbleByteExit) with
    | .br8 => (do
      let i13 ← Zig.callM (Zig.checkIndex (2 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i6.elem 1 p1))
      pure (.ret i13))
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
    let i5 ← Zig.load (S) 4 i1
    let i6 ← pure ((i5).x)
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
    let i5 ← pure (i1)
    let i6 ← Zig.load (Vector (BitVec 8) 2) 1 i5
    pure (.ret i6)) : Zig.MM unionBytesLocals unionBytesExit).run' { (default : unionBytesLocals) with u := s1 }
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
    let i5 ← Zig.load (U) 2 i1
    let i6 ← Zig.callR (U.get_b i5)
    pure (.ret i6)) : Zig.MM unionFromBytesLocals unionFromBytesExit).run' { (default : unionFromBytesLocals) with u := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unionFromBytes

structure unionLowLocals where
  local1 : U
  deriving Inhabited

inductive unionLowExit where
  | ret (v : BitVec 8)

def unionLow (p0 : BitVec 16) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := (U.set_a (p0) s.local1) })
    let i6 ← pure ((← get).local1)
    let i7 ← Zig.call (U.get_s i6)
    let i8 ← pure ((i7).lo)
    pure (.ret i8)) : Zig.M unionLowLocals unionLowExit).run' (default : unionLowLocals)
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
    let i6 ← pure i2
    let i7 ← pure i6
    let _i8 ← Zig.storeBitsOf .big (α := BitVec 8) 2 2 0 i7 p1
    let i9 ← Zig.load (U) 2 i2
    let i10 ← Zig.callR (U.get_a i9)
    pure (.ret i10)) : Zig.MM unionWriteLowLocals unionWriteLowExit).run' { (default : unionWriteLowLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] unionWriteLow

end BigEndian.PackedBits.V0_14_1.Mips64