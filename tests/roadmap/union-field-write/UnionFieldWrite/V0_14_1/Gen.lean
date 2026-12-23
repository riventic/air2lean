-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace UnionFieldWrite.V0_14_1

structure W where
  lo : BitVec 32
  flag : Bool
  rest : Vector (BitVec 8) 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc W :=
  Zig.Enc.record 8 4 (fun (v : W) => (v.lo, v.flag, v.rest)) (fun t => ({ lo := t.1, flag := t.2.1, rest := t.2.2 } : W)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 4 (Zig.boolEncLoose) (Zig.Enc.Parts.last 5 (inferInstance : Zig.Enc (Vector (BitVec 8) 3)))))

structure U where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def U.get_q (u : U) : Zig.Result (BitVec 64) := Zig.Raw.get (BitVec 64) u.bytes

def U.set_q (v : BitVec 64) (u : U) : U :=
  ⟨Zig.Raw.set u.bytes v⟩

def U.get_w (u : U) : Zig.Result (W) := Zig.Raw.get (W) u.bytes

def U.set_w (v : W) (u : U) : U :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc U where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure S where
  tag : BitVec 8
  u : U
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc S :=
  Zig.Enc.record 16 8 (fun (v : S) => (v.tag, v.u)) (fun t => ({ tag := t.1, u := t.2 } : S)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (U))))

structure Q__struct_1 where
  a : BitVec 8
  b : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Q__struct_1 :=
  Zig.Enc.record 8 4 (fun (v : Q__struct_1) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : Q__struct_1)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

structure Q where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def Q.get_q (u : Q) : Zig.Result (BitVec 64) := Zig.Raw.get (BitVec 64) u.bytes

def Q.set_q (v : BitVec 64) (u : Q) : Q :=
  ⟨Zig.Raw.set u.bytes v⟩

def Q.get_w (u : Q) : Zig.Result (Q__struct_1) := Zig.Raw.get (Q__struct_1) u.bytes

def Q.set_w (v : Q__struct_1) (u : Q) : Q :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc Q where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure P__struct_1 where
  lo : BitVec 32
  hi : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc P__struct_1 :=
  Zig.Enc.record 8 4 (fun (v : P__struct_1) => (v.lo, v.hi)) (fun t => ({ lo := t.1, hi := t.2 } : P__struct_1)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

inductive PS2__enum_1 where
  | a
  | b
  deriving Repr, Inhabited, DecidableEq

def PS2__enum_1.toBits : PS2__enum_1 → BitVec 5
  | .a => (0 : BitVec 5)
  | .b => (1 : BitVec 5)

def PS2__enum_1.tags : Zig.TagTree PS2__enum_1 :=
  (.node (.node .nil 0 .a .nil) 1 .b .nil)

def PS2__enum_1.ofInt? (v : Int) : Option PS2__enum_1 := Zig.TagTree.find? PS2__enum_1.tags v

def PS2__enum_1.isNamed (_ : PS2__enum_1) : Bool := true

instance : Zig.Packed PS2__enum_1 5 where
  toBits := PS2__enum_1.toBits
  ofBits b := (PS2__enum_1.ofInt? (Zig.val false b)).getD default
  valid b := (PS2__enum_1.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc PS2__enum_1 where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 5 ← Zig.Enc.decode bs
    match PS2__enum_1.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure PS2 where
  a : BitVec 3
  e : PS2__enum_1
  c : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed PS2 16 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 16 <<< 0) ||| ((Zig.Packed.toBits v.e).setWidth 16 <<< 3) ||| ((Zig.Packed.toBits v.c).setWidth 16 <<< 8)
  ofBits b := { a := Zig.Packed.get b 0, e := Zig.Packed.get b 3, c := Zig.Packed.get b 8 }
  valid b := Zig.Packed.validAt (PS2__enum_1) b 3

instance : Zig.Enc PS2 where
  size := 2
  align := 2
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure PU2 where
  bytes : Vector Zig.Byte 2
  deriving Repr, Inhabited, DecidableEq

def PU2.get_b (u : PU2) : Zig.Result (BitVec 16) := Zig.PackedU.get (BitVec 16) u.bytes

def PU2.set_b (v : BitVec 16) (u : PU2) : PU2 :=
  ⟨Zig.PackedU.set u.bytes v⟩

def PU2.get_s (u : PU2) : Zig.Result (PS2) := Zig.PackedU.get (PS2) u.bytes

def PU2.set_s (v : PS2) (u : PU2) : PU2 :=
  ⟨Zig.PackedU.set u.bytes v⟩

instance : Zig.Packed PU2 16 where
  toBits u := Zig.PackedU.bitsOf 16 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 16 u.bytes.toArray

instance : Zig.Enc PU2 where
  size := 2
  align := 2
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

inductive E where
  | a
  | b
  deriving Repr, Inhabited, DecidableEq

def E.toBits : E → BitVec 8
  | .a => (0 : BitVec 8)
  | .b => (1 : BitVec 8)

def E.tags : Zig.TagTree E :=
  (.node (.node .nil 0 .a .nil) 1 .b .nil)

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

structure PS where
  lo : BitVec 8
  e : E
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed PS 16 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 16 <<< 0) ||| ((Zig.Packed.toBits v.e).setWidth 16 <<< 8)
  ofBits b := { lo := Zig.Packed.get b 0, e := Zig.Packed.get b 8 }
  valid b := Zig.Packed.validAt (E) b 8

instance : Zig.Enc PS where
  size := 2
  align := 2
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure PU where
  bytes : Vector Zig.Byte 2
  deriving Repr, Inhabited, DecidableEq

def PU.get_b (u : PU) : Zig.Result (BitVec 16) := Zig.PackedU.get (BitVec 16) u.bytes

def PU.set_b (v : BitVec 16) (u : PU) : PU :=
  ⟨Zig.PackedU.set u.bytes v⟩

def PU.get_s (u : PU) : Zig.Result (PS) := Zig.PackedU.get (PS) u.bytes

def PU.set_s (v : PS) (u : PU) : PU :=
  ⟨Zig.PackedU.set u.bytes v⟩

instance : Zig.Packed PU 16 where
  toBits u := Zig.PackedU.bitsOf 16 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 16 u.bytes.toArray

instance : Zig.Enc PU where
  size := 2
  align := 2
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

structure P where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def P.get_p (u : P) : Zig.Result (Zig.Ptr) := Zig.Raw.get (Zig.Ptr) u.bytes

def P.set_p (v : Zig.Ptr) (u : P) : P :=
  ⟨Zig.Raw.set u.bytes v⟩

def P.get_w (u : P) : Zig.Result (P__struct_1) := Zig.Raw.get (P__struct_1) u.bytes

def P.set_w (v : P__struct_1) (u : P) : P :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc P where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure N__struct_1__union_1 where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def N__struct_1__union_1.get_x (u : N__struct_1__union_1) : Zig.Result (BitVec 32) := Zig.Raw.get (BitVec 32) u.bytes

def N__struct_1__union_1.set_x (v : BitVec 32) (u : N__struct_1__union_1) : N__struct_1__union_1 :=
  ⟨Zig.Raw.set u.bytes v⟩

def N__struct_1__union_1.get_y (u : N__struct_1__union_1) : Zig.Result (BitVec 32) := Zig.Raw.get (BitVec 32) u.bytes

def N__struct_1__union_1.set_y (v : BitVec 32) (u : N__struct_1__union_1) : N__struct_1__union_1 :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc N__struct_1__union_1 where
  size := 4
  align := 4
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

structure N__struct_1 where
  flag : Bool
  pad : Vector (BitVec 8) 3
  inner : N__struct_1__union_1
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc N__struct_1 :=
  Zig.Enc.record 8 4 (fun (v : N__struct_1) => (v.flag, v.pad, v.inner)) (fun t => ({ flag := t.1, pad := t.2.1, inner := t.2.2 } : N__struct_1)) (Zig.Enc.Parts.cons 0 (Zig.boolEncLoose) (Zig.Enc.Parts.cons 1 (inferInstance : Zig.Enc (Vector (BitVec 8) 3)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (N__struct_1__union_1)))))

structure N where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def N.get_q (u : N) : Zig.Result (BitVec 64) := Zig.Raw.get (BitVec 64) u.bytes

def N.set_q (v : BitVec 64) (u : N) : N :=
  ⟨Zig.Raw.set u.bytes v⟩

def N.get_w (u : N) : Zig.Result (N__struct_1) := Zig.Raw.get (N__struct_1) u.bytes

def N.set_w (v : N__struct_1) (u : N) : N :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc N where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure ErrorView__struct_1 where
  a : BitVec 32
  b : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc ErrorView__struct_1 :=
  Zig.Enc.record 8 4 (fun (v : ErrorView__struct_1) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : ErrorView__struct_1)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

structure ErrorView where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def ErrorView.get_s (u : ErrorView) : Zig.Result (ErrorView__struct_1) := Zig.Raw.get (ErrorView__struct_1) u.bytes

def ErrorView.set_s (v : ErrorView__struct_1) (u : ErrorView) : ErrorView :=
  ⟨Zig.Raw.set u.bytes v⟩

def ErrorView.get_words (u : ErrorView) : Zig.Result (Vector (BitVec 32) 2) := Zig.Raw.get (Vector (BitVec 32) 2) u.bytes

def ErrorView.set_words (v : Vector (BitVec 32) 2) (u : ErrorView) : ErrorView :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc ErrorView where
  size := 8
  align := 4
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

inductive UTag where
  | q
  | w
  deriving Repr, Inhabited, DecidableEq

def UTag.toBits : UTag → BitVec 1
  | .q => (0 : BitVec 1)
  | .w => (1 : BitVec 1)

def UTag.tags : Zig.TagTree UTag :=
  (.node (.node .nil 0 .q .nil) 1 .w .nil)

def UTag.ofInt? (v : Int) : Option UTag := Zig.TagTree.find? UTag.tags v

def UTag.isNamed (_ : UTag) : Bool := true

instance : Zig.Packed UTag 1 where
  toBits := UTag.toBits
  ofBits b := (UTag.ofInt? (Zig.val false b)).getD default
  valid b := (UTag.ofInt? (Zig.val false b)).isSome

inductive QTag where
  | q
  | w
  deriving Repr, Inhabited, DecidableEq

def QTag.toBits : QTag → BitVec 1
  | .q => (0 : BitVec 1)
  | .w => (1 : BitVec 1)

def QTag.tags : Zig.TagTree QTag :=
  (.node (.node .nil 0 .q .nil) 1 .w .nil)

def QTag.ofInt? (v : Int) : Option QTag := Zig.TagTree.find? QTag.tags v

def QTag.isNamed (_ : QTag) : Bool := true

instance : Zig.Packed QTag 1 where
  toBits := QTag.toBits
  ofBits b := (QTag.ofInt? (Zig.val false b)).getD default
  valid b := (QTag.ofInt? (Zig.val false b)).isSome

inductive PU2Tag where
  | b
  | s
  deriving Repr, Inhabited, DecidableEq

def PU2Tag.toBits : PU2Tag → BitVec 1
  | .b => (0 : BitVec 1)
  | .s => (1 : BitVec 1)

def PU2Tag.tags : Zig.TagTree PU2Tag :=
  (.node (.node .nil 0 .b .nil) 1 .s .nil)

def PU2Tag.ofInt? (v : Int) : Option PU2Tag := Zig.TagTree.find? PU2Tag.tags v

def PU2Tag.isNamed (_ : PU2Tag) : Bool := true

instance : Zig.Packed PU2Tag 1 where
  toBits := PU2Tag.toBits
  ofBits b := (PU2Tag.ofInt? (Zig.val false b)).getD default
  valid b := (PU2Tag.ofInt? (Zig.val false b)).isSome

inductive PUTag where
  | b
  | s
  deriving Repr, Inhabited, DecidableEq

def PUTag.toBits : PUTag → BitVec 1
  | .b => (0 : BitVec 1)
  | .s => (1 : BitVec 1)

def PUTag.tags : Zig.TagTree PUTag :=
  (.node (.node .nil 0 .b .nil) 1 .s .nil)

def PUTag.ofInt? (v : Int) : Option PUTag := Zig.TagTree.find? PUTag.tags v

def PUTag.isNamed (_ : PUTag) : Bool := true

instance : Zig.Packed PUTag 1 where
  toBits := PUTag.toBits
  ofBits b := (PUTag.ofInt? (Zig.val false b)).getD default
  valid b := (PUTag.ofInt? (Zig.val false b)).isSome

inductive PTag where
  | p
  | w
  deriving Repr, Inhabited, DecidableEq

def PTag.toBits : PTag → BitVec 1
  | .p => (0 : BitVec 1)
  | .w => (1 : BitVec 1)

def PTag.tags : Zig.TagTree PTag :=
  (.node (.node .nil 0 .p .nil) 1 .w .nil)

def PTag.ofInt? (v : Int) : Option PTag := Zig.TagTree.find? PTag.tags v

def PTag.isNamed (_ : PTag) : Bool := true

instance : Zig.Packed PTag 1 where
  toBits := PTag.toBits
  ofBits b := (PTag.ofInt? (Zig.val false b)).getD default
  valid b := (PTag.ofInt? (Zig.val false b)).isSome

inductive NTag where
  | q
  | w
  deriving Repr, Inhabited, DecidableEq

def NTag.toBits : NTag → BitVec 1
  | .q => (0 : BitVec 1)
  | .w => (1 : BitVec 1)

def NTag.tags : Zig.TagTree NTag :=
  (.node (.node .nil 0 .q .nil) 1 .w .nil)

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

structure copyBackLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive copyBackExit where
  | ret

def copyBack (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).c
    let i3 ← Zig.load (U) 8 p0
    let _i4 ← Zig.store (α := U) 8 i2 i3
    let i5 ← pure i2
    let i6 ← pure i5
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 p1
    let i8 ← Zig.load (U) 8 i2
    let _i9 ← Zig.store (α := U) 8 p0 i8
    pure .ret) : Zig.MM copyBackLocals copyBackExit).run' { (default : copyBackLocals) with c := s2 }
  Zig.free s2
  match e with
  | .ret => pure ()

attribute [zig_run] copyBack

structure writePayloadLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive writePayloadExit where
  | ret
  | br5

def writePayload (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let s11 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i3 ← pure (i2 &&& (3 : BitVec 64))
    let i4 ← pure (i3 == (0 : BitVec 64))
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site writePayloadLocals 8 .panic))) : Zig.MM writePayloadLocals writePayloadExit) with
    | .br5 => (do
      let i10 ← Zig.callM (Zig.checkAlign 4 p0 >>= fun _ => pure p0)
      let i11 ← pure (← get).c
      let i12 ← Zig.load (ErrorView) 4 i10
      let _i13 ← Zig.store (α := ErrorView) 4 i11 i12
      let i14 ← pure i11
      let i15 ← pure i14
      let _i16 ← Zig.store (α := BitVec 32) 4 i15 p1
      let i17 ← Zig.load (ErrorView) 4 i11
      let _i18 ← Zig.store (α := ErrorView) 4 i10 i17
      pure .ret)
    | e => pure e) : Zig.MM writePayloadLocals writePayloadExit).run' { (default : writePayloadLocals) with c := s11 }
  Zig.free s11
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] writePayload

structure errorKeptLocals where
  e : Zig.Ptr
  deriving Inhabited

inductive errorKeptExit where
  | ret (v : BitVec 8)
  | br5
  | br13 (v : BitVec 8)

def errorKept (p0 : BitVec 32) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 8 4
  let e ← ((do
    let i1 ← pure (← get).e
    let _i2 ← Zig.store (α := Except Zig.ErrName (BitVec 32)) 4 i1 (.error "Busy" : Except Zig.ErrName (BitVec 32))
    let i3 ← pure (i1)
    let _i4 ← Zig.callM (writePayload i3 p0)
    match ← ((do
      let i6 ← Zig.load (Except Zig.ErrName (BitVec 32)) 4 i1
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let _i9 ← Zig.callR (Zig.unwrapPayload i6)
        pure .br5)
      else (do
        let _i11 ← Zig.callR (Zig.unwrapErr i6)
        let i12 ← Zig.callR (Zig.unwrapErr i6)
        match ← ((do
          let i14 ← pure (i12 == "Busy")
          if i14 then (do
            pure (.br13 (1 : BitVec 8)))
          else (do
            pure (.br13 (2 : BitVec 8)))) : Zig.MM errorKeptLocals errorKeptExit) with
        | .br13 v13 => (do
          pure (.ret v13))
        | e => pure e)) : Zig.MM errorKeptLocals errorKeptExit) with
    | .br5 => (do
      pure (.ret (0 : BitVec 8)))
    | e => pure e) : Zig.MM errorKeptLocals errorKeptExit).run' { (default : errorKeptLocals) with e := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] errorKept

structure externByteLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive externByteExit where
  | ret (v : BitVec 64)

def externByte (p0 : BitVec 64) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 64) 8 i3 p0
    let i6 ← pure i2
    let i7 ← pure i6
    let _i8 ← Zig.store (α := BitVec 32) 4 i7 p1
    let i9 ← Zig.load (U) 8 i2
    let i10 ← Zig.callR (U.get_q i9)
    pure (.ret i10)) : Zig.MM externByteLocals externByteExit).run' { (default : externByteLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] externByte

structure externNestedLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive externNestedExit where
  | ret (v : BitVec 64)

def externNested (p0 : BitVec 64) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 64) 8 i3 p0
    let i6 ← pure i2
    let i7 ← Zig.callM (Zig.ptrProject i6 (·.add 4))
    let i8 ← pure i7
    let _i9 ← Zig.store (α := BitVec 32) 4 i8 p1
    let i10 ← Zig.load (N) 8 i2
    let i11 ← Zig.callR (N.get_q i10)
    pure (.ret i11)) : Zig.MM externNestedLocals externNestedExit).run' { (default : externNestedLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] externNested

structure externPaddingLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive externPaddingExit where
  | ret (v : BitVec 64)

def externPadding (p0 : BitVec 64) (p1 : BitVec 8) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 64) 8 i3 p0
    let i6 ← pure i2
    let i7 ← pure i6
    let _i8 ← Zig.store (α := BitVec 8) 4 i7 p1
    let i9 ← Zig.load (Q) 8 i2
    let i10 ← Zig.callR (Q.get_q i9)
    pure (.ret i10)) : Zig.MM externPaddingLocals externPaddingExit).run' { (default : externPaddingLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] externPadding

structure externPointerLocals where
  x : Zig.Ptr
  u : Zig.Ptr
  deriving Inhabited

inductive externPointerExit where
  | ret (v : BitVec 32)

def externPointer (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 1 1
  let s3 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).x
    let _i2 ← Zig.store (α := BitVec 8) 1 i1 (1 : BitVec 8)
    let i3 ← pure (← get).u
    let i4 ← pure i3
    let i5 ← pure (i1)
    let _i6 ← Zig.store (α := Zig.Ptr) 8 i4 i5
    let i8 ← pure i3
    let i9 ← pure i8
    let _i10 ← Zig.store (α := BitVec 32) 4 i9 p0
    let i11 ← Zig.load (P) 8 i3
    let i12 ← Zig.callR (P.get_w i11)
    let i13 ← pure ((i12).hi)
    let i14 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i1)))
    let i15 ← pure (Zig.shr false i14 (32 : BitVec 6))
    let i16 ← pure (Zig.trunc 32 i15)
    let i17 ← pure (i13 ^^^ i16)
    pure (.ret i17)) : Zig.MM externPointerLocals externPointerExit).run' { (default : externPointerLocals) with x := s1, u := s3 }
  Zig.free s3
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] externPointer

structure externPtrFieldLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive externPtrFieldExit where
  | ret (v : BitVec 64)

def externPtrField (p0 : BitVec 64) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 64) 8 i3 p0
    let i6 ← pure i2
    let i7 ← pure i6
    let _i8 ← Zig.store (α := BitVec 32) 4 i7 p1
    let i9 ← Zig.load (U) 8 i2
    let i10 ← Zig.callR (U.get_q i9)
    pure (.ret i10)) : Zig.MM externPtrFieldLocals externPtrFieldExit).run' { (default : externPtrFieldLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] externPtrField

structure inStructLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive inStructExit where
  | ret (v : BitVec 64)

def inStruct (p0 : BitVec 64) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 8
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 8) 8 i3 (1 : BitVec 8)
    let i5 ← Zig.callM (Zig.ptrProject i2 (·.add 8))
    let i6 ← pure i5
    let _i7 ← Zig.store (α := BitVec 64) 8 i6 p0
    let i9 ← Zig.callM (Zig.ptrProject i2 (·.add 8))
    let i10 ← pure i9
    let i11 ← pure i10
    let _i12 ← Zig.store (α := BitVec 32) 4 i11 p1
    let i13 ← Zig.load (S) 8 i2
    let i14 ← pure ((i13).u)
    let i15 ← Zig.callR (U.get_q i14)
    pure (.ret i15)) : Zig.MM inStructLocals inStructExit).run' { (default : inStructLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] inStruct

structure packedBitsLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive packedBitsExit where
  | ret (v : BitVec 16)

def packedBits (p0 : BitVec 16) (p1 : BitVec 8) : Zig.MemM (BitVec 16) := do
  let s2 ← Zig.allocStack 2 2
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 16) 2 i3 p0
    let i6 ← pure i2
    let i7 ← Zig.callM (Zig.ptrProject i6 (·.add 1))
    let _i8 ← Zig.store (α := BitVec 8) 1 i7 p1
    let i9 ← Zig.load (PU2) 2 i2
    let i10 ← Zig.callR (PU2.get_b i9)
    pure (.ret i10)) : Zig.MM packedBitsLocals packedBitsExit).run' { (default : packedBitsLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] packedBits

structure packedByteLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive packedByteExit where
  | ret (v : BitVec 16)

def packedByte (p0 : BitVec 16) (p1 : BitVec 8) : Zig.MemM (BitVec 16) := do
  let s2 ← Zig.allocStack 2 2
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 16) 2 i3 p0
    let i6 ← pure i2
    let i7 ← pure i6
    let _i8 ← Zig.store (α := BitVec 8) 2 i7 p1
    let i9 ← Zig.load (PU) 2 i2
    let i10 ← Zig.callR (PU.get_b i9)
    pure (.ret i10)) : Zig.MM packedByteLocals packedByteExit).run' { (default : packedByteLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] packedByte

structure viaCopyLocals where
  u : Zig.Ptr
  deriving Inhabited

inductive viaCopyExit where
  | ret (v : BitVec 64)

def viaCopy (p0 : BitVec 64) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).u
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 64) 8 i3 p0
    let _i6 ← Zig.callM (copyBack i2 p1)
    let i7 ← Zig.load (U) 8 i2
    let i8 ← Zig.callR (U.get_q i7)
    pure (.ret i8)) : Zig.MM viaCopyLocals viaCopyExit).run' { (default : viaCopyLocals) with u := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] viaCopy

end UnionFieldWrite.V0_14_1