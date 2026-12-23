-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace PackedCasts.V0_16_0.ZeroBits

structure ZV where
  z : BitVec 0
  a : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed ZV 8 where
  toBits v := ((Zig.Packed.toBits v.z).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.a).setWidth 8 <<< 0)
  ofBits b := { z := Zig.Packed.get b 0, a := Zig.Packed.get b 0 }

instance : Zig.Enc ZV where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure ZN__struct_1 where
  z : BitVec 0
  c : BitVec 4
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed ZN__struct_1 4 where
  toBits v := ((Zig.Packed.toBits v.z).setWidth 4 <<< 0) ||| ((Zig.Packed.toBits v.c).setWidth 4 <<< 0)
  ofBits b := { z := Zig.Packed.get b 0, c := Zig.Packed.get b 0 }

instance : Zig.Enc ZN__struct_1 where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 4 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure ZN where
  a : BitVec 4
  inner : ZN__struct_1
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed ZN 8 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.inner).setWidth 8 <<< 4)
  ofBits b := { a := Zig.Packed.get b 0, inner := Zig.Packed.get b 4 }

instance : Zig.Enc ZN where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

inductive ZE where
  | only
  deriving Repr, Inhabited, DecidableEq

def ZE.toBits : ZE → BitVec 0
  | .only => (0 : BitVec 0)

def ZE.tags : Zig.TagTree ZE :=
  (.node .nil 0 .only .nil)

def ZE.ofInt? (v : Int) : Option ZE := Zig.TagTree.find? ZE.tags v

def ZE.isNamed (_ : ZE) : Bool := true

instance : Zig.Packed ZE 0 where
  toBits := ZE.toBits
  ofBits b := (ZE.ofInt? (Zig.val false b)).getD default
  valid b := (ZE.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc ZE where
  size := 0
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 0 ← Zig.Enc.decode bs
    match ZE.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure ZD where
  a : BitVec 4
  z : BitVec 0
  b : BitVec 4
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed ZD 8 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.z).setWidth 8 <<< 4) ||| ((Zig.Packed.toBits v.b).setWidth 8 <<< 4)
  ofBits b := { a := Zig.Packed.get b 0, z := Zig.Packed.get b 4, b := Zig.Packed.get b 4 }

instance : Zig.Enc ZD where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure ZA where
  a : BitVec 8
  zs : Vector (BitVec 0) 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc ZA :=
  Zig.Enc.record 1 1 (fun (v : ZA) => (v.a, v.zs)) (fun t => ({ a := t.1, zs := t.2 } : ZA)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 1 (inferInstance : Zig.Enc (Vector (BitVec 0) 3))))

structure Z where
  a : BitVec 4
  z : BitVec 0
  b : BitVec 4
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Z 8 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.z).setWidth 8 <<< 4) ||| ((Zig.Packed.toBits v.b).setWidth 8 <<< 4)
  ofBits b := { a := Zig.Packed.get b 0, z := Zig.Packed.get b 4, b := Zig.Packed.get b 4 }

instance : Zig.Enc Z where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure SE where
  a : BitVec 4
  e : ZE
  b : BitVec 4
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed SE 8 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.e).setWidth 8 <<< 4) ||| ((Zig.Packed.toBits v.b).setWidth 8 <<< 4)
  ofBits b := { a := Zig.Packed.get b 0, e := Zig.Packed.get b 4, b := Zig.Packed.get b 4 }
  valid b := Zig.Packed.validAt (ZE) b 4

instance : Zig.Enc SE where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure S where
  a : BitVec 8
  z : BitVec 0
  b : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc S :=
  Zig.Enc.record 4 2 (fun (v : S) => (v.a, v.z, v.b)) (fun t => ({ a := t.1, z := t.2.1, b := t.2.2 } : S)) (Zig.Enc.Parts.cons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 3 (inferInstance : Zig.Enc (BitVec 0)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 16)))))

structure E where
  a : BitVec 8
  z : Unit
  b : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc E :=
  Zig.Enc.record 4 2 (fun (v : E) => (v.a, v.z, v.b)) (fun t => ({ a := t.1, z := t.2.1, b := t.2.2 } : E)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 1 (inferInstance : Zig.Enc (Unit)) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16)))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure zeroArrayLocals where
  q : Zig.Ptr
  deriving Inhabited

inductive zeroArrayExit where
  | ret (v : BitVec 8)

def zeroArray  : Zig.MemM (BitVec 8) := do
  let s0 ← Zig.allocStack 1 1
  let e ← ((do
    let i0 ← pure (← get).q
    let _i1 ← Zig.store (α := ZA) 1 i0 ({ a := (9 : BitVec 8), zs := (#v[(0 : BitVec 0), (0 : BitVec 0), (0 : BitVec 0)] : Vector (BitVec 0) 3) } : ZA)
    let i2 ← pure i0
    let i3 ← Zig.load (BitVec 8) 1 i2
    let i4 ← Zig.callM (Zig.ptrProject i0 (·.add 1))
    let _i5 ← pure (i4)
    let i6 ← pure (Zig.addWrap i3 (0 : BitVec 8))
    pure (.ret i6)) : Zig.MM zeroArrayLocals zeroArrayExit).run' { (default : zeroArrayLocals) with q := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] zeroArray

structure zeroDefaultLocals where
  q : ZD
  deriving Inhabited

inductive zeroDefaultExit where
  | ret (v : BitVec 8)

def zeroDefault  : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with q := (Zig.Packed.ofBits (101 : BitVec 8) : ZD) })
    let i2 ← pure ((← get).q)
    let i3 ← pure (Zig.Packed.toBits i2)
    pure (.ret i3)) : Zig.M zeroDefaultLocals zeroDefaultExit).run' (default : zeroDefaultLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zeroDefault

structure zeroEnumLocals where
  q : SE
  deriving Inhabited

inductive zeroEnumExit where
  | ret (v : BitVec 8)

def zeroEnum  : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with q := (Zig.Packed.ofBits (241 : BitVec 8) : SE) })
    let i2 ← pure ((← get).q)
    let i3 ← pure (Zig.Packed.toBits i2)
    pure (.ret i3)) : Zig.M zeroEnumLocals zeroEnumExit).run' (default : zeroEnumLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zeroEnum

structure zeroExternLocals where
  q : E
  deriving Inhabited

inductive zeroExternExit where
  | ret (v : BitVec 16)

def zeroExtern  : Zig.Result (BitVec 16) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with q := ({ a := (7 : BitVec 8), z := (), b := (4660 : BitVec 16) } : E) })
    let i3 ← pure (((← get).q).b)
    let i5 ← pure (((← get).q).a)
    let i6 ← Zig.intCast false false 16 i5 (safe := false)
    let i7 ← pure (Zig.addWrap i3 i6)
    pure (.ret i7)) : Zig.M zeroExternLocals zeroExternExit).run' (default : zeroExternLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zeroExtern

structure zeroFieldLocals where
  q : Z
  deriving Inhabited

inductive zeroFieldExit where
  | ret (v : BitVec 8)

def zeroField  : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with q := (Zig.Packed.ofBits (147 : BitVec 8) : Z) })
    let i2 ← pure ((← get).q)
    let i3 ← pure (Zig.Packed.toBits i2)
    pure (.ret i3)) : Zig.M zeroFieldLocals zeroFieldExit).run' (default : zeroFieldLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zeroField

structure zeroFirstLocals where
  q : ZV
  deriving Inhabited

inductive zeroFirstExit where
  | ret (v : BitVec 8)

def zeroFirst  : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with q := (Zig.Packed.ofBits (167 : BitVec 8) : ZV) })
    let i2 ← pure ((← get).q)
    let i3 ← pure (Zig.Packed.toBits i2)
    pure (.ret i3)) : Zig.M zeroFirstLocals zeroFirstExit).run' (default : zeroFirstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zeroFirst

structure zeroNestedLocals where
  q : ZN
  deriving Inhabited

inductive zeroNestedExit where
  | ret (v : BitVec 8)

def zeroNested  : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with q := (Zig.Packed.ofBits (60 : BitVec 8) : ZN) })
    let i2 ← pure ((← get).q)
    let i3 ← pure (Zig.Packed.toBits i2)
    pure (.ret i3)) : Zig.M zeroNestedLocals zeroNestedExit).run' (default : zeroNestedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zeroNested

structure zeroStructLocals where
  q : S
  deriving Inhabited

inductive zeroStructExit where
  | ret (v : BitVec 16)

def zeroStruct  : Zig.Result (BitVec 16) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with q := ({ a := (7 : BitVec 8), z := (0 : BitVec 0), b := (4660 : BitVec 16) } : S) })
    let i3 ← pure (((← get).q).b)
    let i5 ← pure (((← get).q).a)
    let i6 ← Zig.intCast false false 16 i5 (safe := false)
    let i7 ← pure (Zig.addWrap i3 i6)
    pure (.ret i7)) : Zig.M zeroStructLocals zeroStructExit).run' (default : zeroStructLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zeroStruct

end PackedCasts.V0_16_0.ZeroBits