-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace PackedCasts.V0_14_1.PackedEq

structure U where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def U.get_i (u : U) : Zig.Result (BitVec 32) := Zig.PackedU.get (BitVec 32) u.bytes

def U.modify_i (g : BitVec 32 → BitVec 32) (u : U) : U :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 32) u.bytes)))⟩

def U.get_h (u : U) : Zig.Result (Zig.F32) := Zig.PackedU.get (Zig.F32) u.bytes

def U.modify_h (g : Zig.F32 → Zig.F32) (u : U) : U :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (Zig.F32) u.bytes)))⟩

instance : Zig.Packed U 32 where
  toBits u := Zig.PackedU.bitsOf 32 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 4 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 32 u.bytes.toArray

instance : Zig.Enc U where
  size := 4
  align := 4
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

structure W where
  u : U
  a : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed W 40 where
  toBits v := ((Zig.Packed.toBits v.u).setWidth 40 <<< 0) ||| ((Zig.Packed.toBits v.a).setWidth 40 <<< 32)
  ofBits b := { u := Zig.Packed.get b 0, a := Zig.Packed.get b 32 }
  mask v := ((Zig.Packed.mask v.u).setWidth 40 <<< 0) ||| ((BitVec.allOnes 8).setWidth 40 <<< 32)

inductive Mode where
  | off
  | low
  | high
  deriving Repr, Inhabited, DecidableEq

def Mode.toBits : Mode → BitVec 2
  | .off => (0 : BitVec 2)
  | .low => (1 : BitVec 2)
  | .high => (2 : BitVec 2)

def Mode.tags : Zig.TagTree Mode :=
  (.node (.node .nil 0 .off .nil) 1 .low (.node .nil 2 .high .nil))

def Mode.ofInt? (v : Int) : Option Mode := Zig.TagTree.find? Mode.tags v

def Mode.isNamed (_ : Mode) : Bool := true

instance : Zig.Packed Mode 2 where
  toBits := Mode.toBits
  ofBits b := (Mode.ofInt? (Zig.val false b)).getD default
  valid b := (Mode.ofInt? (Zig.val false b)).isSome

structure In where
  b : BitVec 4
  m : Mode
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed In 6 where
  toBits v := ((Zig.Packed.toBits v.b).setWidth 6 <<< 0) ||| ((Zig.Packed.toBits v.m).setWidth 6 <<< 4)
  ofBits b := { b := Zig.Packed.get b 0, m := Zig.Packed.get b 4 }
  valid b := Zig.Packed.validAt (Mode) b 4

structure I where
  a : BitVec 10
  «in» : In
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed I 16 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 16 <<< 0) ||| ((Zig.Packed.toBits v.«in»).setWidth 16 <<< 10)
  ofBits b := { a := Zig.Packed.get b 0, «in» := Zig.Packed.get b 10 }
  valid b := Zig.Packed.validAt (In) b 10

structure F where
  f : Zig.F32
  a : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed F 40 where
  toBits v := ((Zig.Packed.toBits v.f).setWidth 40 <<< 0) ||| ((Zig.Packed.toBits v.a).setWidth 40 <<< 32)
  ofBits b := { f := Zig.Packed.get b 0, a := Zig.Packed.get b 32 }
  mask v := ((Zig.Packed.mask v.f).setWidth 40 <<< 0) ||| ((BitVec.allOnes 8).setWidth 40 <<< 32)

inductive UTag where
  | i
  | h
  deriving Repr, Inhabited, DecidableEq

def UTag.toBits : UTag → BitVec 1
  | .i => (0 : BitVec 1)
  | .h => (1 : BitVec 1)

def UTag.tags : Zig.TagTree UTag :=
  (.node (.node .nil 0 .i .nil) 1 .h .nil)

def UTag.ofInt? (v : Int) : Option UTag := Zig.TagTree.find? UTag.tags v

def UTag.isNamed (_ : UTag) : Bool := true

instance : Zig.Packed UTag 1 where
  toBits := UTag.toBits
  ofBits b := (UTag.ofInt? (Zig.val false b)).getD default
  valid b := (UTag.ofInt? (Zig.val false b)).isSome

structure eqFloatLocals where
  local1 : F
  deriving Inhabited

inductive eqFloatExit where
  | ret (v : Bool)

def eqFloat (p0 : Zig.F32) : Zig.Result (Bool) := do
  let e ← ((do
    modify (fun s => { s with local1 := { s.local1 with f := p0 } })
    modify (fun s => { s with local1 := { s.local1 with a := (1 : BitVec 8) } })
    let _i7 ← pure ((0 : BitVec 8))
    let _i8 ← pure ((0 : BitVec 8))
    let i9 ← pure ((← get).local1)
    let i10 ← Zig.Packed.eq? i9 ({ f := (Zig.Float.ofBits (1069547520 : BitVec 32) : Zig.F32), a := (1 : BitVec 8) } : F)
    pure (.ret i10)) : Zig.M eqFloatLocals eqFloatExit).run' (default : eqFloatLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqFloat

structure eqIntLocals where
  deriving Inhabited

inductive eqIntExit where
  | ret (v : Bool)

def eqInt (p0 : I) (p1 : I) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure (p0 == p1)
    pure (.ret i2)) : Zig.M eqIntLocals eqIntExit).run' (default : eqIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqInt

structure eqNanLocals where
  local1 : F
  deriving Inhabited

inductive eqNanExit where
  | ret (v : Bool)

def eqNan (p0 : Zig.F32) : Zig.Result (Bool) := do
  let e ← ((do
    let i3 ← pure (Zig.Float.div p0 p0)
    modify (fun s => { s with local1 := { s.local1 with f := i3 } })
    modify (fun s => { s with local1 := { s.local1 with a := (1 : BitVec 8) } })
    let _i8 ← pure ((0 : BitVec 8))
    let _i9 ← pure ((0 : BitVec 8))
    let i10 ← pure ((← get).local1)
    let i11 ← Zig.Packed.eq? i10 ({ f := (Zig.Float.ofBits (2143289344 : BitVec 32) : Zig.F32), a := (1 : BitVec 8) } : F)
    pure (.ret i11)) : Zig.M eqNanLocals eqNanExit).run' (default : eqNanLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqNan

structure eqUnionNegNanLocals where
  local2 : W
  local10 : W
  deriving Inhabited

inductive eqUnionNegNanExit where
  | ret (v : Bool)

def eqUnionNegNan (p0 : Zig.F32) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (Zig.Float.div p0 p0)
    modify (fun s => { s with local2 := { s.local2 with u := (U.modify_h (fun _ => i1) (s.local2).u) } })
    modify (fun s => { s with local2 := { s.local2 with a := (1 : BitVec 8) } })
    let i13 ← pure (Zig.Float.neg i1)
    modify (fun s => { s with local10 := { s.local10 with u := (U.modify_h (fun _ => i13) (s.local10).u) } })
    modify (fun s => { s with local10 := { s.local10 with a := (1 : BitVec 8) } })
    let i19 ← pure ((← get).local2)
    let i20 ← pure ((← get).local10)
    let i21 ← Zig.Packed.eq? i19 i20
    pure (.ret i21)) : Zig.M eqUnionNegNanLocals eqUnionNegNanExit).run' (default : eqUnionNegNanLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqUnionNegNan

structure eqUnionViewsLocals where
  local1 : W
  deriving Inhabited

inductive eqUnionViewsExit where
  | ret (v : Bool)

def eqUnionViews (p0 : BitVec 32) : Zig.Result (Bool) := do
  let e ← ((do
    modify (fun s => { s with local1 := { s.local1 with u := (U.modify_i (fun _ => p0) (s.local1).u) } })
    modify (fun s => { s with local1 := { s.local1 with a := (1 : BitVec 8) } })
    let _i9 ← pure ((0 : BitVec 8))
    let _i10 ← pure ((0 : BitVec 8))
    let i11 ← pure ((← get).local1)
    let i12 ← Zig.Packed.eq? i11 ({ u := (⟨Zig.PackedU.init 4 ((Zig.Float.ofBits (1065353216 : BitVec 32) : Zig.F32) : Zig.F32)⟩ : U), a := (1 : BitVec 8) } : W)
    pure (.ret i12)) : Zig.M eqUnionViewsLocals eqUnionViewsExit).run' (default : eqUnionViewsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqUnionViews

structure eqZerosLocals where
  local1 : F
  local7 : F
  deriving Inhabited

inductive eqZerosExit where
  | ret (v : Bool)

def eqZeros (p0 : Zig.F32) : Zig.Result (Bool) := do
  let e ← ((do
    modify (fun s => { s with local1 := { s.local1 with f := p0 } })
    modify (fun s => { s with local1 := { s.local1 with a := (1 : BitVec 8) } })
    let i9 ← pure (Zig.Float.neg p0)
    modify (fun s => { s with local7 := { s.local7 with f := i9 } })
    modify (fun s => { s with local7 := { s.local7 with a := (1 : BitVec 8) } })
    let i14 ← pure ((← get).local1)
    let i15 ← pure ((← get).local7)
    let i16 ← Zig.Packed.eq? i14 i15
    pure (.ret i16)) : Zig.M eqZerosLocals eqZerosExit).run' (default : eqZerosLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqZeros

structure neNanLocals where
  local1 : F
  deriving Inhabited

inductive neNanExit where
  | ret (v : Bool)

def neNan (p0 : Zig.F32) : Zig.Result (Bool) := do
  let e ← ((do
    let i3 ← pure (Zig.Float.div p0 p0)
    modify (fun s => { s with local1 := { s.local1 with f := i3 } })
    modify (fun s => { s with local1 := { s.local1 with a := (1 : BitVec 8) } })
    let _i8 ← pure ((0 : BitVec 8))
    let _i9 ← pure ((0 : BitVec 8))
    let i10 ← pure ((← get).local1)
    let i11 ← (do pure (!(← Zig.Packed.eq? i10 ({ f := (Zig.Float.ofBits (2143289344 : BitVec 32) : Zig.F32), a := (1 : BitVec 8) } : F))))
    pure (.ret i11)) : Zig.M neNanLocals neNanExit).run' (default : neNanLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] neNan

end PackedCasts.V0_14_1.PackedEq