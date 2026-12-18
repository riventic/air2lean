-- air2lean-profile: {"admission":"unqualified-build-mode","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_x86_64","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace PackedCasts.V0_14_1.TupleItemsX64

inductive Mode where
  | off
  | low
  | high
  deriving Repr, Inhabited, DecidableEq

def Mode.toBits : Mode → BitVec 8
  | .off => (0 : BitVec 8)
  | .low => (1 : BitVec 8)
  | .high => (2 : BitVec 8)

def Mode.tags : Zig.TagTree Mode :=
  (.node (.node .nil 0 .off .nil) 1 .low (.node .nil 2 .high .nil))

def Mode.ofInt? (v : Int) : Option Mode := Zig.TagTree.find? Mode.tags v

def Mode.isNamed (_ : Mode) : Bool := true

instance : Zig.Packed Mode 8 where
  toBits := Mode.toBits
  ofBits b := (Mode.ofInt? (Zig.val false b)).getD default
  valid b := (Mode.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Mode where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    match Mode.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Holder where
  t : BitVec 8 × BitVec 16
  c : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Holder where
  size := 6
  align := 2
  encode v := Zig.Enc.fields 6 [(0, (letI : Zig.Enc (BitVec 8 × BitVec 16) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))); Zig.Enc.encode v.t)), (4, Zig.Enc.encode v.c)]
  decode bs := do pure { t := ← (letI : Zig.Enc (BitVec 8 × BitVec 16) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))); Zig.Enc.decodeAt bs 0), c := ← Zig.Enc.decodeAt bs 4 }

structure Ext where
  a : BitVec 8
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Ext where
  size := 2
  align := 1
  encode v := Zig.Enc.fields 2 [(0, Zig.Enc.encode v.a), (1, Zig.Enc.encode v.b)]
  decode bs := do pure { a := ← Zig.Enc.decodeAt bs 0, b := ← Zig.Enc.decodeAt bs 1 }

structure Bits where
  lo : BitVec 4
  hi : BitVec 4
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Bits 8 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 8 <<< 4)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 4 }

instance : Zig.Enc Bits where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure holdersToIntLocals where
  deriving Inhabited

inductive holdersToIntExit where
  | ret (v : BitVec 96)

def holdersToInt (p0 : Vector (Holder) 2) : Zig.Result (BitVec 96) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Holder) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 6 2 (fun (v : Holder) => (v.t, v.c)) (fun t => ({ t := t.1, c := t.2 } : Holder)) (Zig.Enc.Parts.cons 0 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 8))))); (letI : Zig.Enc (BitVec 96) := Zig.intEncExt .little false 96; Zig.reprCast (BitVec 96) (p0 : Vector (Holder) 2)))
    pure (.ret i1)) : Zig.M holdersToIntLocals holdersToIntExit).run' (default : holdersToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] holdersToInt

structure intToHolderLocals where
  deriving Inhabited

inductive intToHolderExit where
  | ret (v : BitVec 16)

def intToHolder (p0 : BitVec 96) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 96) := Zig.intEncExt .little false 96; (letI : Zig.Enc (Vector (Holder) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 6 2 (fun (v : Holder) => (v.t, v.c)) (fun t => ({ t := t.1, c := t.2 } : Holder)) (Zig.Enc.Parts.cons 0 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 8))))); Zig.reprCast (Vector (Holder) 2) (p0 : BitVec 96)))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).t)
    let i4 ← pure ((i3).2)
    pure (.ret i4)) : Zig.M intToHolderLocals intToHolderExit).run' (default : intToHolderLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToHolder

structure intToMixedFLocals where
  deriving Inhabited

inductive intToMixedFExit where
  | ret (v : Zig.F32)

def intToMixedF (p0 : BitVec 96) : Zig.Result (Zig.F32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 96) := Zig.intEncExt .little false 96; (letI : Zig.Enc (Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1) := Zig.Enc.vectorWith 1 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Vector (BitVec 8) 2)) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.tupleCons 3 (inferInstance : Zig.Enc (Mode)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (Zig.F32)) (Zig.Enc.tupleCons 8 (inferInstance : Zig.Enc (Ext)) (Zig.Enc.tupleLast 12 4 10 (inferInstance : Zig.Enc (Bits)))))))); Zig.reprCast (Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1) (p0 : BitVec 96)))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).2.2.2.1)
    pure (.ret i3)) : Zig.M intToMixedFLocals intToMixedFExit).run' (default : intToMixedFLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToMixedF

structure intToMixedHiLocals where
  deriving Inhabited

inductive intToMixedHiExit where
  | ret (v : BitVec 4)

def intToMixedHi (p0 : BitVec 96) : Zig.Result (BitVec 4) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 96) := Zig.intEncExt .little false 96; (letI : Zig.Enc (Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1) := Zig.Enc.vectorWith 1 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Vector (BitVec 8) 2)) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.tupleCons 3 (inferInstance : Zig.Enc (Mode)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (Zig.F32)) (Zig.Enc.tupleCons 8 (inferInstance : Zig.Enc (Ext)) (Zig.Enc.tupleLast 12 4 10 (inferInstance : Zig.Enc (Bits)))))))); Zig.reprCast (Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1) (p0 : BitVec 96)))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).2.2.2.2.2)
    let i4 ← pure ((i3).hi)
    pure (.ret i4)) : Zig.M intToMixedHiLocals intToMixedHiExit).run' (default : intToMixedHiLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToMixedHi

structure intToMixedModeLocals where
  deriving Inhabited

inductive intToMixedModeExit where
  | ret (v : Mode)

def intToMixedMode (p0 : BitVec 96) : Zig.Result (Mode) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 96) := Zig.intEncExt .little false 96; (letI : Zig.Enc (Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1) := Zig.Enc.vectorWith 1 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Vector (BitVec 8) 2)) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.tupleCons 3 (inferInstance : Zig.Enc (Mode)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (Zig.F32)) (Zig.Enc.tupleCons 8 (inferInstance : Zig.Enc (Ext)) (Zig.Enc.tupleLast 12 4 10 (inferInstance : Zig.Enc (Bits)))))))); Zig.reprCast (Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1) (p0 : BitVec 96)))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).2.2.1)
    pure (.ret i3)) : Zig.M intToMixedModeLocals intToMixedModeExit).run' (default : intToMixedModeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToMixedMode

structure intToNestedLocals where
  deriving Inhabited

inductive intToNestedExit where
  | ret (v : BitVec 8)

def intToNested (p0 : BitVec 64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector ((BitVec 8 × BitVec 8) × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 2 1 1 (inferInstance : Zig.Enc (BitVec 8)))) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector ((BitVec 8 × BitVec 8) × BitVec 16) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).1)
    let i4 ← pure ((i3).2)
    pure (.ret i4)) : Zig.M intToNestedLocals intToNestedExit).run' (default : intToNestedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToNested

structure intToOdd10Locals where
  deriving Inhabited

inductive intToOdd10Exit where
  | ret (v : BitVec 12)

def intToOdd10 (p0 : BitVec 64) : Zig.Result (BitVec 12) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 12 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.intEncExt .little true 12) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (BitVec 12 × BitVec 8) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).1)
    pure (.ret i3)) : Zig.M intToOdd10Locals intToOdd10Exit).run' (default : intToOdd10Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToOdd10

structure intToOne1Locals where
  deriving Inhabited

inductive intToOne1Exit where
  | ret (v : BitVec 32)

def intToOne1 (p0 : BitVec 64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 32) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleLast 4 4 0 (inferInstance : Zig.Enc (BitVec 32))); Zig.reprCast (Vector (BitVec 32) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2))
    pure (.ret i3)) : Zig.M intToOne1Locals intToOne1Exit).run' (default : intToOne1Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToOne1

structure intToOptPairLocals where
  deriving Inhabited

inductive intToOptPairExit where
  | ret (v : BitVec 16)
  | br2 (v : BitVec 16)

def intToOptPair (p0 : BitVec 96) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 96) := Zig.intEncExt .little false 96; (letI : Zig.Enc (Vector (Option (BitVec 8 × BitVec 16)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.optionRepr (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (Vector (Option (BitVec 8 × BitVec 16)) 2) (p0 : BitVec 96)))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        let i7 ← pure ((i6).2)
        pure (.br2 i7))
      else (do
        pure (.br2 (65535 : BitVec 16)))) : Zig.M intToOptPairLocals intToOptPairExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M intToOptPairLocals intToOptPairExit).run' (default : intToOptPairLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptPair

structure intToPair00Locals where
  deriving Inhabited

inductive intToPair00Exit where
  | ret (v : BitVec 8)

def intToPair00 (p0 : BitVec 64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 8 × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (BitVec 8 × BitVec 16) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).1)
    pure (.ret i3)) : Zig.M intToPair00Locals intToPair00Exit).run' (default : intToPair00Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToPair00

structure intToPair11Locals where
  deriving Inhabited

inductive intToPair11Exit where
  | ret (v : BitVec 16)

def intToPair11 (p0 : BitVec 64) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 8 × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (BitVec 8 × BitVec 16) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).2)
    pure (.ret i3)) : Zig.M intToPair11Locals intToPair11Exit).run' (default : intToPair11Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToPair11

structure intToTri10Locals where
  deriving Inhabited

inductive intToTri10Exit where
  | ret (v : BitVec 24)

def intToTri10 (p0 : BitVec 128) : Zig.Result (BitVec 24) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 24 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.intEncExt .little false 24) (Zig.Enc.tupleLast 8 4 4 (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (BitVec 24 × BitVec 8) 2) (p0 : BitVec 128))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).1)
    pure (.ret i3)) : Zig.M intToTri10Locals intToTri10Exit).run' (default : intToTri10Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToTri10

structure intToTri11Locals where
  deriving Inhabited

inductive intToTri11Exit where
  | ret (v : BitVec 8)

def intToTri11 (p0 : BitVec 128) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 24 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.intEncExt .little false 24) (Zig.Enc.tupleLast 8 4 4 (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (BitVec 24 × BitVec 8) 2) (p0 : BitVec 128))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).2)
    pure (.ret i3)) : Zig.M intToTri11Locals intToTri11Exit).run' (default : intToTri11Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToTri11

structure intToWide1Locals where
  deriving Inhabited

inductive intToWide1Exit where
  | ret (v : BitVec 32)

def intToWide1 (p0 : BitVec 192) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 192) := Zig.intEncExt .little false 192; (letI : Zig.Enc (Vector (BitVec 8 × BitVec 32 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.tupleLast 12 4 8 (inferInstance : Zig.Enc (BitVec 8))))); Zig.reprCast (Vector (BitVec 8 × BitVec 32 × BitVec 8) 2) (p0 : BitVec 192)))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).2.1)
    pure (.ret i3)) : Zig.M intToWide1Locals intToWide1Exit).run' (default : intToWide1Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToWide1

structure intToWide2Locals where
  deriving Inhabited

inductive intToWide2Exit where
  | ret (v : BitVec 8)

def intToWide2 (p0 : BitVec 192) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 192) := Zig.intEncExt .little false 192; (letI : Zig.Enc (Vector (BitVec 8 × BitVec 32 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.tupleLast 12 4 8 (inferInstance : Zig.Enc (BitVec 8))))); Zig.reprCast (Vector (BitVec 8 × BitVec 32 × BitVec 8) 2) (p0 : BitVec 192)))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).2.2)
    pure (.ret i3)) : Zig.M intToWide2Locals intToWide2Exit).run' (default : intToWide2Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToWide2

structure mixedToIntLocals where
  deriving Inhabited

inductive mixedToIntExit where
  | ret (v : BitVec 96)

def mixedToInt (p0 : Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1) : Zig.Result (BitVec 96) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1) := Zig.Enc.vectorWith 1 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Vector (BitVec 8) 2)) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.tupleCons 3 (inferInstance : Zig.Enc (Mode)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (Zig.F32)) (Zig.Enc.tupleCons 8 (inferInstance : Zig.Enc (Ext)) (Zig.Enc.tupleLast 12 4 10 (inferInstance : Zig.Enc (Bits)))))))); (letI : Zig.Enc (BitVec 96) := Zig.intEncExt .little false 96; Zig.reprCast (BitVec 96) (p0 : Vector (Vector (BitVec 8) 2 × Bool × Mode × Zig.F32 × Ext × Bits) 1)))
    pure (.ret i1)) : Zig.M mixedToIntLocals mixedToIntExit).run' (default : mixedToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mixedToInt

structure nestedToIntLocals where
  deriving Inhabited

inductive nestedToIntExit where
  | ret (v : BitVec 64)

def nestedToInt (p0 : Vector ((BitVec 8 × BitVec 8) × BitVec 16) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector ((BitVec 8 × BitVec 8) × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 2 1 1 (inferInstance : Zig.Enc (BitVec 8)))) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (BitVec 64) (p0 : Vector ((BitVec 8 × BitVec 8) × BitVec 16) 2))
    pure (.ret i1)) : Zig.M nestedToIntLocals nestedToIntExit).run' (default : nestedToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] nestedToInt

structure onesToIntLocals where
  deriving Inhabited

inductive onesToIntExit where
  | ret (v : BitVec 64)

def onesToInt (p0 : Vector (BitVec 32) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 32) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleLast 4 4 0 (inferInstance : Zig.Enc (BitVec 32))); Zig.reprCast (BitVec 64) (p0 : Vector (BitVec 32) 2))
    pure (.ret i1)) : Zig.M onesToIntLocals onesToIntExit).run' (default : onesToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] onesToInt

structure optPairsToIntLocals where
  deriving Inhabited

inductive optPairsToIntExit where
  | ret (v : BitVec 96)

def optPairsToInt (p0 : Vector (Option (BitVec 8 × BitVec 16)) 2) : Zig.Result (BitVec 96) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (BitVec 8 × BitVec 16)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.optionRepr (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))))); (letI : Zig.Enc (BitVec 96) := Zig.intEncExt .little false 96; Zig.reprCast (BitVec 96) (p0 : Vector (Option (BitVec 8 × BitVec 16)) 2)))
    pure (.ret i1)) : Zig.M optPairsToIntLocals optPairsToIntExit).run' (default : optPairsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optPairsToInt

structure pairsToIntLocals where
  deriving Inhabited

inductive pairsToIntExit where
  | ret (v : BitVec 64)

def pairsToInt (p0 : Vector (BitVec 8 × BitVec 16) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 8 × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (BitVec 64) (p0 : Vector (BitVec 8 × BitVec 16) 2))
    pure (.ret i1)) : Zig.M pairsToIntLocals pairsToIntExit).run' (default : pairsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] pairsToInt

structure trisToIntLocals where
  deriving Inhabited

inductive trisToIntExit where
  | ret (v : BitVec 128)

def trisToInt (p0 : Vector (BitVec 24 × BitVec 8) 2) : Zig.Result (BitVec 128) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 24 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.intEncExt .little false 24) (Zig.Enc.tupleLast 8 4 4 (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (BitVec 128) (p0 : Vector (BitVec 24 × BitVec 8) 2))
    pure (.ret i1)) : Zig.M trisToIntLocals trisToIntExit).run' (default : trisToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] trisToInt

structure widesToIntLocals where
  deriving Inhabited

inductive widesToIntExit where
  | ret (v : BitVec 192)

def widesToInt (p0 : Vector (BitVec 8 × BitVec 32 × BitVec 8) 2) : Zig.Result (BitVec 192) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 8 × BitVec 32 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.tupleLast 12 4 8 (inferInstance : Zig.Enc (BitVec 8))))); (letI : Zig.Enc (BitVec 192) := Zig.intEncExt .little false 192; Zig.reprCast (BitVec 192) (p0 : Vector (BitVec 8 × BitVec 32 × BitVec 8) 2)))
    pure (.ret i1)) : Zig.M widesToIntLocals widesToIntExit).run' (default : widesToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] widesToInt

end PackedCasts.V0_14_1.TupleItemsX64