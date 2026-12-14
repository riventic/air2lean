-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace PackedCasts.V0_17_1.PackedConst016

structure UW where
  bytes : Vector Zig.Byte 16
  deriving Repr, Inhabited, DecidableEq

def UW.get_x (u : UW) : Zig.Result (BitVec 128) := Zig.PackedU.get (BitVec 128) u.bytes

def UW.modify_x (g : BitVec 128 → BitVec 128) (u : UW) : UW :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 128) u.bytes)))⟩

def UW.get_y (u : UW) : Zig.Result (BitVec 128) := Zig.PackedU.get (BitVec 128) u.bytes

def UW.modify_y (g : BitVec 128 → BitVec 128) (u : UW) : UW :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 128) u.bytes)))⟩

instance : Zig.Packed UW 128 where
  toBits u := Zig.PackedU.bitsOf 128 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 16 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 128 u.bytes.toArray

instance : Zig.Enc UW where
  size := 16
  align := 16
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 16 bs⟩

structure US where
  bytes : Vector Zig.Byte 2
  deriving Repr, Inhabited, DecidableEq

def US.get_i (u : US) : Zig.Result (BitVec 12) := (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .little false 12; Zig.PackedU.get (BitVec 12) u.bytes)

def US.modify_i (g : BitVec 12 → BitVec 12) (u : US) : US :=
  (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .little false 12; ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 12) u.bytes)))⟩)

def US.get_j (u : US) : Zig.Result (BitVec 12) := (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .little true 12; Zig.PackedU.get (BitVec 12) u.bytes)

def US.modify_j (g : BitVec 12 → BitVec 12) (u : US) : US :=
  (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .little true 12; ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 12) u.bytes)))⟩)

instance : Zig.Packed US 12 where
  toBits u := Zig.PackedU.bitsOf 12 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 12 u.bytes.toArray

instance : Zig.Enc US where
  size := 2
  align := 2
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

structure UF where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def UF.get_i (u : UF) : Zig.Result (BitVec 32) := Zig.PackedU.get (BitVec 32) u.bytes

def UF.modify_i (g : BitVec 32 → BitVec 32) (u : UF) : UF :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 32) u.bytes)))⟩

def UF.get_f (u : UF) : Zig.Result (Zig.F32) := Zig.PackedU.get (Zig.F32) u.bytes

def UF.modify_f (g : Zig.F32 → Zig.F32) (u : UF) : UF :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (Zig.F32) u.bytes)))⟩

instance : Zig.Packed UF 32 where
  toBits u := Zig.PackedU.bitsOf 32 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 4 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 32 u.bytes.toArray

instance : Zig.Enc UF where
  size := 4
  align := 4
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

structure UE where
  bytes : Vector Zig.Byte 2
  deriving Repr, Inhabited, DecidableEq

def UE.get_i (u : UE) : Zig.Result (BitVec 16) := Zig.PackedU.get (BitVec 16) u.bytes

def UE.modify_i (g : BitVec 16 → BitVec 16) (u : UE) : UE :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 16) u.bytes)))⟩

def UE.get_j (u : UE) : Zig.Result (BitVec 16) := Zig.PackedU.get (BitVec 16) u.bytes

def UE.modify_j (g : BitVec 16 → BitVec 16) (u : UE) : UE :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 16) u.bytes)))⟩

instance : Zig.Packed UE 16 where
  toBits u := Zig.PackedU.bitsOf 16 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 16 u.bytes.toArray

instance : Zig.Enc UE where
  size := 2
  align := 2
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

structure U3 where
  bytes : Vector Zig.Byte 1
  deriving Repr, Inhabited, DecidableEq

def U3.get_a (u : U3) : Zig.Result (BitVec 3) := (letI : Zig.Enc (BitVec 3) := Zig.intEncExt .little false 3; Zig.PackedU.get (BitVec 3) u.bytes)

def U3.modify_a (g : BitVec 3 → BitVec 3) (u : U3) : U3 :=
  (letI : Zig.Enc (BitVec 3) := Zig.intEncExt .little false 3; ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 3) u.bytes)))⟩)

def U3.get_b (u : U3) : Zig.Result (BitVec 3) := (letI : Zig.Enc (BitVec 3) := Zig.intEncExt .little true 3; Zig.PackedU.get (BitVec 3) u.bytes)

def U3.modify_b (g : BitVec 3 → BitVec 3) (u : U3) : U3 :=
  (letI : Zig.Enc (BitVec 3) := Zig.intEncExt .little true 3; ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 3) u.bytes)))⟩)

instance : Zig.Packed U3 3 where
  toBits u := Zig.PackedU.bitsOf 3 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 1 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 3 u.bytes.toArray

instance : Zig.Enc U3 where
  size := 1
  align := 1
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 1 bs⟩

structure U where
  bytes : Vector Zig.Byte 2
  deriving Repr, Inhabited, DecidableEq

def U.get_i (u : U) : Zig.Result (BitVec 16) := Zig.PackedU.get (BitVec 16) u.bytes

def U.modify_i (g : BitVec 16 → BitVec 16) (u : U) : U :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 16) u.bytes)))⟩

def U.get_j (u : U) : Zig.Result (BitVec 16) := Zig.PackedU.get (BitVec 16) u.bytes

def U.modify_j (g : BitVec 16 → BitVec 16) (u : U) : U :=
  ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 16) u.bytes)))⟩

instance : Zig.Packed U 16 where
  toBits u := Zig.PackedU.bitsOf 16 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 16 u.bytes.toArray

instance : Zig.Enc U where
  size := 2
  align := 2
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

structure eqConstLocals where
  deriving Inhabited

inductive eqConstExit where
  | ret (v : Bool)

def eqConst (p0 : U) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.Packed.eq? p0 (Zig.Packed.ofBits (291 : BitVec 16) : U)
    pure (.ret i1)) : Zig.M eqConstLocals eqConstExit).run' (default : eqConstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqConst

structure eqExplicitLocals where
  deriving Inhabited

inductive eqExplicitExit where
  | ret (v : Bool)

def eqExplicit (p0 : UE) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.Packed.eq? p0 (Zig.Packed.ofBits (65534 : BitVec 16) : UE)
    pure (.ret i1)) : Zig.M eqExplicitLocals eqExplicitExit).run' (default : eqExplicitLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqExplicit

structure eqFloatConstLocals where
  deriving Inhabited

inductive eqFloatConstExit where
  | ret (v : Bool)

def eqFloatConst (p0 : UF) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.Packed.eq? p0 (Zig.Packed.ofBits (1069547520 : BitVec 32) : UF)
    pure (.ret i1)) : Zig.M eqFloatConstLocals eqFloatConstExit).run' (default : eqFloatConstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqFloatConst

structure eqNarrowLocals where
  deriving Inhabited

inductive eqNarrowExit where
  | ret (v : Bool)

def eqNarrow (p0 : U3) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.Packed.eq? p0 (Zig.Packed.ofBits (7 : BitVec 3) : U3)
    pure (.ret i1)) : Zig.M eqNarrowLocals eqNarrowExit).run' (default : eqNarrowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqNarrow

structure eqSignedLocals where
  deriving Inhabited

inductive eqSignedExit where
  | ret (v : Bool)

def eqSigned (p0 : US) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.Packed.eq? p0 (Zig.Packed.ofBits (4091 : BitVec 12) : US)
    pure (.ret i1)) : Zig.M eqSignedLocals eqSignedExit).run' (default : eqSignedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqSigned

structure eqSignedPosLocals where
  deriving Inhabited

inductive eqSignedPosExit where
  | ret (v : Bool)

def eqSignedPos (p0 : US) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.Packed.eq? p0 (Zig.Packed.ofBits (2047 : BitVec 12) : US)
    pure (.ret i1)) : Zig.M eqSignedPosLocals eqSignedPosExit).run' (default : eqSignedPosLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqSignedPos

structure eqWideLocals where
  deriving Inhabited

inductive eqWideExit where
  | ret (v : Bool)

def eqWide (p0 : UW) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.Packed.eq? p0 (Zig.Packed.ofBits (340282366920938463463374607431768211455 : BitVec 128) : UW)
    pure (.ret i1)) : Zig.M eqWideLocals eqWideExit).run' (default : eqWideLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqWide

structure neConstNegLocals where
  deriving Inhabited

inductive neConstNegExit where
  | ret (v : Bool)

def neConstNeg (p0 : U) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← (do pure (!(← Zig.Packed.eq? p0 (Zig.Packed.ofBits (65534 : BitVec 16) : U))))
    pure (.ret i1)) : Zig.M neConstNegLocals neConstNegExit).run' (default : neConstNegLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] neConstNeg

structure takeULocals where
  deriving Inhabited

inductive takeUExit where
  | ret (v : BitVec 16)

def takeU (p0 : U) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← Zig.call (U.get_i p0)
    pure (.ret i1)) : Zig.M takeULocals takeUExit).run' (default : takeULocals)
  match e with
  | .ret v => pure v

attribute [zig_run] takeU

structure passConstLocals where
  deriving Inhabited

inductive passConstExit where
  | ret (v : BitVec 16)

def passConst  : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i0 ← Zig.call (takeU (Zig.Packed.ofBits (60876 : BitVec 16) : U))
    pure (.ret i0)) : Zig.M passConstLocals passConstExit).run' (default : passConstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] passConst

structure switchUnionLocals where
  deriving Inhabited

inductive switchUnionExit where
  | ret (v : BitVec 8)
  | br1 (v : BitVec 8)

def switchUnion (p0 : U) : Zig.Result (BitVec 8) := do
  let e ← ((do
    match ← ((do
      if (← Zig.Packed.eq? p0 (Zig.Packed.ofBits (1 : BitVec 16) : U)) then (do
        pure (.br1 (1 : BitVec 8)))
      else (do
        if (← Zig.Packed.eq? p0 (Zig.Packed.ofBits (65535 : BitVec 16) : U)) then (do
          pure (.br1 (2 : BitVec 8)))
        else (do
          pure (.br1 (0 : BitVec 8))))) : Zig.M switchUnionLocals switchUnionExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.M switchUnionLocals switchUnionExit).run' (default : switchUnionLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] switchUnion

end PackedCasts.V0_17_1.PackedConst016