-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace PackedCasts.V0_17_1.PackedEq016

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

structure P where
  bytes : Vector Zig.Byte 2
  deriving Repr, Inhabited, DecidableEq

def P.get_i (u : P) : Zig.Result (BitVec 12) := (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .little false 12; Zig.PackedU.get (BitVec 12) u.bytes)

def P.modify_i (g : BitVec 12 → BitVec 12) (u : P) : P :=
  (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .little false 12; ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 12) u.bytes)))⟩)

def P.get_j (u : P) : Zig.Result (BitVec 12) := (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .little true 12; Zig.PackedU.get (BitVec 12) u.bytes)

def P.modify_j (g : BitVec 12 → BitVec 12) (u : P) : P :=
  (letI : Zig.Enc (BitVec 12) := Zig.intEncExt .little true 12; ⟨Zig.PackedU.set u.bytes (g (Zig.Raw.getD (Zig.PackedU.get (BitVec 12) u.bytes)))⟩)

instance : Zig.Packed P 12 where
  toBits u := Zig.PackedU.bitsOf 12 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 2 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 12 u.bytes.toArray

instance : Zig.Enc P where
  size := 2
  align := 2
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 2 bs⟩

structure F where
  f : Zig.F32
  a : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed F 40 where
  toBits v := ((Zig.Packed.toBits v.f).setWidth 40 <<< 0) ||| ((Zig.Packed.toBits v.a).setWidth 40 <<< 32)
  ofBits b := { f := Zig.Packed.get b 0, a := Zig.Packed.get b 32 }
  mask v := ((Zig.Packed.mask v.f).setWidth 40 <<< 0) ||| ((BitVec.allOnes 8).setWidth 40 <<< 32)

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: packed_eq016.word
  (Zig.Enc.encode ((0 : BitVec 16) : BitVec 16), 2, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure eqPaddingLocals where
  local3 : P
  deriving Inhabited

inductive eqPaddingExit where
  | ret (v : Bool)

def eqPadding (p0 : BitVec 12) : Zig.MemM (Bool) := do
  let e ← ((do
    Zig.store (α := BitVec 16) 2 (⟨some 0, 0⟩ : Zig.Ptr) (61731 : BitVec 16)
    let i2 ← Zig.load (P) 2 (⟨some 0, 0⟩ : Zig.Ptr)
    modify (fun s => { s with local3 := (P.modify_i (fun _ => p0) s.local3) })
    let i7 ← pure ((← get).local3)
    let i8 ← Zig.Packed.eq? i2 i7
    pure (.ret i8)) : Zig.MM eqPaddingLocals eqPaddingExit).run' (default : eqPaddingLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqPadding

structure eqUnionNegNanLocals where
  local2 : U
  local6 : U
  deriving Inhabited

inductive eqUnionNegNanExit where
  | ret (v : Bool)

def eqUnionNegNan (p0 : Zig.F32) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (Zig.Float.div p0 p0)
    modify (fun s => { s with local2 := (U.modify_h (fun _ => i1) s.local2) })
    let i8 ← pure (Zig.Float.neg i1)
    modify (fun s => { s with local6 := (U.modify_h (fun _ => i8) s.local6) })
    let i11 ← pure ((← get).local2)
    let i12 ← pure ((← get).local6)
    let i13 ← Zig.Packed.eq? i11 i12
    pure (.ret i13)) : Zig.M eqUnionNegNanLocals eqUnionNegNanExit).run' (default : eqUnionNegNanLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqUnionNegNan

structure eqUnionViewsLocals where
  local2 : U
  local6 : U
  deriving Inhabited

inductive eqUnionViewsExit where
  | ret (v : Bool)

def eqUnionViews (p0 : BitVec 32) (p1 : Zig.F32) : Zig.Result (Bool) := do
  let e ← ((do
    modify (fun s => { s with local2 := (U.modify_i (fun _ => p0) s.local2) })
    modify (fun s => { s with local6 := (U.modify_h (fun _ => p1) s.local6) })
    let i10 ← pure ((← get).local2)
    let i11 ← pure ((← get).local6)
    let i12 ← Zig.Packed.eq? i10 i11
    pure (.ret i12)) : Zig.M eqUnionViewsLocals eqUnionViewsExit).run' (default : eqUnionViewsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqUnionViews

structure switchFloatLocals where
  local1 : F
  deriving Inhabited

inductive switchFloatExit where
  | ret (v : BitVec 8)
  | br8 (v : BitVec 8)

def switchFloat (p0 : Zig.F32) : Zig.Result (BitVec 8) := do
  let e ← ((do
    modify (fun s => { s with local1 := { s.local1 with f := p0 } })
    modify (fun s => { s with local1 := { s.local1 with a := (1 : BitVec 8) } })
    let i7 ← pure ((← get).local1)
    match ← ((do
      if (← Zig.Packed.eq? i7 (Zig.Packed.ofBits (5364514816 : BitVec 40) : F)) then (do
        pure (.br8 (1 : BitVec 8)))
      else (do
        if (← Zig.Packed.eq? i7 (Zig.Packed.ofBits (5370806272 : BitVec 40) : F)) then (do
          pure (.br8 (2 : BitVec 8)))
        else (do
          pure (.br8 (0 : BitVec 8))))) : Zig.M switchFloatLocals switchFloatExit) with
    | .br8 v8 => (do
      pure (.ret v8))
    | e => pure e) : Zig.M switchFloatLocals switchFloatExit).run' (default : switchFloatLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] switchFloat

structure switchNanLocals where
  local1 : F
  deriving Inhabited

inductive switchNanExit where
  | ret (v : BitVec 8)
  | br9 (v : BitVec 8)

def switchNan (p0 : Zig.F32) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i3 ← pure (Zig.Float.div p0 p0)
    modify (fun s => { s with local1 := { s.local1 with f := i3 } })
    modify (fun s => { s with local1 := { s.local1 with a := (1 : BitVec 8) } })
    let i8 ← pure ((← get).local1)
    match ← ((do
      if (← Zig.Packed.eq? i8 (Zig.Packed.ofBits (6438256640 : BitVec 40) : F)) then (do
        pure (.br9 (1 : BitVec 8)))
      else (do
        pure (.br9 (0 : BitVec 8)))) : Zig.M switchNanLocals switchNanExit) with
    | .br9 v9 => (do
      pure (.ret v9))
    | e => pure e) : Zig.M switchNanLocals switchNanExit).run' (default : switchNanLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] switchNan

end PackedCasts.V0_17_1.PackedEq016