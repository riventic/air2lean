-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":6,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace EncExactness.V0_14_1.OptError

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure payloadPtrLocals where
  deriving Inhabited

inductive payloadPtrExit where
  | ret (v : Option (Zig.Ptr))
  | br1

def payloadPtr (p0 : Zig.Ptr) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.optionalErrorIsSomeW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain) 1 p0
      if i2 then (do
        let i4 ← pure p0
        let i5 ← pure (some i4)
        pure (.ret i5))
      else (do
        pure .br1)) : Zig.MM payloadPtrLocals payloadPtrExit) with
    | .br1 => (do
      pure (.ret none))
    | e => pure e) : Zig.MM payloadPtrLocals payloadPtrExit).run' (default : payloadPtrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] payloadPtr

structure storeOptLocals where
  deriving Inhabited

inductive storeOptExit where
  | ret

def storeOpt (p0 : Zig.Ptr) (p1 : Zig.ErrName) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure (some p1)
    let _i3 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEncW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 1 p0 i2)
    pure .ret) : Zig.MM storeOptLocals storeOptExit).run' (default : storeOptLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] storeOpt

structure storeErrLocals where
  deriving Inhabited

inductive storeErrExit where
  | ret

def storeErr (p0 : Zig.Ptr) (p1 : Zig.ErrName) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (Zig.ErrName) := Zig.errorEncW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Zig.ErrName) 1 p0 p1)
    pure .ret) : Zig.MM storeErrLocals storeErrExit).run' (default : storeErrLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] storeErr

structure sameViaLocals where
  deriving Inhabited

inductive sameViaExit where
  | ret (v : Bool)

def sameVia (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← (letI : Zig.Enc (Zig.ErrName) := Zig.errorEncW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.load (Zig.ErrName) 1 p0)
    let i3 ← (letI : Zig.Enc (Zig.ErrName) := Zig.errorEncW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.load (Zig.ErrName) 1 p1)
    let i4 ← pure (i2 == i3)
    pure (.ret i4)) : Zig.MM sameViaLocals sameViaExit).run' (default : sameViaLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sameVia

structure sameOptAndErrLocals where
  o : Zig.Ptr
  x : Zig.Ptr
  deriving Inhabited

inductive sameOptAndErrExit where
  | ret (v : Bool)
  | br7

def sameOptAndErr (p0 : Zig.ErrName) : Zig.MemM (Bool) := do
  let s1 ← Zig.allocStack 1 1
  let s3 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).o
    let _i2 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEncW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 1 i1 none)
    let i3 ← pure (← get).x
    let _i4 ← (letI : Zig.Enc (Zig.ErrName) := Zig.errorEncW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Zig.ErrName) 1 i3 "E0")
    let _i5 ← Zig.callM (storeOpt i1 p0)
    let _i6 ← Zig.callM (storeErr i3 p0)
    match ← ((do
      let i8 ← Zig.callM (payloadPtr i1)
      let i9 ← Zig.callR (Zig.optPtrIsSome i8)
      if i9 then (do
        let i11 ← Zig.optPayload i8
        let i12 ← pure (i11)
        let i13 ← pure (i3)
        let i14 ← Zig.callM (sameVia i12 i13)
        pure (.ret i14))
      else (do
        pure .br7)) : Zig.MM sameOptAndErrLocals sameOptAndErrExit) with
    | .br7 => (do
      pure (.ret false))
    | e => pure e) : Zig.MM sameOptAndErrLocals sameOptAndErrExit).run' { (default : sameOptAndErrLocals) with o := s1, x := s3 }
  Zig.free s3
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sameOptAndErr

structure unionRoundTripLocals where
  deriving Inhabited

inductive unionRoundTripExit where
  | ret (v : Bool)

def unionRoundTrip (p0 : Zig.Ptr) (p1 : Zig.ErrName) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← pure ((.error p1) : Except Zig.ErrName (Unit))
    let _i3 ← (letI : Zig.Enc (Except Zig.ErrName (Unit)) := Zig.errorUnionEncW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Unit))); Zig.store (α := Except Zig.ErrName (Unit)) 1 p0 i2)
    let i4 ← (letI : Zig.Enc (Except Zig.ErrName (Unit)) := Zig.errorUnionEncW 6 (⟨#["E0", "E1", "E10", "E11", "E12", "E13", "E14", "E15", "E16", "E17", "E18", "E19", "E2", "E20", "E21", "E22", "E23", "E24", "E25", "E26", "E27", "E28", "E29", "E3", "E30", "E31", "E32", "E33", "E34", "E35", "E36", "E37", "E38", "E39", "E4", "E5", "E6", "E7", "E8", "E9"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Unit))); Zig.load (Except Zig.ErrName (Unit)) 1 p0)
    let i5 ← pure (Zig.isNonErr i4)
    if i5 then (do
      let _i7 ← Zig.callR (Zig.unwrapPayload i4)
      pure (.ret false))
    else (do
      let _i9 ← Zig.callR (Zig.unwrapErr i4)
      let i10 ← Zig.callR (Zig.unwrapErr i4)
      let i11 ← pure (i10 == p1)
      pure (.ret i11))) : Zig.MM unionRoundTripLocals unionRoundTripExit).run' (default : unionRoundTripLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionRoundTrip

end EncExactness.V0_14_1.OptError