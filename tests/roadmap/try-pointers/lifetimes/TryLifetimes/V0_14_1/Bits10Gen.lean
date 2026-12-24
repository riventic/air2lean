-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":10,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace TryLifetimes.V0_14_1.Bits10

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure cleanup8Locals where
  deriving Inhabited

inductive cleanup8Exit where
  | ret (v : Except Zig.ErrName (BitVec 8))

def cleanup8 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.MemM (Except Zig.ErrName (BitVec 8)) := do
  let e ← ((do
    let _i3 ← Zig.loadDiscardBytes 4 2 p0
    match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0 with
    | .error _ => (do
      let i5 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0
      let i6 ← Zig.load (BitVec 32) 4 p2
      let i7 ← Zig.add false i6 (1 : BitVec 32)
      let _i8 ← Zig.store (α := BitVec 32) 4 p2 i7
      let i9 ← Zig.load (BitVec 32) 4 p1
      let i10 ← Zig.add false i9 (1 : BitVec 32)
      let _i11 ← Zig.store (α := BitVec 32) 4 p1 i10
      let i12 ← pure ((.error i5) : Except Zig.ErrName (BitVec 8))
      pure (.ret i12))
    | .ok v4 => (do
      let i14 ← Zig.load (BitVec 8) 1 v4
      let i15 ← Zig.load (BitVec 32) 4 p1
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← Zig.store (α := BitVec 32) 4 p1 i16
      let i18 ← pure ((.ok i14) : Except Zig.ErrName (BitVec 8))
      pure (.ret i18))) : Zig.MM cleanup8Locals cleanup8Exit).run' (default : cleanup8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] cleanup8

structure incrementLocals where
  deriving Inhabited

inductive incrementExit where
  | ret

def increment (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 32) 4 p0
    let i2 ← pure (Zig.addWrap i1 (1 : BitVec 32))
    let _i3 ← Zig.store (α := BitVec 32) 4 p0 i2
    pure .ret) : Zig.MM incrementLocals incrementExit).run' (default : incrementLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] increment

structure incrementPayloadLocals where
  deriving Inhabited

inductive incrementPayloadExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def incrementPayload (p0 : Zig.Ptr) : Zig.MemM (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let _i1 ← Zig.loadDiscardBytes 8 4 p0
    match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0 with
    | .error _ => (do
      let i3 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0
      let i4 ← pure ((.error i3) : Except Zig.ErrName (BitVec 32))
      pure (.ret i4))
    | .ok v2 => (do
      let _i6 ← Zig.callM (increment v2)
      let i7 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 32)) := Zig.errorUnionEncW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 32))); Zig.load (Except Zig.ErrName (BitVec 32)) 4 p0)
      pure (.ret i7))) : Zig.MM incrementPayloadLocals incrementPayloadExit).run' (default : incrementPayloadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] incrementPayload

structure payloadBytes32Locals where
  deriving Inhabited

inductive payloadBytes32Exit where
  | ret (v : Except Zig.ErrName (BitVec 8))

def payloadBytes32 (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Except Zig.ErrName (BitVec 8)) := do
  let e ← ((do
    let _i2 ← Zig.loadDiscardBytes 8 4 p0
    match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0 with
    | .error _ => (do
      let i4 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0
      let i5 ← pure ((.error i4) : Except Zig.ErrName (BitVec 8))
      pure (.ret i5))
    | .ok v3 => (do
      let i7 ← pure (v3)
      let i8 ← Zig.callM (Zig.ptrProject i7 (·.elem 1 (1 : BitVec 64)))
      let _i9 ← Zig.store (α := BitVec 8) 1 i8 p1
      let i10 ← Zig.callM (Zig.load (BitVec 8) 1 (i7.elem 1 (3 : BitVec 64)))
      let i11 ← pure ((.ok i10) : Except Zig.ErrName (BitVec 8))
      pure (.ret i11))) : Zig.MM payloadBytes32Locals payloadBytes32Exit).run' (default : payloadBytes32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] payloadBytes32

structure readPayloadLocals where
  deriving Inhabited

inductive readPayloadExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def readPayload (p0 : Zig.Ptr) : Zig.MemM (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let _i1 ← Zig.loadDiscardBytes 8 4 p0
    match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0 with
    | .error _ => (do
      let i3 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0
      let i4 ← pure ((.error i3) : Except Zig.ErrName (BitVec 32))
      pure (.ret i4))
    | .ok v2 => (do
      let i6 ← Zig.load (BitVec 32) 4 v2
      let i7 ← pure ((.ok i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))) : Zig.MM readPayloadLocals readPayloadExit).run' (default : readPayloadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] readPayload

structure resetOnError32Locals where
  deriving Inhabited

inductive resetOnError32Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))

def resetOnError32 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    let _i2 ← Zig.loadDiscardBytes 8 4 p0
    match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0 with
    | .error _ => (do
      let i4 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0
      let i5 ← pure ((.ok p1) : Except Zig.ErrName (BitVec 32))
      let _i6 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 32)) := Zig.errorUnionEncW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 32))); Zig.store (α := Except Zig.ErrName (BitVec 32)) 4 p0 i5)
      let i7 ← pure ((.error i4) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i7))
    | .ok v3 => (do
      let i9 ← pure ((.ok v3) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i9))) : Zig.MM resetOnError32Locals resetOnError32Exit).run' (default : resetOnError32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] resetOnError32

structure writeAlias32Locals where
  deriving Inhabited

inductive writeAlias32Exit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def writeAlias32 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let _i2 ← Zig.loadDiscardBytes 8 4 p0
    match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0 with
    | .error _ => (do
      let i4 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0
      let i5 ← pure ((.error i4) : Except Zig.ErrName (BitVec 32))
      pure (.ret i5))
    | .ok v3 => (do
      let _i7 ← Zig.loadDiscardBytes 8 4 p0
      match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0 with
      | .error _ => (do
        let i9 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0
        let i10 ← pure ((.error i9) : Except Zig.ErrName (BitVec 32))
        pure (.ret i10))
      | .ok v8 => (do
        let _i12 ← Zig.store (α := BitVec 32) 4 v3 p1
        let i13 ← Zig.load (BitVec 32) 4 v8
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (BitVec 32))
        pure (.ret i14)))) : Zig.MM writeAlias32Locals writeAlias32Exit).run' (default : writeAlias32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] writeAlias32

structure writeAlias8Locals where
  deriving Inhabited

inductive writeAlias8Exit where
  | ret (v : Except Zig.ErrName (BitVec 8))

def writeAlias8 (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Except Zig.ErrName (BitVec 8)) := do
  let e ← ((do
    let _i2 ← Zig.loadDiscardBytes 4 2 p0
    match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0 with
    | .error _ => (do
      let i4 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0
      let i5 ← pure ((.error i4) : Except Zig.ErrName (BitVec 8))
      pure (.ret i5))
    | .ok v3 => (do
      let _i7 ← Zig.loadDiscardBytes 4 2 p0
      match ← Zig.finiteTryPayloadPtrW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0 with
      | .error _ => (do
        let i9 ← Zig.finiteErrCodeAtW 10 (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0
        let i10 ← pure ((.error i9) : Except Zig.ErrName (BitVec 8))
        pure (.ret i10))
      | .ok v8 => (do
        let _i12 ← Zig.store (α := BitVec 8) 1 v3 p1
        let i13 ← Zig.load (BitVec 8) 1 v8
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (BitVec 8))
        pure (.ret i14)))) : Zig.MM writeAlias8Locals writeAlias8Exit).run' (default : writeAlias8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] writeAlias8

structure writeAliasAnyLocals where
  deriving Inhabited

inductive writeAliasAnyExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def writeAliasAny (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let _i2 ← Zig.loadDiscardBytes 8 4 p0
    match ← Zig.tryPayloadPtrW 10 (BitVec 32) 4 p0 with
    | .error _ => (do
      let i4 ← Zig.errCodeAtW 10 (BitVec 32) 4 p0
      let i5 ← pure ((.error i4) : Except Zig.ErrName (BitVec 32))
      pure (.ret i5))
    | .ok v3 => (do
      let _i7 ← Zig.loadDiscardBytes 8 4 p0
      match ← Zig.tryPayloadPtrW 10 (BitVec 32) 4 p0 with
      | .error _ => (do
        let i9 ← Zig.errCodeAtW 10 (BitVec 32) 4 p0
        let i10 ← pure ((.error i9) : Except Zig.ErrName (BitVec 32))
        pure (.ret i10))
      | .ok v8 => (do
        let _i12 ← Zig.store (α := BitVec 32) 4 v3 p1
        let i13 ← Zig.load (BitVec 32) 4 v8
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (BitVec 32))
        pure (.ret i14)))) : Zig.MM writeAliasAnyLocals writeAliasAnyExit).run' (default : writeAliasAnyLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] writeAliasAny

end TryLifetimes.V0_14_1.Bits10