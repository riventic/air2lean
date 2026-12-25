-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace TryAliases

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure resetOnErrorLocals where
  deriving Inhabited

inductive resetOnErrorExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))

def resetOnError (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    let _i2 ← Zig.loadDiscardBytes 4 2 p0
    match ← Zig.finiteTryPayloadPtr (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0 with
    | .error _ => (do
      let i4 ← Zig.finiteErrCodeAt (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0
      let i5 ← pure ((.ok p1) : Except Zig.ErrName (BitVec 8))
      let _i6 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 8)) := Zig.errorUnionEnc (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8))); Zig.store (α := Except Zig.ErrName (BitVec 8)) 2 p0 i5)
      let i7 ← pure ((.error i4) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i7))
    | .ok v3 => (do
      let i9 ← pure ((.ok v3) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i9))) : Zig.MM resetOnErrorLocals resetOnErrorExit).run' (default : resetOnErrorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] resetOnError

structure twoPathsLocals where
  deriving Inhabited

inductive twoPathsExit where
  | ret (v : Except Zig.ErrName (BitVec 8))

def twoPaths (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 8) : Zig.MemM (Except Zig.ErrName (BitVec 8)) := do
  let e ← ((do
    let _i3 ← Zig.loadDiscardBytes 4 2 p0
    match ← Zig.finiteTryPayloadPtr (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0 with
    | .error _ => (do
      let i5 ← Zig.finiteErrCodeAt (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0
      let i6 ← pure ((.error i5) : Except Zig.ErrName (BitVec 8))
      pure (.ret i6))
    | .ok v4 => (do
      let _i8 ← Zig.loadDiscardBytes 4 2 p1
      match ← Zig.finiteTryPayloadPtr (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p1 with
      | .error _ => (do
        let i10 ← Zig.finiteErrCodeAt (⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p1
        let i11 ← pure ((.error i10) : Except Zig.ErrName (BitVec 8))
        pure (.ret i11))
      | .ok v9 => (do
        let _i13 ← Zig.store (α := BitVec 8) 1 v4 p2
        let i14 ← Zig.load (BitVec 8) 1 v9
        let i15 ← pure ((.ok i14) : Except Zig.ErrName (BitVec 8))
        pure (.ret i15)))) : Zig.MM twoPathsLocals twoPathsExit).run' (default : twoPathsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] twoPaths

end TryAliases