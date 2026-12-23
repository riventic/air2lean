-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"lime1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["bulk_memory_opt","call_indirect_overlong","extended_const","multivalue","mutable_globals","nontrapping_fptoint","sign_ext"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":32,"schema":12,"target_triple":"wasm32-wasi.0.1...0.2.2-musl","zig_version":"0.15.2"}}
import ZigLean


namespace PointerWidth.VectorsRuntime.V0_15_2.Wasi

open scoped Zig.Wasm32

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure boolAtLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive boolAtExit where
  | ret (v : BitVec 8)
  | br6

def boolAt (p0 : BitVec 32) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).v
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Vec (Bool) 8) 1 i2 ((⟨#v[false, false, false, false, false, false, false, false]⟩) : Zig.Vec (Bool) 8)
    let i4 ← pure i1
    let i5 ← pure (Zig.lt false p0 (8 : BitVec 32))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site boolAtLocals 9 .outOfBounds))) : Zig.MM boolAtLocals boolAtExit) with
    | .br6 => (do
      let _i11 ← Zig.storeLaneAt (α := Bool) 8 1 1 i4 p0 true
      let i12 ← pure (i1)
      let i13 ← Zig.callM (Zig.load (BitVec 8) 1 (i12.elemOf 1 (0 : BitVec 32)))
      pure (.ret i13))
    | e => pure e) : Zig.MM boolAtLocals boolAtExit).run' { (default : boolAtLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] boolAt

structure u9AtLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u9AtExit where
  | ret (v : BitVec 32)
  | br7

def u9At (p0 : BitVec 32) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).v
    let i3 ← pure i2
    let _i4 ← Zig.store (α := Zig.Vec (BitVec 9) 3) 4 i3 ((⟨#v[(257 : BitVec 9), (257 : BitVec 9), (257 : BitVec 9)]⟩) : Zig.Vec (BitVec 9) 3)
    let i5 ← pure i2
    let i6 ← pure (Zig.lt false p0 (3 : BitVec 32))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site u9AtLocals 10 .outOfBounds))) : Zig.MM u9AtLocals u9AtExit) with
    | .br7 => (do
      let i12 ← pure (Zig.trunc 9 p1)
      let _i13 ← Zig.storeLaneAt (α := BitVec 9) 3 4 4 i5 p0 i12
      let i14 ← pure (i2)
      let i15 ← Zig.callM (Zig.load (BitVec 8) 1 (i14.elemOf 1 (0 : BitVec 32)))
      let i16 ← Zig.intCast false false 32 i15 (safe := false)
      let i17 ← Zig.callM (Zig.load (BitVec 8) 1 (i14.elemOf 1 (1 : BitVec 32)))
      let i18 ← Zig.intCast false false 32 i17 (safe := false)
      let i19 ← pure (Zig.shl i18 (8 : BitVec 5))
      let i20 ← pure (i16 ||| i19)
      let i21 ← Zig.callM (Zig.load (BitVec 8) 1 (i14.elemOf 1 (2 : BitVec 32)))
      let i22 ← Zig.intCast false false 32 i21 (safe := false)
      let i23 ← pure (Zig.shl i22 (16 : BitVec 5))
      let i24 ← pure (i20 ||| i23)
      pure (.ret i24))
    | e => pure e) : Zig.MM u9AtLocals u9AtExit).run' { (default : u9AtLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u9At

end PointerWidth.VectorsRuntime.V0_15_2.Wasi