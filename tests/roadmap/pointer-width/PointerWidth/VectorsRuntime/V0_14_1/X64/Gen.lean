-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace PointerWidth.VectorsRuntime.V0_14_1.X64

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure boolAtLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive boolAtExit where
  | ret (v : BitVec 8)
  | br5

def boolAt (p0 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← Zig.store (α := Vector (Zig.Vec (Bool) 8) 1) 1 i1 (#v[((⟨#v[false, false, false, false, false, false, false, false]⟩) : Zig.Vec (Bool) 8)] : Vector (Zig.Vec (Bool) 8) 1)
    let i3 ← pure i1
    let i4 ← pure (Zig.lt false p0 (8 : BitVec 64))
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site boolAtLocals 8 .outOfBounds))) : Zig.MM boolAtLocals boolAtExit) with
    | .br5 => (do
      let _i10 ← Zig.storeLaneAt (α := Bool) 8 1 1 i3 p0 true
      let i11 ← pure (i1)
      let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (i11.elem 1 (0 : BitVec 64)))
      pure (.ret i12))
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
  | br6

def u9At (p0 : BitVec 64) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← Zig.store (α := Vector (Zig.Vec (BitVec 9) 3) 1) 4 i2 (#v[((⟨#v[(257 : BitVec 9), (257 : BitVec 9), (257 : BitVec 9)]⟩) : Zig.Vec (BitVec 9) 3)] : Vector (Zig.Vec (BitVec 9) 3) 1)
    let i4 ← pure i2
    let i5 ← pure (Zig.lt false p0 (3 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site u9AtLocals 9 .outOfBounds))) : Zig.MM u9AtLocals u9AtExit) with
    | .br6 => (do
      let i11 ← pure (Zig.trunc 9 p1)
      let _i12 ← Zig.storeLaneAt (α := BitVec 9) 3 4 4 i4 p0 i11
      let i13 ← pure (i2)
      let i14 ← Zig.callM (Zig.load (BitVec 8) 1 (i13.elem 1 (0 : BitVec 64)))
      let i15 ← Zig.intCast false false 32 i14 (safe := false)
      let i16 ← Zig.callM (Zig.load (BitVec 8) 1 (i13.elem 1 (1 : BitVec 64)))
      let i17 ← Zig.intCast false false 32 i16 (safe := false)
      let i18 ← pure (Zig.shl i17 (8 : BitVec 5))
      let i19 ← pure (i15 ||| i18)
      let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (i13.elem 1 (2 : BitVec 64)))
      let i21 ← Zig.intCast false false 32 i20 (safe := false)
      let i22 ← pure (Zig.shl i21 (16 : BitVec 5))
      let i23 ← pure (i19 ||| i22)
      pure (.ret i23))
    | e => pure e) : Zig.MM u9AtLocals u9AtExit).run' { (default : u9AtLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u9At

end PointerWidth.VectorsRuntime.V0_14_1.X64