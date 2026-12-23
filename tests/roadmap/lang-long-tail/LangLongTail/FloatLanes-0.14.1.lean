-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace FloatLanes

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure middleLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive middleExit where
  | ret (v : Zig.F80)

def middle (p0 : Zig.F80) : Zig.MemM (Zig.F80) := do
  let s1 ← Zig.allocStack 32 32
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← Zig.store (α := Zig.Vec (Zig.F80) 3) 32 i1 ((⟨#v[(Zig.Float.ofBits (302226843217638866288640 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302242984118703362146304 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302247595804721789534208 : BitVec 80) : Zig.F80)]⟩) : Zig.Vec (Zig.F80) 3)
    let i3 ← pure i1
    let _i4 ← Zig.storeLane (α := Zig.F80) 30 32 80 i3 p0
    let i5 ← Zig.load (Zig.Vec (Zig.F80) 3) 32 i1
    let i6 ← Zig.callR (Zig.vindex i5.lanes (0 : BitVec 64))
    let i7 ← Zig.loadLane (Zig.F80) 30 32 80 i3
    let i8 ← pure (Zig.Float.add i6 i7)
    let i9 ← Zig.load (Zig.Vec (Zig.F80) 3) 32 i1
    let i10 ← Zig.callR (Zig.vindex i9.lanes (2 : BitVec 64))
    let i11 ← pure (Zig.Float.add i8 i10)
    pure (.ret i11)) : Zig.MM middleLocals middleExit).run' { (default : middleLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] middle

structure swapLocals where
  deriving Inhabited

inductive swapExit where
  | ret

def swap (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← pure p0
    let i3 ← Zig.loadLane (Zig.F80) 20 32 0 i1
    let i4 ← Zig.loadLane (Zig.F80) 20 32 80 i2
    let _i5 ← Zig.storeLane (α := Zig.F80) 20 32 0 i1 i4
    let _i6 ← Zig.storeLane (α := Zig.F80) 20 32 80 i2 i3
    pure .ret) : Zig.MM swapLocals swapExit).run' (default : swapLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] swap

end FloatLanes