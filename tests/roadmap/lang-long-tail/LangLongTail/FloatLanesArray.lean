-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"generic","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["enable_select_opt","ete","fp_armv8","fuse_adrp_add","fuse_aes","neon","trbe","use_postra_scheduler"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-linux.5.10...7.2-gnu.2.31","zig_version":"0.17.1"}}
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
  let s1 ← Zig.allocStack 48 8
  let e ← ((do
    let i1 ← pure (← get).v
    let i2 ← pure i1
    let _i3 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.store (α := Zig.F80) 8 i2 (Zig.Float.ofBits (302226843217638866288640 : BitVec 80) : Zig.F80))
    let i4 ← pure i1
    let _i5 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.store (α := Zig.F80) 8 (i4.add 16) (Zig.Float.ofBits (302242984118703362146304 : BitVec 80) : Zig.F80))
    let i6 ← pure i1
    let _i7 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.store (α := Zig.F80) 8 (i6.add 32) (Zig.Float.ofBits (302247595804721789534208 : BitVec 80) : Zig.F80))
    let i8 ← pure i1
    let _i9 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.store (α := Zig.F80) 8 (i8.add 16) p0)
    let i10 ← pure i1
    let i11 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.load (Zig.F80) 8 i10)
    let i12 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.load (Zig.F80) 8 (i8.add 16))
    let i13 ← Zig.Float.softF80Chk [i11, i12] (pure (Zig.Float.add i11 i12))
    let i14 ← pure i1
    let i15 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.load (Zig.F80) 8 (i14.add 32))
    let i16 ← Zig.Float.softF80Chk [i13, i15] (pure (Zig.Float.add i13 i15))
    pure (.ret i16)) : Zig.MM middleLocals middleExit).run' { (default : middleLocals) with v := s1 }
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
    let i3 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.load (Zig.F80) 8 i1)
    let i4 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.load (Zig.F80) 8 (i2.add 16))
    let _i5 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.store (α := Zig.F80) 8 i1 i4)
    let _i6 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .little .f80 (some 8); Zig.store (α := Zig.F80) 8 (i2.add 16) i3)
    pure .ret) : Zig.MM swapLocals swapExit).run' (default : swapLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] swap

end FloatLanes