-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"generic","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["enable_select_opt","ete","fp_armv8","fuse_adrp_add","fuse_aes","neon","trbe","use_postra_scheduler"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-linux.5.10...7.2-gnu.2.31","zig_version":"0.17.1"}}
import ZigLean


namespace Env

def airIsa_2800103002_block : Zig.Isa.A64.Block where
  instrs := [{ op := .hint, sz := .x, dst := none, srcs := [] }]
  inputs := []
  outputs := []
  early := []
  clobbers := []

theorem airIsa_2800103002_wf : airIsa_2800103002_block.check = none := by decide

def airIsa_2800103002 : Unit :=
  ()

attribute [zig_unfold] airIsa_2800103002_block airIsa_2800103002

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

structure ticksLocals where
  deriving Inhabited

inductive ticksExit where
  | ret (v : BitVec 64)

def ticks  : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i0 ← Zig.callM (Zig.Asm.envWord 64 >>= fun e0 => pure (e0))
    pure (.ret i0)) : Zig.MM ticksLocals ticksExit).run' (default : ticksLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] ticks

structure elapsedLocals where
  deriving Inhabited

inductive elapsedExit where
  | ret (v : BitVec 64)

def elapsed  : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i0 ← Zig.callM (ticks )
    let i1 ← Zig.callM (ticks )
    let i2 ← pure (Zig.subWrap i1 i0)
    pure (.ret i2)) : Zig.MM elapsedLocals elapsedExit).run' (default : elapsedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] elapsed

structure isaFeaturesLocals where
  deriving Inhabited

inductive isaFeaturesExit where
  | ret (v : BitVec 64)

def isaFeatures  : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i0 ← Zig.callM (Zig.Asm.envWord 64 >>= fun e0 => pure (e0))
    pure (.ret i0)) : Zig.MM isaFeaturesLocals isaFeaturesExit).run' (default : isaFeaturesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] isaFeatures

structure pauseThenLocals where
  deriving Inhabited

inductive pauseThenExit where
  | ret (v : BitVec 64)

def pauseThen (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i1 ← pure (airIsa_2800103002)
    pure (.ret p0)) : Zig.M pauseThenLocals pauseThenExit).run' (default : pauseThenLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] pauseThen

structure threadPointerLocals where
  deriving Inhabited

inductive threadPointerExit where
  | ret (v : BitVec 64)

def threadPointer  : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i0 ← Zig.callM (Zig.Asm.envWord 64 >>= fun e0 => pure (e0))
    pure (.ret i0)) : Zig.MM threadPointerLocals threadPointerExit).run' (default : threadPointerLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] threadPointer

end Env