-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","rdrnd","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace AsmEnv

def airIsaFx_2096841937_block : Zig.Isa.X86.StrBlock where
  op := .movs
  w := .w8
  params := [1]
  outputs := [7, 6, 1]

theorem airIsaFx_2096841937_wf : airIsaFx_2096841937_block.check = true := by decide

def airIsaFx_2096841937 (i0 : BitVec 64) (r0 : Array Zig.Byte) : BitVec 64 × BitVec 64 × BitVec 64 × Array Zig.Byte :=
  ((airIsaFx_2096841937_block.out [i0.setWidth 64] 0).setWidth 64, (airIsaFx_2096841937_block.out [i0.setWidth 64] 1).setWidth 64, (airIsaFx_2096841937_block.out [i0.setWidth 64] 2).setWidth 64, airIsaFx_2096841937_block.written [i0.setWidth 64] r0)

attribute [zig_unfold] airIsaFx_2096841937_block airIsaFx_2096841937

def airIsaFx_2696465393_block : Zig.Isa.X86.StrBlock where
  op := .stos
  w := .w8
  params := [0, 1]
  outputs := [7, 1]

theorem airIsaFx_2696465393_wf : airIsaFx_2696465393_block.check = true := by decide

def airIsaFx_2696465393 (i0 : BitVec 8) (i1 : BitVec 64) : BitVec 64 × BitVec 64 × Array Zig.Byte :=
  ((airIsaFx_2696465393_block.out [i0.setWidth 64, i1.setWidth 64] 0).setWidth 64, (airIsaFx_2696465393_block.out [i0.setWidth 64, i1.setWidth 64] 1).setWidth 64, airIsaFx_2696465393_block.written [i0.setWidth 64, i1.setWidth 64] #[])

attribute [zig_unfold] airIsaFx_2696465393_block airIsaFx_2696465393

def airIsa_1506351414_block : Zig.Isa.X86.Block where
  instrs := [.bin .mov .w64 (.loc (.mem 1)) (.vreg 0)]
  inputs := [(.mem 1, .w64)]
  outputs := [(.vreg 0, .w64)]
  early := []
  clobbers := []

theorem airIsa_1506351414_wf : airIsa_1506351414_block.check = none := by decide

def airIsa_1506351414 (i0 : BitVec 64) : BitVec 64 :=
  (airIsa_1506351414_block.out [i0.setWidth 128] 0).setWidth 64

attribute [zig_unfold] airIsa_1506351414_block airIsa_1506351414

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

structure copyLocals where
  d : Zig.Ptr
  s : Zig.Ptr
  c : BitVec 64
  deriving Inhabited

inductive copyExit where
  | ret

def copy (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with d := p0 })
    let _i6 ← modify (fun s => { s with s := p1 })
    let _i8 ← modify (fun s => { s with c := p2 })
    let a9o0 ← pure ((← get).d)
    let a9o1 ← pure ((← get).s)
    let a9o2 ← pure ((← get).c)
    let _i9 ← Zig.Asm.guard [(a9o0, (a9o2).toNat), (a9o1, (a9o2).toNat)]
    let a9r0 ← Zig.callM (Zig.Asm.readRegion a9o1 ((a9o2).toNat))
    let a9 := airIsaFx_2096841937 a9o2 a9r0
    let _i9 ← Zig.callM (Zig.Asm.writeRegion a9o0 ((a9o2).toNat) a9.2.2.2)
    let _i9 ← modify (fun s => { s with d := (Zig.Asm.movePtr a9o0 a9.1) })
    let _i9 ← modify (fun s => { s with s := (Zig.Asm.movePtr a9o1 a9.2.1) })
    let _i9 ← modify (fun s => { s with c := a9.2.2.1 })
    pure .ret) : Zig.MM copyLocals copyExit).run' (default : copyLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] copy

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

structure fillLocals where
  d : Zig.Ptr
  c : BitVec 64
  deriving Inhabited

inductive fillExit where
  | ret

def fill (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 8) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with d := p0 })
    let _i6 ← modify (fun s => { s with c := p1 })
    let a7o0 ← pure ((← get).d)
    let a7o1 ← pure ((← get).c)
    let a7 := airIsaFx_2696465393 p2 a7o1
    let _i7 ← Zig.callM (Zig.Asm.writeRegion a7o0 ((a7o1).toNat) a7.2.2)
    let _i7 ← modify (fun s => { s with d := (Zig.Asm.movePtr a7o0 a7.1) })
    let _i7 ← modify (fun s => { s with c := a7.2.1 })
    pure .ret) : Zig.MM fillLocals fillExit).run' (default : fillLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] fill

structure loadmLocals where
  deriving Inhabited

inductive loadmExit where
  | ret (v : BitVec 64)

def loadm (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 64) 8 p0
    let i2 ← pure (airIsa_1506351414 i1)
    pure (.ret i2)) : Zig.MM loadmLocals loadmExit).run' (default : loadmLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] loadm

structure rand64Locals where
  v : BitVec 64
  f : BitVec 8
  deriving Inhabited

inductive rand64Exit where
  | ret (v : BitVec 64)

def rand64 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with v := (0#64) })
    let _i4 ← modify (fun s => { s with f := (0#8) })
    let a5 ← Zig.callM (Zig.Asm.envWord 64 >>= fun e0 => Zig.Asm.envWord 8 >>= fun e1 => pure (e0, e1))
    let _i5 ← modify (fun s => { s with v := a5.1 })
    let _i5 ← modify (fun s => { s with f := a5.2 })
    let i6 ← pure ((← get).f)
    let _i7 ← Zig.store (α := BitVec 8) 1 p0 i6
    let i8 ← pure ((← get).v)
    pure (.ret i8)) : Zig.MM rand64Locals rand64Exit).run' (default : rand64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] rand64

structure randomLocals where
  deriving Inhabited

inductive randomExit where
  | ret (v : BitVec 64)

def random  : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i0 ← Zig.callM (Zig.Asm.envWord 64 >>= fun e0 => pure (e0))
    pure (.ret i0)) : Zig.MM randomLocals randomExit).run' (default : randomLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] random

end AsmEnv