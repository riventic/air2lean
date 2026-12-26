-- air2lean-profile: {"admission":"unqualified-build-mode","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_x86_64","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace AsmEffects

def airIsaFx_2072205809_block : Zig.Isa.X86.Block where
  instrs := [.bin .add .w64 (.loc (.vreg 1)) (.vreg 0)]
  inputs := [(.vreg 1, .w64), (.vreg 0, .w64)]
  outputs := [(.vreg 0, .w64)]
  early := []
  clobbers := []

theorem airIsaFx_2072205809_wf : airIsaFx_2072205809_block.check = none := by decide

def airIsaFx_2072205809 (i0 : BitVec 64) (i1 : BitVec 64) : BitVec 64 :=
  (airIsaFx_2072205809_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 64

attribute [zig_unfold] airIsaFx_2072205809_block airIsaFx_2072205809

def airIsaFx_1655126372_block : Zig.Isa.X86.Block where
  instrs := []
  inputs := []
  outputs := []
  early := []
  clobbers := []

theorem airIsaFx_1655126372_wf : airIsaFx_1655126372_block.check = none := by decide

def airIsaFx_1655126372 : Unit :=
  ()

attribute [zig_unfold] airIsaFx_1655126372_block airIsaFx_1655126372

def airIsaFx_2360474586_block : Zig.Isa.X86.Block where
  instrs := [.un .inc .w32 (.mem 0)]
  inputs := [(.mem 0, .w32)]
  outputs := [(.mem 0, .w32)]
  early := []
  clobbers := []

theorem airIsaFx_2360474586_wf : airIsaFx_2360474586_block.check = none := by decide

def airIsaFx_2360474586 (i0 : BitVec 32) : BitVec 32 :=
  (airIsaFx_2360474586_block.out [i0.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsaFx_2360474586_block airIsaFx_2360474586

def airIsaFx_2840265087_block : Zig.Isa.X86.Block where
  instrs := [.un .inc .w32 (.mem 0)]
  inputs := [(.mem 0, .w32)]
  outputs := [(.mem 0, .w32)]
  early := []
  clobbers := []

theorem airIsaFx_2840265087_wf : airIsaFx_2840265087_block.check = none := by decide

def airIsaFx_2840265087 (i0 : BitVec 32) : BitVec 32 :=
  (airIsaFx_2840265087_block.out [i0.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsaFx_2840265087_block airIsaFx_2840265087

def airIsaFx_2229968081_block : Zig.Isa.X86.Block where
  instrs := [.bin .mov .w64 (.loc (.vreg 1)) (.mem 0)]
  inputs := [(.vreg 1, .w64)]
  outputs := [(.mem 0, .w64)]
  early := []
  clobbers := []

theorem airIsaFx_2229968081_wf : airIsaFx_2229968081_block.check = none := by decide

def airIsaFx_2229968081 (i0 : BitVec 64) : BitVec 64 :=
  (airIsaFx_2229968081_block.out [i0.setWidth 128] 0).setWidth 64

attribute [zig_unfold] airIsaFx_2229968081_block airIsaFx_2229968081

def airIsaFx_3102165980_block : Zig.Isa.X86.Block where
  instrs := [.bin .mov .w32 (.loc (.mem 0)) (.reg (.gpr 0)), .xchg .w32 (.reg (.gpr 0)) (.mem 1), .bin .mov .w32 (.loc (.reg (.gpr 0))) (.mem 0)]
  inputs := [(.mem 0, .w32), (.mem 1, .w32)]
  outputs := [(.mem 0, .w32), (.mem 1, .w32)]
  early := []
  clobbers := [(.gpr 0)]

theorem airIsaFx_3102165980_wf : airIsaFx_3102165980_block.check = none := by decide

def airIsaFx_3102165980 (i0 : BitVec 32) (i1 : BitVec 32) : BitVec 32 × BitVec 32 :=
  ((airIsaFx_3102165980_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32, (airIsaFx_3102165980_block.out [i0.setWidth 128, i1.setWidth 128] 1).setWidth 32)

attribute [zig_unfold] airIsaFx_3102165980_block airIsaFx_3102165980

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure addrLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive addrExit where
  | ret (v : BitVec 64)

def addr (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := p0 })
    let a4o0 ← pure ((← get).local2)
    let a4 := airIsaFx_2072205809 p1 a4o0
    let _i4 ← modify (fun s => { s with local2 := a4 })
    let i5 ← pure ((← get).local2)
    pure (.ret i5)) : Zig.M addrLocals addrExit).run' (default : addrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] addr

structure barrierLocals where
  deriving Inhabited

inductive barrierExit where
  | ret

def barrier  : Zig.Result (Unit) := do
  let e ← ((do
    let _i0 ← pure (airIsaFx_1655126372)
    pure .ret) : Zig.M barrierLocals barrierExit).run' (default : barrierLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] barrier

structure incLocalLocals where
  local1 : BitVec 32
  deriving Inhabited

inductive incLocalExit where
  | ret (v : BitVec 32)

def incLocal (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let a3o0 ← pure ((← get).local1)
    let a3 := airIsaFx_2360474586 a3o0
    let _i3 ← modify (fun s => { s with local1 := a3 })
    let i4 ← pure ((← get).local1)
    pure (.ret i4)) : Zig.M incLocalLocals incLocalExit).run' (default : incLocalLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] incLocal

structure incmLocals where
  deriving Inhabited

inductive incmExit where
  | ret

def incm (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let a1o0 ← Zig.load (BitVec 32) 4 p0
    let a1 := airIsaFx_2840265087 a1o0
    let _i1 ← Zig.store (α := BitVec 32) 4 p0 a1
    pure .ret) : Zig.MM incmLocals incmExit).run' (default : incmLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] incm

structure setmLocals where
  deriving Inhabited

inductive setmExit where
  | ret

def setm (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let a2 := airIsaFx_2229968081 p1
    let _i2 ← Zig.store (α := BitVec 64) 8 p0 a2
    pure .ret) : Zig.MM setmLocals setmExit).run' (default : setmLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] setm

structure swapmLocals where
  deriving Inhabited

inductive swapmExit where
  | ret

def swapm (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.Asm.guard [(p0, 4), (p1, 4)]
    let a2o0 ← Zig.load (BitVec 32) 4 p0
    let a2o1 ← Zig.load (BitVec 32) 4 p1
    let a2 := airIsaFx_3102165980 a2o0 a2o1
    let _i2 ← Zig.store (α := BitVec 32) 4 p0 a2.1
    let _i2 ← Zig.store (α := BitVec 32) 4 p1 a2.2
    pure .ret) : Zig.MM swapmLocals swapmExit).run' (default : swapmLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] swapm

end AsmEffects