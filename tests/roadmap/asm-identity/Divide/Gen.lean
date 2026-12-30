-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-gnu.2.31","zig_version":"0.17.1"}}
import ZigLean


namespace Divide

def airIsa_1427710073_block : Zig.Isa.X86.Block where
  instrs := [.bin .xor .w32 (.loc (.reg (.gpr 2))) (.reg (.gpr 2)), .div .w32 (.vreg 3)]
  inputs := [(.reg (.gpr 0), .w32), (.vreg 3, .w32)]
  outputs := [(.reg (.gpr 0), .w32), (.reg (.gpr 2), .w32)]
  early := [.reg (.gpr 2)]
  clobbers := []

theorem airIsa_1427710073_wf : airIsa_1427710073_block.check = none := by decide

def airIsa_1427710073 (i0 : BitVec 32) (i1 : BitVec 32) : BitVec 32 × BitVec 32 :=
  ((airIsa_1427710073_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32, (airIsa_1427710073_block.out [i0.setWidth 128, i1.setWidth 128] 1).setWidth 32)

def airIsa_1427710073_fault (i0 : BitVec 32) (i1 : BitVec 32) : Option Zig.Isa.X86.Fault :=
  airIsa_1427710073_block.fault [i0.setWidth 128, i1.setWidth 128]

attribute [zig_unfold] airIsa_1427710073_block airIsa_1427710073 airIsa_1427710073_fault

def airIsa_259238973_block : Zig.Isa.X86.Block where
  instrs := [.bin .xor .w32 (.loc (.reg (.gpr 2))) (.reg (.gpr 2)), .div .w32 (.reg (.gpr 0))]
  inputs := [(.reg (.gpr 0), .w32), (.vreg 3, .w32)]
  outputs := [(.reg (.gpr 0), .w32), (.reg (.gpr 2), .w32)]
  early := [.reg (.gpr 2)]
  clobbers := []

theorem airIsa_259238973_wf : airIsa_259238973_block.check = none := by decide

def airIsa_259238973 (i0 : BitVec 32) (i1 : BitVec 32) : BitVec 32 × BitVec 32 :=
  ((airIsa_259238973_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32, (airIsa_259238973_block.out [i0.setWidth 128, i1.setWidth 128] 1).setWidth 32)

def airIsa_259238973_fault (i0 : BitVec 32) (i1 : BitVec 32) : Option Zig.Isa.X86.Fault :=
  airIsa_259238973_block.fault [i0.setWidth 128, i1.setWidth 128]

attribute [zig_unfold] airIsa_259238973_block airIsa_259238973 airIsa_259238973_fault

structure quotientLocals where
  rem : BitVec 32
  deriving Inhabited

inductive quotientExit where
  | ret (v : BitVec 32)

def quotient (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with rem := (0#32) })
    let a4 ← Zig.Asm.isaFault (airIsa_1427710073_fault p0 p1) (airIsa_1427710073 p0 p1)
    let i4 ← pure a4.1
    let _i4 ← modify (fun s => { s with rem := a4.2 })
    pure (.ret i4)) : Zig.M quotientLocals quotientExit).run' (default : quotientLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] quotient

structure quotientSelfLocals where
  rem : BitVec 32
  deriving Inhabited

inductive quotientSelfExit where
  | ret (v : BitVec 32)

def quotientSelf (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with rem := (0#32) })
    let a4 ← Zig.Asm.isaFault (airIsa_259238973_fault p0 p1) (airIsa_259238973 p0 p1)
    let i4 ← pure a4.1
    let _i4 ← modify (fun s => { s with rem := a4.2 })
    pure (.ret i4)) : Zig.M quotientSelfLocals quotientSelfExit).run' (default : quotientSelfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] quotientSelf

end Divide