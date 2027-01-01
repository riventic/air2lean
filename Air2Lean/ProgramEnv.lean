import Air2Lean.Device
import Air2Lean.Memory
import Air2Lean.SemAsm
import ZigLean.Mem.Device
import ZigLean.Os.Env

/-!
# What a program is given besides its functions

The generated code of a program is a term over its environment: the functions of its assembly blocks
(`airIsa_<hash>`), its declared device (`air2lean_device`, `--device-contract`) and the operating system's answers
(`[Zig.Os.HasEnv]`). `ProgramEnv` is the same data beside the functions of a `Program`, and the interpreter reads it
there (`Air2Lean/Sem.lean`): its steps are ZigLean's operations over any environment. What a program is not given
(`none`) has no meaning: the step is stuck, and the coverage says why (`Sem.unsupported`).
-/

namespace Air2Lean

/-- The environment of a program. -/
structure ProgramEnv where
  /-- What each assembly block computes (`Air2Lean/SemAsm.lean`); without an answer a block is stuck. -/
  asm : AsmRun := .none
  /-- The declared device (`--device-contract`, premise DEV-01): the meaning of a `volatile` access and of a
  declared `asm volatile`. -/
  device : Option DeviceContract := none
  /-- The answers of the operating system, for the rows that read them (`OsFn.env`). -/
  os : Option Zig.Os.Env := none

def RegAccess.toZig : RegAccess → Zig.RegAccess
  | .read => .read
  | .write => .write
  | .readWrite => .readWrite

/-- The device of the contract `c`: the value of the generated `air2lean_device` (`DeviceContract.emitDef`). -/
def DeviceContract.toDevice (c : DeviceContract) : Zig.Device where
  name := c.device
  regs := c.registers.toList.map fun r => { name := r.name, addr := r.address, bits := r.bits, access := r.access.toZig }
  asms := c.asms.toList.map (·.template)

/-- The device contract declares the asm op: a device event (`Zig.vasm`, L13), also where the
allowlist has the op as an environment read. -/
def Op.isDeclaredAsm (device : Option DeviceContract) (op : Op) : Bool :=
  match op with
  | .asm source _ clobbers outputs inputs =>
    (device.bind (·.asm? source (asmConstraints outputs inputs) clobbers.toList)).isSome
  | _ => false  -- keep: only `asm` can be declared

/-- Is the op one event of the declared device (`CheckCtx.checkAsmEffect`)? It is a declared `volatile` block that
writes no memory, with at most one output, its result, and no block of the allowlist but an environment read. -/
def Op.isAsmEvent (device : Option DeviceContract) (arch : String) (op : Op) : Bool :=
  match op with
  | .asm _ isVolatile clobbers outputs _ =>
    op.isDeclaredAsm device && isVolatile && !clobbers.contains "memory" && !op.isSpinHint &&
      (op.isDeviceAsm arch || op.isEnvReadAsm arch) && outputs.size ≤ 1 && outputs.all (·.ref.isNone)
  | _ => false  -- keep: only `asm` can be declared

end Air2Lean
