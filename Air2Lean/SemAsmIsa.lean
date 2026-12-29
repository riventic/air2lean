import Air2Lean.AsmBackends
import Air2Lean.SemAsm

/-!
# The function of an assembly block: the block that the translator decodes

`AsmRun.isa` answers for `Program.asm`. It decodes and checks the template with the translator's own
`asmIsaBlock` (operand order, clobbers, undefined reads) and `checkAsmIsaBackend`, and runs the block with the
functions of `ZigLean/Isa` by which the emitted `airIsa_<hash>` is defined (`Emit.lean`'s `emitAsmDef`). A block that
the translator refuses is stuck.

`Air2Lean/Sem.lean` must not import this file: every certificate would rest on both architectures' instruction
models (premise ASM-07).
-/

namespace Air2Lean

/-- The outputs, or the fault, of a decoded block at its parameters, and the bytes that a string block
stores. -/
def IsaBlock.run : IsaBlock → List (BitVec 128) → List (Array Zig.Byte) → Zig.Result AsmResult
  | .regs a b, vals, _ =>
    have := a.instrSet
    have := a.model.decEq
    Zig.Asm.isaFault (b.fault vals) { outs := (List.range b.outputs.length).map (b.out vals) }
  | .str b, vals, bytes =>
    let vals := vals.map (·.setWidth 64)
    pure { outs := (List.range b.outputs.length).map fun k => (b.out vals k).setWidth 128
           written := [b.written vals (bytes.headD #[])] }

/-- The function of every block that the translator accepts. -/
def AsmRun.isa : AsmRun := fun s vals bytes =>
  match asmIsaBlock s.dialect.arch s.source s.outputs s.inputs s.outBits s.inBits s.clobbers s.regions with
  | .ok b => match checkAsmIsaBackend (some s.dialect) s.source s.outputs s.inputs b with
    | .ok _ => b.run vals bytes
    | .error _ => ExceptT.mk Option.none
  | .error _ => ExceptT.mk Option.none

end Air2Lean
