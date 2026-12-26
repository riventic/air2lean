/-!
# Instruction syntax for inline asm: what every architecture shares (A02)

The instruction models are in two layers, each a set of modules of its own:

* **Syntax** (this file, `ZigLean/Isa/X86Syntax.lean`, `ZigLean/Isa/A64Syntax.lean`): the operand
  sizes and locations, the register names, the instruction types, and which forms of an instruction
  the decoder accepts. It is what the translator needs to say whether a template is a block of the
  model (`Air2Lean/AsmIsa.lean`), and it says nothing about what an instruction does.
* **Semantics** (`ZigLean/Isa/Core.lean`, `X86.lean`, `X86String.lean`, `A64.lean`, `Placement.lean`,
  `X86Placement.lean`): the state, the steps and faults, the footprint (what an instruction reads and
  writes, `InstrSet`) and its check. That the CPU does this is premise ASM-07.

A syntax module imports no semantic one. So a theorem that only asks whether a function has an asm
block of the model (the memory analysis, `Air2Lean/Memory.lean`) does not rest on ASM-07, and every
theorem about a block does: the value, the fault and the footprint check of a block are defined over
the instance of `InstrSet`, which is semantic (`runtime_modules` in `assurance/premises.json`).
-/

namespace Zig.Isa

/-- An operand size: a general register's, or the 128 bits of a vector register. -/
inductive Width where
  | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq, Repr, Inhabited

@[reducible] def Width.bits : Width → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64
  | .w128 => 128

/-- Does a write of this size to a register define the whole register? (A narrower one keeps the
bits above it.) -/
def Width.whole : Width → Bool
  | .w8 | .w16 => false
  | .w32 | .w64 | .w128 => true

def Width.bytes (w : Width) : Nat := w.bits / 8

/-- A location of the machine state (`ZigLean/Isa/Core.lean`, module comment). It says which register
file an operand is in: the same mnemonic (`movq %[a], %[b]`) is another instruction on the vector
file. -/
inductive Loc (R : Type) where
  | reg (r : R)
  | vreg (k : Nat)
  | vec (k : Nat)
  | mem (k : Nat)
  deriving DecidableEq, Repr

variable {R : Type}

def Loc.isMem : Loc R → Bool
  | .mem _ => true
  | _ => false

def Loc.isReg : Loc R → Bool
  | .reg _ => true
  | _ => false

/-- No element twice. -/
def distinct [DecidableEq R] : List (Loc R) → Bool
  | [] => true
  | l :: rest => !rest.contains l && distinct rest

end Zig.Isa
