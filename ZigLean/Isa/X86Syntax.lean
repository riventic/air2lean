import ZigLean.Isa.Syntax

/-!
# x86_64 instructions for inline asm: the syntax (A02)

The registers and instructions that the x86_64 model has, as the decoder (`Air2Lean/AsmIsa.lean`)
reads them. What they do, their footprint and which forms the footprint check admits
(`Instr.encodable`, which also excludes undefined results) are `ZigLean/Isa/X86.lean` and
`ZigLean/Isa/X86String.lean`. `ZigLean/Isa/Syntax.lean` says why the two are apart.
-/

namespace Zig.Isa.X86

/-- A register that a block can name. -/
inductive Reg where
  /-- The general registers by number: 0 = `rax`, 1 = `rcx`, 2 = `rdx`, 3 = `rbx`, 4 = `rsp`, … -/
  | gpr (n : Fin 16)
  /-- `xmm0` to `xmm15`: the low 128 bits of the vector registers. -/
  | xmm (n : Fin 16)
  deriving DecidableEq, Repr

/-- Can a general-register instruction have the operand: a general register or memory? -/
def isGeneral : Loc Reg → Bool
  | .reg (.gpr _) | .vreg _ | .mem _ => true
  | .reg (.xmm _) | .vec _ => false

/-- Is the operand a vector register? -/
def isVector : Loc Reg → Bool
  | .reg (.xmm _) | .vec _ => true
  | _ => false

/-- A source operand: a location or an immediate (already sign-extended to 64 bits). -/
inductive Src where
  | loc (l : Loc Reg)
  | imm (v : BitVec 64)
  deriving DecidableEq, Repr

inductive BinOp where
  | mov | add | sub | and | or | xor
  deriving DecidableEq, Repr

inductive UnOp where
  | inc | dec | neg | not | bswap
  deriving DecidableEq, Repr

inductive CntOp where
  | lzcnt | tzcnt | popcnt | bsr | bsf
  deriving DecidableEq, Repr

/-- The operations on 128-bit vector registers. -/
inductive VecOp where
  | paddd
  /-- `palignr`, with its immediate: the number of bytes. -/
  | palignr (n : BitVec 8)
  | sha256msg1 | sha256msg2
  /-- `sha256rnds2`, which also reads `xmm0`. -/
  | sha256rnds2
  deriving DecidableEq, Repr

/-- Does the operation have a VEX form (`vpaddd`)? The SHA-256 instructions have none. -/
def VecOp.hasVex : VecOp → Bool
  | .paddd | .palignr _ => true
  | .sha256msg1 | .sha256msg2 | .sha256rnds2 => false

/-- The modelled instructions, in AT&T operand order (source, then destination). -/
inductive Instr where
  /-- `mov`, `add`, `sub`, `and`, `or`, `xor`. -/
  | bin (op : BinOp) (w : Width) (src : Src) (dst : Loc Reg)
  /-- `inc`, `dec`, `neg`, `not`, `bswap`. -/
  | un (op : UnOp) (w : Width) (dst : Loc Reg)
  /-- `lzcnt`, `tzcnt`, `popcnt`, `bsr`, `bsf`. -/
  | cnt (op : CntOp) (w : Width) (src dst : Loc Reg)
  | xchg (w : Width) (a b : Loc Reg)
  /-- Unsigned divide of `rdx:rax` (8-bit: of `ax`) by the operand. -/
  | div (w : Width) (src : Loc Reg)
  /-- A vector instruction. The legacy SSE form (`vex` false) has two operands: `src1` is `dst`. The VEX form
  has three. -/
  | vec (op : VecOp) (vex : Bool) (src2 src1 dst : Loc Reg)
  deriving DecidableEq, Repr

/-- The string instructions (with the `rep` prefix). -/
inductive StrOp where
  | stos | movs
  deriving DecidableEq, Repr

end Zig.Isa.X86
