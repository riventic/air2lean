import Air2Lean.AsmFeatures
import Air2Lean.AsmContract
import ZigLean.Isa.Syntax

/-!
# Inline asm as instructions of a model: what every architecture shares (A02)

The parts of the decoder that do not depend on the architecture (`Air2Lean/AsmIsa.lean` states the
rule): operand locations from constraints, and how an operand is spelt and rendered. The checked
block is `Air2Lean/AsmIsaBlock.lean`. An architecture supplies its part as an `AsmIsaModel`:
`Air2Lean/AsmIsa.lean` for x86_64 and `Air2Lean/AsmIsaA64.lean` for aarch64.
-/

namespace Air2Lean

open Zig.Isa

inductive AsmIsaError where
  /-- The template is outside the ISA model. -/
  | uncovered (why : String)
  /-- The model runs the block, and the declared operands or clobbers do not match it. -/
  | violation (why : String)
  deriving Repr

def AsmIsaError.message : AsmIsaError → String
  | .uncovered why => s!"not covered by the instruction model (ZigLean/Isa): {why}"
  | .violation why => s!"the declared operands do not match the instructions: {why}"

def isaWidth? : Nat → Option Width
  | 8 => some .w8
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | 128 => some .w128
  | _ => none

/-- How the template spells an operand. The backends print and parse them differently: the
self-hosted x86_64 backend prints `%[x]` of an operand pinned to `{rdi}` as `%rdi` whatever its
type's width, where LLVM prints the register at the type's width. -/
inductive AsmIsaKind where
  /-- `%[x]` of an operand with an `r` constraint (the compiler allocates the register). -/
  | reg
  /-- `%[x]` of an operand with a vector-class constraint. -/
  | vec
  /-- `%[x]` of an operand pinned to a register (`{rcx}`). -/
  | pin
  /-- A named register that is a declared operand's register (`%%ecx` with a `{ecx}` operand). -/
  | lit
  /-- A named register that is a clobber, no operand's: the compiler must keep every operand out
  of it, a separate allocation rule from the pinned operands'. -/
  | clob
  /-- `%[x]` of a memory operand. -/
  | mem
  /-- `$n`, `#n`. -/
  | imm
  /-- aarch64: `xzr`, `wzr`. -/
  | zero
  /-- aarch64: a shift or an extension of the operand before it, or a condition. -/
  | modifier
  /-- aarch64: a system register of `mrs`, or the option of `isb`. -/
  | sys
  deriving DecidableEq, Repr

def AsmIsaKind.letter : AsmIsaKind → String
  | .reg => "r"
  | .vec => "v"
  | .pin => "p"
  | .lit => "l"
  | .clob => "c"
  | .mem => "m"
  | .imm => "i"
  | .zero => "z"
  | .modifier => "x"
  | .sys => "s"

/-- The kind of the operand reference `%[x]` to an operand at location `l`. -/
def AsmIsaKind.ofLoc {R : Type} : Loc R → AsmIsaKind
  | .mem _ => .mem
  | .reg _ => .pin
  | .vreg _ => .reg
  | .vec _ => .vec

/-- What the decoder needs of an architecture's instructions `I` and registers `R`: their syntax.
What they do and their footprint is the architecture's `InstrSet` (`AsmIsaArch.instrSet`,
`Air2Lean/AsmIsaBlock.lean`), which is no field here, so that a question about the syntax does not
rest on it. Everything else about a block is stated once (`asmIsaRegsBlock`, `asmIsaRenderBlock`,
`Emit.lean`'s `emitAsmDef`, `checkAsmIsaBackend`). -/
structure AsmIsaModel (I R : Type) where
  [decEq : DecidableEq R]
  /-- The Lean namespace of the model: it has `Block`, `Instr` and `Fault`. -/
  leanNamespace : String
  /-- Does an accepted block need an entry of the reviewed allowlist (`Air2Lean/AsmAllowlist.lean`)?
  If not, the decoder and the checks alone accept it (`asmIsaEntry?`). -/
  reviewed : Bool
  /-- The register of a pin's name for an operand of a width, and of a clobber's name. -/
  pin? : String → Width → Option R
  clobber? : String → Option R
  /-- The constraint letter of the vector registers, and whether a register is one. -/
  vecClass : String
  isVec : R → Bool
  regName : R → String
  /-- A template that the statement scanner would read differently from the assembler, or a
  statement whose mnemonic the model does not have, with the reason. -/
  covers : String → List AsmStmt → Except AsmIsaError Unit
  /-- One statement as an instruction, from the operands' names, locations and widths. -/
  decode : Array String → Array (Loc R) → Array Width → AsmStmt → Except AsmIsaError I
  /-- The operand size of an instruction. -/
  width : I → Width
  /-- How an operand of a decoded statement is spelt, from the operands' names and locations. -/
  kind : Array String → Array (Loc R) → String → Except String AsmIsaKind
  /-- Lean terms: a register (an argument of `Loc.reg`) and an instruction. -/
  renderReg : R → String
  renderInstr : I → String

/-- The location of each operand (AIR order: outputs, then inputs). `widths?` are the operands'
widths (`AsmIsaModel.pin?`); without them, a pin is a register of any width it can have. -/
def asmIsaLocsOf {I R : Type} (m : AsmIsaModel I R) (outputs inputs : Array AsmOperand)
    (widths? : Option (Array Width)) : Except AsmIsaError (Array (Loc R)) := do
  let reg (k : Nat) : AsmRegBody → Except AsmIsaError (Loc R)
    | .general => pure (.vreg k)
    | .vec letter =>
      if letter == m.vecClass then pure (.vec k)
      else throw (.uncovered s!"the register class '{letter}' is not the target's vector class \
        '{m.vecClass}'")
    | .pin name =>
      match widths?.map fun widths => widths[k]?.getD .w64 with
      | some w => match m.pin? name w with
        | some r => pure (.reg r)
        | none => throw (.uncovered s!"the pinned register '{name}' is not a register for a \
            {w.bits}-bit operand")
      | none => match m.pin? name .w32 <|> m.pin? name .w128 with
        | some r => pure (.reg r)
        | none => throw (.uncovered s!"the pinned register '{name}' is not a register of the model")
  let mut locs : Array (Loc R) := #[]
  for (o, k) in outputs.zipIdx do
    let some po := parseAsmOutput o.constraint
      | throw (.uncovered s!"output constraint '{o.constraint}'")
    let loc ← match po.reg with
      | some body => reg k body
      | none => pure (Loc.mem k)
    locs := locs.push loc
  for (i, j) in inputs.zipIdx do
    let k := outputs.size + j
    let loc ← match i.constraint.toNat? with
      | some d =>
        match if d < outputs.size then locs[d]? else none with
        | some l => pure l
        | none => throw (.uncovered s!"input constraint '{i.constraint}' ties to no output")
      | none =>
        if i.constraint == "m" then pure (Loc.mem k) else
        match asmRegBody? i.constraint with
        | some body => reg k body
        | none => throw (.uncovered s!"input constraint '{i.constraint}'")
    locs := locs.push loc
  return locs

/-- An operand in a vector register has 128 bits, and no other operand has: no instruction of the
models reads or writes a vector register at another width. -/
def asmIsaFileWidths {I R : Type} (m : AsmIsaModel I R) (operands : Array AsmOperand)
    (locs : Array (Loc R)) (widths : Array Width) : Except AsmIsaError Unit := do
  for ((l, w), k) in (locs.zip widths).zipIdx do
    let vector := match l with
      | .vec _ => true
      | .reg r => m.isVec r
      | .vreg _ | .mem _ => false
    let name := (operands[k]?.map (·.name)).getD s!"{k}"
    if vector && w != .w128 then
      throw (.uncovered s!"operand '{name}' is {w.bits} bits wide in a vector register (only \
        128-bit vector operands are modelled)")
    if !vector && w == .w128 then
      throw (.uncovered s!"operand '{name}' is 128 bits wide outside a vector register")

/-- A decimal or `0x` integer, with an optional sign. -/
def asmIsaInt? (s : String) : Option Int :=
  let (neg, digits) := match s.toList with
    | '-' :: rest => (true, rest)
    | cs => (false, cs)
  let value? : Option Nat := match digits with
    | '0' :: 'x' :: hex =>
      if hex.isEmpty then none else
      hex.foldlM (init := 0) fun acc c =>
        if c.isDigit then some (acc * 16 + (c.toNat - '0'.toNat))
        else if 'a' ≤ c && c ≤ 'f' then some (acc * 16 + (c.toNat - 'a'.toNat + 10))
        else if 'A' ≤ c && c ≤ 'F' then some (acc * 16 + (c.toNat - 'A'.toNat + 10))
        else none
    | ds => if ds.isEmpty || !ds.all Char.isDigit then none else (String.ofList ds).toNat?
  value?.map fun n => if neg then -(n : Int) else n

/-! ## Rendering (the generated `airIsa_<hash>_block`) -/

def asmIsaRenderWidth : Width → String
  | .w8 => ".w8"
  | .w16 => ".w16"
  | .w32 => ".w32"
  | .w64 => ".w64"
  | .w128 => ".w128"

def asmIsaRenderLoc {R : Type} (renderReg : R → String) : Loc R → String
  | .reg r => s!"(.reg {renderReg r})"
  | .vreg k => s!"(.vreg {k})"
  | .vec k => s!"(.vec {k})"
  | .mem k => s!"(.mem {k})"

end Air2Lean
