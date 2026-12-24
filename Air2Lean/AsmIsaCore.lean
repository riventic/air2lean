import Air2Lean.AsmFeatures
import Air2Lean.AsmContract
import ZigLean.Isa.Core

/-!
# Inline asm as instructions of a model: what every architecture shares (A02)

The parts of the decoder that do not depend on the architecture (`Air2Lean/AsmIsa.lean` states the
rule): operand locations from constraints, the checked block, its diagnostics and its rendering.
An architecture supplies its part as an `AsmIsaModel`: `Air2Lean/AsmIsa.lean` for x86_64 and
`Air2Lean/AsmIsaA64.lean` for aarch64.
-/

namespace Air2Lean

open Zig.Isa hiding Block Fault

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
  | _ => none

/-- How the template spells an operand. The backends print and parse them differently: the
self-hosted x86_64 backend prints `%[x]` of an operand pinned to `{rdi}` as `%rdi` whatever its
type's width, where LLVM prints the register at the type's width. -/
inductive AsmIsaKind where
  /-- `%[x]` of an operand with an `r` constraint (the compiler allocates the register). -/
  | reg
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

/-- What the translator needs of an architecture's instruction model: `I` are its instructions
and `R` its registers. Everything else about a block is stated once (`asmIsaRegsBlock`,
`asmIsaRenderBlock`, `Emit.lean`'s `emitAsmDef`, `checkAsmIsaBackend`). -/
structure AsmIsaModel (I R : Type) where
  [decEq : DecidableEq R]
  [instrSet : InstrSet I R]
  /-- The Lean namespace of the model: it has `Block`, `Instr` and `Fault`. -/
  leanNamespace : String
  /-- Does an accepted block need an entry of the reviewed allowlist (`Air2Lean/AsmAllowlist.lean`)?
  If not, the decoder and the checks alone accept it (`asmIsaEntry?`). -/
  reviewed : Bool
  /-- The register of a pin's name for an operand of a width, and of a clobber's name. -/
  pin? : String → Width → Option R
  clobber? : String → Option R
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

/-- The location of each operand (AIR order: outputs, then inputs), on an architecture whose
general register names are `gpr?`; `widths` are the operands' widths (`pin?`). -/
def asmIsaLocsOf {R : Type} (gpr? : String → Width → Option R) (outputs inputs : Array AsmOperand)
    (widths : Array Width) : Except AsmIsaError (Array (Loc R)) := do
  let pin (k : Nat) (name : String) : Except AsmIsaError (Loc R) :=
    match gpr? name (widths[k]?.getD .w64) with
    | some r => pure (.reg r)
    | none => throw (.uncovered s!"the pinned register '{name}' is not a general register for a \
        {(widths[k]?.getD .w64).bits}-bit operand")
  let mut locs : Array (Loc R) := #[]
  for (o, k) in outputs.zipIdx do
    let some po := parseAsmOutput o.constraint
      | throw (.uncovered s!"output constraint '{o.constraint}'")
    let loc ← if po.memory then pure (Loc.mem k) else
      match po.pin with
      | some name => pin k name
      | none => pure (.vreg k)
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
        | some (some name) => pin k name
        | some none => pure (.vreg k)
        | none => throw (.uncovered s!"input constraint '{i.constraint}'")
    locs := locs.push loc
  return locs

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

def asmIsaViolation {R : Type} (regName : R → String) (stmts : List AsmStmt) (v : Violation R) :
    String :=
  let asmIsaLocName : Loc R → String
    | .reg r => regName r
    | .vreg k => s!"operand {k} (a register)"
    | .mem k => s!"operand {k} (memory)"
  let at_ (i : Nat) : String := match stmts[i]? with
    | some s => s!"instruction {i} ('{s.mnemonic} {", ".intercalate s.operands}')"
    | none => s!"instruction {i}"
  match v with
  | .declaration => "an operand location is declared twice, or a clobbered register carries an \
      operand"
  | .noEncoding i => s!"{at_ i} has no encoding or an undefined result at this operand size or \
      operand kind"
  | .memWidth i l => s!"{at_ i} accesses {asmIsaLocName l} at another size than the operand's type"
  | .undefinedRead i l => s!"{at_ i} reads bits of {asmIsaLocName l} that no input and no earlier \
      instruction of the block defines (an unbound register, or the bits above a narrower input)"
  | .staleRead i l => s!"{at_ i} reads the input {asmIsaLocName l} after a write to an output \
      that the compiler may place in the same register (declare the output early-clobber, '=&')"
  | .staleAddress i l => s!"{at_ i} accesses {asmIsaLocName l} after a write to a register output \
      that the compiler may place in the register of its address (declare the output \
      early-clobber, '=&')"
  | .undeclaredWrite i l => s!"{at_ i} writes {asmIsaLocName l}, which is neither an output nor \
      a clobber of the block"
  | .outputUndefined k => s!"output {k} is not written by the block at the width of its type"

/-- The widths of the operands, from the bit widths of their types. -/
def asmIsaOperandWidths (operands : Array AsmOperand) (bits : Array Nat) :
    Except AsmIsaError (Array Width) := do
  let mut widths : Array Width := #[]
  for (o, bits) in operands.zip bits do
    let some w := isaWidth? bits
      | throw (.uncovered s!"operand '{o.name}' is {bits} bits wide, not 8, 16, 32 or 64")
    widths := widths.push w
  unless widths.size == operands.size do
    throw (.uncovered "an operand has no known width")
  return widths

/-- The checked block of the template's statements `stmts` under the model `m`. -/
def asmIsaRegsBlock {I R : Type} (m : AsmIsaModel I R) (stmts : List AsmStmt)
    (outputs inputs : Array AsmOperand) (widths : Array Width) (clobbers : Array String) :
    Except AsmIsaError (Zig.Isa.Block I R) := do
  have := m.decEq
  have := m.instrSet
  if clobbers.contains "memory" && !stmts.isEmpty then
    throw (.uncovered "a \"memory\" clobber on instructions without a declared memory region")
  let locs ← asmIsaLocsOf m.pin? outputs inputs widths
  let instrs ← stmts.mapM (m.decode ((outputs ++ inputs).map (·.name)) locs widths)
  let at_ (k : Nat) : Loc R × Width := (locs[k]?.getD (.vreg k), widths[k]?.getD .w64)
  let outs := (List.range outputs.size).map at_
  let rw := (outputs.toList.zipIdx.filter (·.1.isReadWrite)).map fun (_, k) => at_ k
  let early := outputs.toList.zipIdx.filterMap fun (o, k) =>
    if ((parseAsmOutput o.constraint).map (·.earlyClobber)).getD false then some (at_ k).1 else none
  let block : Zig.Isa.Block I R := {
    instrs
    inputs := (List.range inputs.size).map (fun j => at_ (outputs.size + j)) ++ rw
    outputs := outs
    early
    clobbers := (clobbers.toList.filterMap m.clobber?).eraseDups }
  match block.check with
  | some v => throw (.violation (asmIsaViolation m.regName stmts v))
  | none => pure block

/-! ## Rendering (the generated `airIsa_<hash>_block`) -/

def asmIsaRenderWidth : Width → String
  | .w8 => ".w8"
  | .w16 => ".w16"
  | .w32 => ".w32"
  | .w64 => ".w64"

def asmIsaRenderLoc {R : Type} (renderReg : R → String) : Loc R → String
  | .reg r => s!"(.reg {renderReg r})"
  | .vreg k => s!"(.vreg {k})"
  | .mem k => s!"(.mem {k})"

/-- The block as a Lean structure instance body (the fields, one per line). -/
def asmIsaRenderBlock {I R : Type} (m : AsmIsaModel I R) (b : Zig.Isa.Block I R) : List String :=
  let list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
  let bare (l : Loc R) : String := ((asmIsaRenderLoc m.renderReg l).drop 1).dropEnd 1 |>.toString
  let operand (lw : Loc R × Width) : String := s!"({bare lw.1}, {asmIsaRenderWidth lw.2})"
  [s!"  instrs := {list (b.instrs.map m.renderInstr)}",
   s!"  inputs := {list (b.inputs.map operand)}",
   s!"  outputs := {list (b.outputs.map operand)}",
   s!"  early := {list (b.early.map bare)}",
   s!"  clobbers := {list (b.clobbers.map m.renderReg)}"]

end Air2Lean
