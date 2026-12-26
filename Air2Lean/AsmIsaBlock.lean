import Air2Lean.AsmIsa
import ZigLean.Isa.A64
import ZigLean.Isa.X86String

/-!
# Inline asm as a checked block of the instruction model (A02, premise ASM-07)

The last step of the emission rule (`Air2Lean/AsmIsa.lean`, step 5): the decoded instructions with
their declared operands as a block of the model (`Zig.Isa.Block`, `Zig.Isa.X86.StrBlock`), checked
against the instructions' footprint, and its rendering in the generated module.

This is the only module of the decoder that needs the model's semantics (`ZigLean/Isa/Syntax.lean`):
whether the model covers a template is syntax (`asmIsaEntry?`), and the memory analysis
(`Air2Lean/Memory.lean`) asks no more than that. It must not import this file: every theorem about
a translated function would then rest on ASM-07.
-/

namespace Air2Lean

open Zig.Isa hiding Block Fault
open Zig.Isa.X86

/-- The instruction model of an architecture: its steps, faults and footprint. -/
@[instance_reducible] def AsmIsaArch.instrSet : (a : AsmIsaArch) → InstrSet a.I a.R
  | .x86_64 => inferInstanceAs (InstrSet X86.Instr X86.Reg)
  | .aarch64 => inferInstanceAs (InstrSet A64.Instr A64.Reg)

/-! ## Register instructions -/

def asmIsaViolation {R : Type} (regName : R → String) (stmts : List AsmStmt) (v : Violation R) :
    String :=
  let asmIsaLocName : Loc R → String
    | .reg r => regName r
    | .vreg k => s!"operand {k} (a register)"
    | .vec k => s!"operand {k} (a vector register)"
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
      | throw (.uncovered s!"operand '{o.name}' is {bits} bits wide, not 8, 16, 32, 64 or \
          128")
    widths := widths.push w
  unless widths.size == operands.size do
    throw (.uncovered "an operand has no known width")
  return widths

/-- The checked block of the template's statements `stmts` under the model `m`. -/
def asmIsaRegsBlock {I R : Type} [InstrSet I R] (m : AsmIsaModel I R) (stmts : List AsmStmt)
    (outputs inputs : Array AsmOperand) (widths : Array Width) (clobbers : Array String) :
    Except AsmIsaError (Zig.Isa.Block I R) := do
  have := m.decEq
  if clobbers.contains "memory" && !stmts.isEmpty then
    throw (.uncovered "a \"memory\" clobber on instructions without a declared memory region")
  let locs ← asmIsaLocsOf m outputs inputs widths
  asmIsaFileWidths m (outputs ++ inputs) locs widths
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

/-- The block as a Lean structure instance body (`airIsa_<hash>_block`: the fields, one per line). -/
def asmIsaRenderBlock {I R : Type} (m : AsmIsaModel I R) (b : Zig.Isa.Block I R) : List String :=
  let list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
  let bare (l : Loc R) : String := ((asmIsaRenderLoc m.renderReg l).drop 1).dropEnd 1 |>.toString
  let operand (lw : Loc R × Width) : String := s!"({bare lw.1}, {asmIsaRenderWidth lw.2})"
  [s!"  instrs := {list (b.instrs.map m.renderInstr)}",
   s!"  inputs := {list (b.inputs.map operand)}",
   s!"  outputs := {list (b.outputs.map operand)}",
   s!"  early := {list (b.early.map bare)}",
   s!"  clobbers := {list (b.clobbers.map m.renderReg)}"]

/-! ## String instructions -/

/-- The `rep` string block of an entry with memory regions. Every operand is pinned; the
pointer operands are exactly the regions' bases; the regions are exactly what the instruction
accesses with DF = 0 (`StrBlock.stores_forward_offsets`): `stos` writes `rcx·s` bytes at `rdi`,
`movs` reads `rcx·s` bytes at `rsi` and writes as many at `rdi`; the accumulator input has the
operand size; the block clobbers `"memory"`; and the registers pass `StrBlock.check`. -/
def asmIsaStrBlock (stmts : List AsmStmt) (outputs inputs : Array AsmOperand) (inBits : Array Nat)
    (clobbers : Array String) (regions : List AsmRegion) : Except AsmIsaError StrBlock := do
  let (op, w) ← asmIsaStrStmt stmts
  let locs ← asmIsaLocs outputs inputs
  let mut regs : Array (Fin 16) := #[]
  for (l, k) in locs.zipIdx do
    let .reg (.gpr r) := l
      | throw (.uncovered s!"operand {k} of a string instruction is not pinned to a general \
          register")
    regs := regs.push r
  let idx (r : Fin 16) : Option Nat := regs.findIdx? (· == r)
  let some d := idx StrBlock.rdi
    | throw (.violation "no operand is pinned to rdi, the destination")
  let some c := idx StrBlock.rcx | throw (.violation "no operand is pinned to rcx, the count")
  -- The instruction reads and writes rcx, rdi and rsi: each is one read-write output (`+{reg}`),
  -- whose old value the wrapper passes (the region's base and length) and whose new value it
  -- stores. A write-only output with the value as a separate input is not this form.
  let readWrite (k : Nat) (what : String) : Except AsmIsaError Unit := do
    unless outputs[k]?.any (·.isReadWrite) do
      throw (.violation s!"the operand pinned to {what} must be a read-write output ('+')")
  readWrite d "rdi"
  readWrite c "rcx"
  let len : AsmLen := { operand := c, scale := w.bytes }
  let expected ← match op with
    | .stos => pure [{ base := d, len, access := .write : AsmRegion }]
    | .movs =>
      let some s := idx StrBlock.rsi | throw (.violation "no operand is pinned to rsi, the source")
      readWrite s "rsi"
      pure [{ base := s, len, access := .read : AsmRegion }, { base := d, len, access := .write }]
  unless regions == expected do
    throw (.violation s!"the declared memory regions are not the ones that the instruction \
      accesses with DF = 0 ({repr expected})")
  unless clobbers.contains "memory" do
    throw (.violation "a string instruction writes memory: the block must clobber \"memory\"")
  let isBase (k : Nat) : Bool := regions.any (·.base == k)
  let params := ((List.range inputs.size).filterMap fun j =>
      if isBase (outputs.size + j) then none else regs[outputs.size + j]?) ++
    (outputs.toList.zipIdx.filterMap fun (o, k) =>
      if o.isReadWrite && !isBase k then regs[k]? else none)
  if op == .stos then
    match (List.range inputs.size).find? (fun j => regs[outputs.size + j]? == some 0) with
    | some j =>
      unless inBits[j]? == some w.bits do
        throw (.violation s!"the accumulator input has {inBits[j]?.getD 0} bits, the \
          instruction stores {w.bits}")
    | none => throw (.violation "no input is pinned to the accumulator (al, ax, eax, rax)")
  let block : StrBlock := { op, w, params, outputs := (List.range outputs.size).filterMap (regs[·]?) }
  unless block.check do
    throw (.violation "the operands do not match the instruction: rcx and rdi (and, for movs, \
      rsi) must be read-write operands, the accumulator an input of stos only, and no other \
      register an operand")
  return block

/-- A string block as a Lean structure instance body (`airIsaFx_<hash>_block`). -/
def asmIsaRenderStrBlock (b : StrBlock) : List String :=
  let list (xs : List (Fin 16)) : String := "[" ++ ", ".intercalate (xs.map (toString ·.val)) ++ "]"
  [s!"  op := {match b.op with | .stos => ".stos" | .movs => ".movs"}",
   s!"  w := {asmIsaRenderWidth b.w}",
   s!"  params := {list b.params}",
   s!"  outputs := {list b.outputs}"]

/-! ## Every block -/

/-- A decoded block: register instructions of an architecture, or one x86_64 `rep` string
instruction over the entry's memory regions (`Zig.Isa.X86.StrBlock`). -/
inductive IsaBlock where
  | regs (a : AsmIsaArch) (b : Zig.Isa.Block a.I a.R)
  | str (b : StrBlock)

def IsaBlock.mayFault : IsaBlock → Bool
  | .regs a b => have := a.instrSet; b.mayFault
  | .str b => b.mayFault

/-- The decoded and checked block of an asm op (the rule of `Air2Lean/AsmIsa.lean`).
`outBits`/`inBits` are the bit widths of the operand types; `regions` are the allowlist entry's
memory regions (a block with one is a `rep` string instruction, `asmIsaStrBlock`). -/
def asmIsaBlock (arch source : String) (outputs inputs : Array AsmOperand)
    (outBits inBits : Array Nat) (clobbers : Array String) (regions : List AsmRegion) :
    Except AsmIsaError IsaBlock := do
  let stmts ← asmIsaStmts arch source regions
  if !regions.isEmpty then
    return .str (← asmIsaStrBlock stmts outputs inputs inBits clobbers regions)
  let some a := AsmIsaArch.of? arch
    | throw (.uncovered s!"there is no instruction model for target '{asmTargetArch arch}'")
  let widths ← asmIsaOperandWidths (outputs ++ inputs) (outBits ++ inBits)
  have := a.instrSet
  .regs a <$> asmIsaRegsBlock a.model stmts outputs inputs widths clobbers

end Air2Lean
