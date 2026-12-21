import Air2Lean.AsmAllowlist
import Air2Lean.AsmContract
import ZigLean.Isa.X86String

/-!
# Inline asm as a defined function (A02 decision 1, premise ASM-07)

An allowlist entry with `AsmSemantics.isa` is not an `opaque`: its template is decoded into the
instructions of the ISA model (`ZigLean/Isa/X86.lean`; an entry with memory regions: one `rep`
string instruction of `ZigLean/Isa/X86String.lean`) and the translator emits a *defined*
function over that model (`Emit.lean`'s `emitAsmDef`). A fact about the block is then a theorem
about the instruction semantics, not a hypothesis (ASM-02).

**One emission rule** (`asmIsaBlock`), for every template:

1. The statements come from the one statement scanner (`asmTemplateStmts`,
   `Air2Lean/AsmFeatures.lean`). A prefix (`rep`, `lock`) is not modelled, except `rep` before
   the one string instruction of an entry with memory regions (`asmIsaStrBlock`).
2. Each operand of the block gets a location from its constraint (`asmIsaLocs`): a `{reg}` pin is
   that register, a register class `r` is the operand's own register (`vreg k`), `m` is the
   operand's memory (`mem k`), a digit is the location of the output it ties to.
3. Each instruction operand is `%[name]` (that operand's location, at the width of the
   operand's type: the register name the compiler prints), `%%reg` (a named register at the
   width of the name) or `$n` (an immediate that the instruction can encode). A modifier
   (`%[x:q]`), an address (`(%%rax)`), a symbol or a high-byte register is not modelled.
4. The mnemonic's AT&T size suffix and the register operands give the operand size; they must
   agree.
5. The declared footprint is checked against the instructions (`Zig.Isa.X86.Block.check`): a
   write to a register that is neither an output nor a clobber, a read of bits that nothing
   defined (an unbound register, the upper bits of a narrower input), a read of an input after a
   write to an output that may share its register, a memory operand accessed at another width,
   an output that is never written. Each is a rejection that names the instruction, never a
   guess.

A template outside the model (step 1 to 4) is *uncovered*; a block that the model can run but
whose declaration is wrong (step 5) is a *violation*. For an `isa` entry both reject the
program. An `opaque` entry is never decoded: `air2lean --print-asm-isa-table` shows that each
of them is uncovered, so no covered entry stays an opaque.
-/

namespace Air2Lean

open Zig.Isa hiding Block Fault
open Zig.Isa.X86

inductive AsmIsaError where
  /-- The template is outside the ISA model. -/
  | uncovered (why : String)
  /-- The model runs the block, and the declared operands or clobbers do not match it. -/
  | violation (why : String)
  deriving Repr

def AsmIsaError.message : AsmIsaError → String
  | .uncovered why => s!"not covered by the instruction model (ZigLean/Isa/X86.lean, \
      ZigLean/Isa/X86String.lean): {why}"
  | .violation why => s!"the declared operands do not match the instructions: {why}"

def isaWidth? : Nat → Option Width
  | 8 => some .w8
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | _ => none

/-- A general register name: its number (0 = `rax` … 15 = `r15`, the numbering of
`x86RegFamily`) and the width of the name. A high-byte register (`ah`) has none. -/
def x86Gpr? (name : String) : Option (Fin 16 × Width) :=
  let legacy : List (List String × Width) := [
    (["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"], .w64),
    (["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"], .w32),
    (["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"], .w16),
    (["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"], .w8)]
  let extended : Option (Nat × Width) := (List.range 8).findSome? fun k =>
    let r := s!"r{k + 8}"
    if name == r then some (k + 8, Width.w64)
    else if name == r ++ "d" then some (k + 8, .w32)
    else if name == r ++ "w" then some (k + 8, .w16)
    else if name == r ++ "b" then some (k + 8, .w8)
    else none
  let found := (legacy.findSome? fun (names, w) => (names.idxOf? name).map (·, w)) <|> extended
  found.bind fun (n, w) => if h : n < 16 then some (⟨n, h⟩, w) else none

/-- The location of each operand (AIR order: outputs, then inputs), on an architecture whose
general register names are `gpr?`. -/
def asmIsaLocsOf {R : Type} (gpr? : String → Option R) (outputs inputs : Array AsmOperand) :
    Except AsmIsaError (Array (Loc R)) := do
  let pin (name : String) : Except AsmIsaError (Loc R) :=
    match gpr? name with
    | some r => pure (.reg r)
    | none => throw (.uncovered s!"the pinned register '{name}' is not a general register")
  let mut locs : Array (Loc R) := #[]
  for (o, k) in outputs.zipIdx do
    let some po := parseAsmOutput o.constraint
      | throw (.uncovered s!"output constraint '{o.constraint}'")
    let loc ← if po.memory then pure (Loc.mem k) else
      match po.pin with
      | some name => pin name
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
        | some (some name) => pin name
        | some none => pure (.vreg k)
        | none => throw (.uncovered s!"input constraint '{i.constraint}'")
    locs := locs.push loc
  return locs

/-- The operand locations of an x86_64 block. -/
def asmIsaLocs (outputs inputs : Array AsmOperand) : Except AsmIsaError (Array (Loc Reg)) :=
  asmIsaLocsOf (fun name => (x86Gpr? name).map (·.1)) outputs inputs

/-- One operand of an instruction. -/
inductive AsmIsaArg where
  | loc (l : Loc Reg) (w : Width) (isRegister : Bool)
  | imm (v : Int)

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

/-- The operand text `text` of an instruction: `%[name]`, `%%reg` or `$n`. -/
def asmIsaArg (names : Array String) (locs : Array (Loc Reg)) (widths : Array Width) (text : String) :
    Except AsmIsaError AsmIsaArg :=
  match text.toList with
  | '%' :: '[' :: rest =>
    let name := String.ofList (rest.takeWhile (· != ']'))
    if rest.dropWhile (· != ']') != [']'] || name.any (· == ':') then
      throw (.uncovered s!"operand '{text}' (a modifier or trailing text)")
    else match asmOperandIndex names name with
      | .error e => throw (.uncovered e)
      | .ok k =>
        match locs[k]?, widths[k]? with
        | some l, some w => pure (.loc l w !l.isMem)
        | _, _ => throw (.uncovered s!"operand '{text}' has no location")
  | '%' :: '%' :: rest =>
    match x86Gpr? (String.ofList rest) with
    | some (r, w) => pure (.loc (.reg r) w true)
    | none => throw (.uncovered s!"operand '{text}' is not a general register of the model")
  | '$' :: rest =>
    match asmIsaInt? (String.ofList rest) with
    | some v => pure (.imm v)
    | none => throw (.uncovered s!"immediate '{text}' is not an integer literal")
  | _ => throw (.uncovered s!"operand '{text}' (an address, a symbol or another form)")

/-- Can the instruction encode the immediate `v` at width `w`? 8 and 16 bits: any value of the
width, signed or unsigned; 32 bits likewise; 64 bits: a sign-extended 32-bit immediate. -/
def asmIsaImmFits (w : Width) (v : Int) : Bool :=
  match w with
  | .w8 => -128 ≤ v && v < 256
  | .w16 => -32768 ≤ v && v < 65536
  | .w32 => -2147483648 ≤ v && v < 4294967296
  | .w64 => -2147483648 ≤ v && v < 2147483648

/-- The mnemonics (without size suffix) of the modelled instructions (`Zig.Isa.X86.Instr`). -/
def asmIsaStems : List String :=
  ["mov", "add", "sub", "and", "or", "xor", "inc", "dec", "neg", "not", "bswap", "lzcnt", "tzcnt",
   "popcnt", "bsr", "bsf", "xchg", "div"]

/-- The operand size that a mnemonic's AT&T suffix (`b`, `w`, `l`, `q`) after its stem names;
`none` for no suffix. -/
def asmIsaSuffix (stmt : AsmStmt) : Except AsmIsaError (Option Width) :=
  match stmt.mnemonic.toList.drop stmt.stem.length with
  | [] => pure none
  | ['b'] => pure (some .w8)
  | ['w'] => pure (some .w16)
  | ['l'] => pure (some .w32)
  | ['q'] => pure (some .w64)
  | _ => throw (.uncovered s!"mnemonic '{stmt.mnemonic}'")

/-- The `rep` string instruction of a template with memory regions (`ZigLean/Isa/X86String.lean`):
exactly `rep stos{b,w,l,q}` or `rep movs{b,w,l,q}` in the implicit-operand form. -/
def asmIsaStrStmt (stmts : List AsmStmt) : Except AsmIsaError (StrOp × Width) := do
  let [pre, s] := stmts
    | throw (.uncovered "a block with memory regions must be one 'rep stos' or 'rep movs' \
        instruction (ZigLean/Isa/X86String.lean)")
  unless pre.mnemonic == "rep" do
    throw (.uncovered s!"the prefix '{pre.mnemonic}' is not modelled (only 'rep' before \
      'stos' or 'movs'; 'repe'/'repne' exit on a flag)")
  let op ← match s.stem with
    | "stos" => pure StrOp.stos
    | "movs" => pure .movs
    | _ => throw (.uncovered s!"'rep {s.mnemonic}' is not modelled (only 'stos' and 'movs')")
  let some w ← asmIsaSuffix s
    | throw (.uncovered s!"'{s.mnemonic}' needs its size suffix (b, w, l, q)")
  unless s.operands.isEmpty do
    throw (.uncovered s!"'{s.mnemonic}' with explicit operands (only the implicit form)")
  return (op, w)

/-- The statements of a template that the model covers as a whole: an x86_64 template whose
statements are all modelled instructions, none a prefix, or, for an entry with memory regions,
one `rep` string instruction (`asmIsaStrStmt`). This is the coverage of an allowlist entry,
whatever its operands are (`air2lean --print-asm-isa-table`). -/
def asmIsaStmts (arch source : String) (regions : List AsmRegion) :
    Except AsmIsaError (List AsmStmt) := do
  unless asmTargetArch arch == "x86_64" do
    -- The aarch64 model (`ZigLean/Isa/A64.lean`, `Air2Lean/AsmIsaA64.lean`) is not a premise yet:
    -- ASM-07 covers x86_64 only, so no aarch64 block becomes a defined function.
    throw (.uncovered s!"no premise covers an instruction model for target \
      '{asmTargetArch arch}' (ASM-07 is about x86_64)")
  let stmts ← match asmTemplateStmts arch source with
    | .ok stmts => pure stmts
    | .error e => throw (.uncovered e)
  if !regions.isEmpty then
    let _ ← asmIsaStrStmt stmts
    return stmts
  for stmt in stmts do
    if stmt.isPrefix then
      throw (.uncovered s!"the prefix '{stmt.mnemonic}' is not modelled")
    unless asmIsaStems.contains stmt.stem do
      throw (.uncovered s!"instruction '{stmt.mnemonic}' is not modelled")
  return stmts

/-- One statement as an instruction of the model. -/
def asmIsaInstr (names : Array String) (locs : Array (Loc Reg)) (widths : Array Width)
    (stmt : AsmStmt) : Except AsmIsaError Instr := do
  let args ← stmt.operands.mapM (asmIsaArg names locs widths)
  let suffix? ← asmIsaSuffix stmt
  -- The operand size: the suffix, else the register operands'. Every register operand has it
  -- (the assembler rejects a mismatch); a memory operand is checked by `Block.check`.
  let regWidths := args.filterMap fun
    | .loc _ w true => some w
    | _ => none
  let some w := suffix? <|> regWidths.head?
    | throw (.uncovered s!"'{stmt.mnemonic}': no suffix and no register operand gives the \
        operand size")
  unless regWidths.all (· == w) do
    throw (.violation s!"'{stmt.mnemonic} {", ".intercalate stmt.operands}': the operand sizes \
      differ (the register that the compiler prints for an operand has the width of its type)")
  let src (a : AsmIsaArg) : Except AsmIsaError Src :=
    match a with
    | .loc l _ _ => pure (.loc l)
    | .imm v =>
      if asmIsaImmFits w v then pure (.imm (BitVec.ofInt 64 v))
      else throw (.uncovered s!"'{stmt.mnemonic}': the immediate {v} has no encoding at \
        {w.bits} bits")
  let bin (op : BinOp) : Except AsmIsaError Instr :=
    match args with
    | [a, .loc d _ _] => return .bin op w (← src a) d
    | _ => throw (.uncovered s!"'{stmt.mnemonic}' with operands {stmt.operands}")
  let un (op : UnOp) : Except AsmIsaError Instr :=
    match args with
    | [.loc d _ _] => pure (.un op w d)
    | _ => throw (.uncovered s!"'{stmt.mnemonic}' with operands {stmt.operands}")
  let cnt (op : CntOp) : Except AsmIsaError Instr :=
    match args with
    | [.loc s _ _, .loc d _ _] => pure (.cnt op w s d)
    | _ => throw (.uncovered s!"'{stmt.mnemonic}' with operands {stmt.operands}")
  match stmt.stem with
  | "mov" => bin .mov
  | "add" => bin .add
  | "sub" => bin .sub
  | "and" => bin .and
  | "or" => bin .or
  | "xor" => bin .xor
  | "inc" => un .inc
  | "dec" => un .dec
  | "neg" => un .neg
  | "not" => un .not
  | "bswap" => un .bswap
  | "lzcnt" => cnt .lzcnt
  | "tzcnt" => cnt .tzcnt
  | "popcnt" => cnt .popcnt
  | "bsr" => cnt .bsr
  | "bsf" => cnt .bsf
  | "xchg" =>
    match args with
    | [.loc a _ _, .loc b _ _] => pure (.xchg w a b)
    | _ => throw (.uncovered s!"'{stmt.mnemonic}' with operands {stmt.operands}")
  | "div" =>
    match args with
    | [.loc s _ _] => pure (.div w s)
    | _ => throw (.uncovered s!"'{stmt.mnemonic}' with operands {stmt.operands}")
  | _ => throw (.uncovered s!"instruction '{stmt.mnemonic}' is not modelled")

def x86RegName (r : Reg) : String :=
  (["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"][r.val]?).getD s!"r{r.val}"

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

/-- The checked block of decoded instructions, on any architecture: `stmts` are the template's
statements, `locs` the operand locations (`asmIsaLocsOf`), `widths` the operands' widths, `decode`
one statement as an instruction and `clobbers` the clobbered registers. -/
def asmIsaRegsBlock {I R : Type} [DecidableEq R] [InstrSet I R] (regName : R → String)
    (stmts : List AsmStmt) (outputs inputs : Array AsmOperand) (locs : Array (Loc R))
    (widths : Array Width) (decode : AsmStmt → Except AsmIsaError I) (clobbers : List R) :
    Except AsmIsaError (Zig.Isa.Block I R) := do
  let instrs ← stmts.mapM decode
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
    clobbers := clobbers.eraseDups }
  match block.check with
  | some v => throw (.violation (asmIsaViolation regName stmts v))
  | none => pure block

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

/-- A decoded block: register instructions (`Zig.Isa.X86.Block`) or one `rep` string
instruction over the entry's memory regions (`Zig.Isa.X86.StrBlock`). -/
inductive IsaBlock where
  | regs (b : Block)
  | str (b : StrBlock)

def IsaBlock.mayFault : IsaBlock → Bool
  | .regs b => b.mayFault
  | .str b => b.mayFault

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
    let .reg r := l
      | throw (.uncovered s!"operand {k} of a string instruction is not pinned to a register")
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

/-- The decoded and checked block of an asm op (the module comment's rule). `outBits`/`inBits`
are the bit widths of the operand types; `regions` are the allowlist entry's memory regions
(a block with one is a `rep` string instruction, `asmIsaStrBlock`). -/
def asmIsaBlock (arch source : String) (outputs inputs : Array AsmOperand)
    (outBits inBits : Array Nat) (clobbers : Array String) (regions : List AsmRegion) :
    Except AsmIsaError IsaBlock := do
  let stmts ← asmIsaStmts arch source regions
  if !regions.isEmpty then
    return .str (← asmIsaStrBlock stmts outputs inputs inBits clobbers regions)
  let operands := outputs ++ inputs
  let widths ← asmIsaOperandWidths operands (outBits ++ inBits)
  let locs ← asmIsaLocs outputs inputs
  .regs <$> asmIsaRegsBlock x86RegName stmts outputs inputs locs widths
    (asmIsaInstr (operands.map (·.name)) locs widths)
    (clobbers.toList.filterMap fun c => (x86Gpr? c).map (·.1))

/-! ## Rendering (the generated `airIsa_<hash>_block`) -/

def asmIsaRenderLoc : Loc Reg → String
  | .reg r => s!"(.reg {r.val})"
  | .vreg k => s!"(.vreg {k})"
  | .mem k => s!"(.mem {k})"

def asmIsaRenderWidth : Width → String
  | .w8 => ".w8"
  | .w16 => ".w16"
  | .w32 => ".w32"
  | .w64 => ".w64"

def asmIsaRenderInstr : Instr → String
  | .bin op w src dst =>
    let o := match op with
      | .mov => ".mov" | .add => ".add" | .sub => ".sub" | .and => ".and" | .or => ".or"
      | .xor => ".xor"
    let s := match src with
      | .loc l => s!"(.loc {asmIsaRenderLoc l})"
      | .imm v => s!"(.imm {v.toNat}#64)"
    s!".bin {o} {asmIsaRenderWidth w} {s} {asmIsaRenderLoc dst}"
  | .un op w dst =>
    let o := match op with
      | .inc => ".inc" | .dec => ".dec" | .neg => ".neg" | .not => ".not" | .bswap => ".bswap"
    s!".un {o} {asmIsaRenderWidth w} {asmIsaRenderLoc dst}"
  | .cnt op w src dst =>
    let o := match op with
      | .lzcnt => ".lzcnt" | .tzcnt => ".tzcnt" | .popcnt => ".popcnt" | .bsr => ".bsr"
      | .bsf => ".bsf"
    s!".cnt {o} {asmIsaRenderWidth w} {asmIsaRenderLoc src} {asmIsaRenderLoc dst}"
  | .xchg w a b => s!".xchg {asmIsaRenderWidth w} {asmIsaRenderLoc a} {asmIsaRenderLoc b}"
  | .div w src => s!".div {asmIsaRenderWidth w} {asmIsaRenderLoc src}"

/-- The block as a Lean structure instance body (the fields, one per line). -/
def asmIsaRenderBlock (b : Block) : List String :=
  let list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
  let bare (l : Loc Reg) : String := ((asmIsaRenderLoc l).drop 1).dropEnd 1 |>.toString
  let operand (lw : Loc Reg × Width) : String := s!"({bare lw.1}, {asmIsaRenderWidth lw.2})"
  [s!"  instrs := {list (b.instrs.map asmIsaRenderInstr)}",
   s!"  inputs := {list (b.inputs.map operand)}",
   s!"  outputs := {list (b.outputs.map operand)}",
   s!"  early := {list (b.early.map bare)}",
   s!"  clobbers := {list (b.clobbers.map fun r => toString r.val)}"]

/-- A string block as a Lean structure instance body (`airIsaFx_<hash>_block`). -/
def asmIsaRenderStrBlock (b : StrBlock) : List String :=
  let list (xs : List (Fin 16)) : String := "[" ++ ", ".intercalate (xs.map (toString ·.val)) ++ "]"
  [s!"  op := {match b.op with | .stos => ".stos" | .movs => ".movs"}",
   s!"  w := {asmIsaRenderWidth b.w}",
   s!"  params := {list b.params}",
   s!"  outputs := {list b.outputs}"]

end Air2Lean
