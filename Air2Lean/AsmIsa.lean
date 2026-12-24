import Air2Lean.AsmAllowlist
import Air2Lean.AsmIsaA64
import ZigLean.Isa.X86String

/-!
# Inline asm as a defined function (A02 decision 1, premise ASM-07)

An allowlist entry with `AsmSemantics.isa` is not an `opaque`: its template is decoded into the
instructions of the ISA model of the target (`ZigLean/Isa/X86.lean`, `ZigLean/Isa/A64.lean`; an
x86_64 entry with memory regions: one `rep` string instruction of `ZigLean/Isa/X86String.lean`)
and the translator emits a *defined* function over that model (`Emit.lean`'s `emitAsmDef`). A
fact about the block is then a theorem about the instruction semantics, not a hypothesis (ASM-02).

What an architecture supplies is an `AsmIsaModel` (`Air2Lean/AsmIsaCore.lean`): this file has the
x86_64 one, `Air2Lean/AsmIsaA64.lean` the aarch64 one, and `AsmIsaArch` lists them. On x86_64 a
block needs an entry of the reviewed allowlist; on aarch64 every block that the model covers has
one (`asmIsaEntry?`).

**One emission rule** (`asmIsaBlock`), for every template (the operand syntax of steps 3 and 4 is
x86_64's):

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

/-! ## x86_64 -/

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

/-- The operand locations of an x86_64 block. -/
def asmIsaLocs (outputs inputs : Array AsmOperand) : Except AsmIsaError (Array (Loc Reg)) :=
  asmIsaLocsOf (fun name _ => (x86Gpr? name).map (·.1)) outputs inputs #[]

/-- One operand of an instruction. -/
inductive AsmIsaArg where
  | loc (l : Loc Reg) (w : Width) (isRegister : Bool)
  | imm (v : Int)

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

def asmIsaX86RenderInstr : Instr → String
  | .bin op w src dst =>
    let o := match op with
      | .mov => ".mov" | .add => ".add" | .sub => ".sub" | .and => ".and" | .or => ".or"
      | .xor => ".xor"
    let s := match src with
      | .loc l => s!"(.loc {loc l})"
      | .imm v => s!"(.imm {v.toNat}#64)"
    s!".bin {o} {asmIsaRenderWidth w} {s} {loc dst}"
  | .un op w dst =>
    let o := match op with
      | .inc => ".inc" | .dec => ".dec" | .neg => ".neg" | .not => ".not" | .bswap => ".bswap"
    s!".un {o} {asmIsaRenderWidth w} {loc dst}"
  | .cnt op w src dst =>
    let o := match op with
      | .lzcnt => ".lzcnt" | .tzcnt => ".tzcnt" | .popcnt => ".popcnt" | .bsr => ".bsr"
      | .bsf => ".bsf"
    s!".cnt {o} {asmIsaRenderWidth w} {loc src} {loc dst}"
  | .xchg w a b => s!".xchg {asmIsaRenderWidth w} {loc a} {loc b}"
  | .div w src => s!".div {asmIsaRenderWidth w} {loc src}"
where
  loc : Loc Reg → String := asmIsaRenderLoc (toString ·.val)

/-- The operand size of an instruction. -/
def isaInstrWidth : Instr → Width
  | .bin _ w .. | .un _ w _ | .cnt _ w .. | .xchg w .. | .div w _ => w

/-- How a decoded statement spells the operand `text`. -/
def asmIsaX86Kind (names : Array String) (locs : Array (Loc Reg)) (text : String) :
    Except String AsmIsaKind :=
  match text.toList with
  | '%' :: '[' :: rest => do
    let k ← asmOperandIndex names (String.ofList (rest.takeWhile (· != ']')))
    let some l := locs[k]? | throw s!"operand '{text}' has no location"
    pure (.ofLoc l)
  | '%' :: '%' :: rest => match x86Gpr? (String.ofList rest) with
    | some (r, _) => pure (if locs.contains (.reg r) then .lit else .clob)
    | none => throw s!"operand '{text}' is not a general register"
  | '$' :: _ => pure .imm
  | _ => throw s!"operand '{text}'"

def asmIsaX86 : AsmIsaModel Instr Reg where
  leanNamespace := "Zig.Isa.X86"
  -- The model reserves `rsp` only. That the compiler keeps a clobbered frame or base register
  -- (`rbp`, `rbx`) in every function is not probed, so the model alone does not accept a block.
  reviewed := true
  pin? name _ := (x86Gpr? name).map (·.1)
  clobber? name := (x86Gpr? name).map (·.1)
  regName := x86RegName
  covers _ stmts := do
    for stmt in stmts do
      if stmt.isPrefix then
        throw (.uncovered s!"the prefix '{stmt.mnemonic}' is not modelled")
      unless asmIsaStems.contains stmt.stem do
        throw (.uncovered s!"instruction '{stmt.mnemonic}' is not modelled")
  decode := asmIsaInstr
  width := isaInstrWidth
  kind := asmIsaX86Kind
  renderReg r := toString r.val
  renderInstr := asmIsaX86RenderInstr

/-! ## Every architecture -/

/-- An architecture with an instruction model. -/
inductive AsmIsaArch where
  | x86_64
  | aarch64
  deriving DecidableEq, Repr

namespace AsmIsaArch

instance : ToString AsmIsaArch where
  toString | .x86_64 => "x86_64" | .aarch64 => "aarch64"

@[reducible] def I : AsmIsaArch → Type
  | .x86_64 => X86.Instr
  | .aarch64 => A64.Instr

@[reducible] def R : AsmIsaArch → Type
  | .x86_64 => X86.Reg
  | .aarch64 => A64.Reg

def model : (a : AsmIsaArch) → AsmIsaModel a.I a.R
  | .x86_64 => asmIsaX86
  | .aarch64 => asmIsaA64

/-- The architecture of a target (`asmTargetArch`), if it has a model. -/
def of? (arch : String) : Option AsmIsaArch :=
  match asmTargetArch arch with
  | "x86_64" => some .x86_64
  | "aarch64" => some .aarch64
  | _ => none

end AsmIsaArch

/-- A decoded block: register instructions of an architecture, or one x86_64 `rep` string
instruction over the entry's memory regions (`Zig.Isa.X86.StrBlock`). -/
inductive IsaBlock where
  | regs (a : AsmIsaArch) (b : Zig.Isa.Block a.I a.R)
  | str (b : StrBlock)

def IsaBlock.mayFault : IsaBlock → Bool
  | .regs a b => have := a.model.instrSet; b.mayFault
  | .str b => b.mayFault

/-- The statements of a template that the model of the target covers as a whole: all modelled
instructions, or, for an entry with memory regions, one `rep` string instruction
(`asmIsaStrStmt`). This is the coverage of an allowlist entry, whatever its operands are
(`air2lean --print-asm-isa-table`). -/
def asmIsaStmts (arch source : String) (regions : List AsmRegion) :
    Except AsmIsaError (List AsmStmt) := do
  let some a := AsmIsaArch.of? arch
    | throw (.uncovered s!"there is no instruction model for target '{asmTargetArch arch}'")
  let stmts ← (asmTemplateStmts arch source).mapError .uncovered
  if !regions.isEmpty then
    unless a = .x86_64 do
      throw (.uncovered s!"no instruction with a memory region is modelled for target \
        '{asmTargetArch arch}'")
    let _ ← asmIsaStrStmt stmts
    return stmts
  a.model.covers source stmts
  return stmts

/-- Does the model of the target cover the instructions and operands of a block, whatever its
operands' types are? What depends on the types and the clobbers is `asmIsaBlock`'s check. -/
def asmIsaCovers (arch source : String) (outputs inputs : Array AsmOperand) :
    Except AsmIsaError Unit := do
  let some a := AsmIsaArch.of? arch
    | throw (.uncovered s!"there is no instruction model for target '{asmTargetArch arch}'")
  let stmts ← asmIsaStmts arch source []
  if stmts.isEmpty then throw (.uncovered "the template has no instruction")
  let operands := outputs ++ inputs
  let widths := operands.map fun _ => Width.w64
  let locs ← asmIsaLocsOf (fun name _ => a.model.pin? name .w32) outputs inputs widths
  for stmt in stmts do
    discard <| a.model.decode (operands.map (·.name)) locs widths stmt

/-- The entry of a block that the target's model covers, on an architecture whose model needs no
reviewed list (`AsmIsaModel.reviewed`): coverage is by instruction, not by template. The checker
still decodes the block at its operand types and rejects it if the footprint check or the backend
rule fails. -/
def asmIsaEntry? (arch source : String) (outputs inputs : Array AsmOperand)
    (clobbers : List String) : Option AsmAllowEntry := do
  let a ← AsmIsaArch.of? arch
  guard (!a.model.reviewed)
  guard (asmIsaCovers arch source outputs inputs).toBool
  return {
    template := source
    constraints := ((outputs ++ inputs).map (·.constraint)).toList
    clobbers
    target := asmTargetArch arch
    semantics := .isa
    fault := .never
    reason := "every instruction and operand is one of the instruction model"
    reviewerNote := "derived (Air2Lean/AsmIsa.lean asmIsaEntry?), not a reviewed entry" }

/-! ## aarch64 environment reads

`mrs %[x], REG` of a reviewed register (`asmA64EnvRegs`) is an environment read (ASM-05), as `rdtsc` is
on x86_64: every output is a fresh oracle value, never a value of the instruction model and never a
constant. -/

/-- The registers that a block of environment reads reads: only `mrs` into the block's outputs, and
hints (`a64Hint?`); no input; every output a register of its own that some `mrs` writes. -/
def asmEnvBlock (arch source : String) (outputs inputs : Array AsmOperand) (clobbers : List String) :
    Except AsmIsaError (List AsmEnvReg) := do
  unless asmTargetArch arch == "aarch64" do
    throw (.uncovered "an environment read by system register is an aarch64 block")
  let stmts ← (asmTemplateStmts arch source).mapError .uncovered
  if source.contains ';' then
    throw (.uncovered "a template with ';' (write one instruction per line)")
  let names := (outputs ++ inputs).map (·.name)
  let widths := outputs.map fun _ => Width.w64
  let locs ← asmIsaLocsOf a64Pin? outputs #[] widths
  if !inputs.isEmpty || outputs.any (·.isReadWrite) then
    throw (.uncovered "an environment read with an input")
  unless distinct locs.toList && !clobbers.contains "memory" &&
      clobbers.all (fun c => !(a64Reg? c).any fun r => locs.contains (.reg r)) do
    throw (.violation "an output's register is another output's or a clobber, or the block clobbers \
      \"memory\"")
  let mut regs : List AsmEnvReg := []
  let mut written : List (Loc A64.Reg) := []
  for stmt in stmts do
    if (← a64Hint? stmt).isSome then continue
    let ("mrs", [out, name]) := (stmt.mnemonic, stmt.operands)
      | throw (.uncovered s!"'{stmt.mnemonic}' in a block of environment reads (only 'mrs' and hints)")
    let some reg := asmA64EnvRegs.find? (·.name == name.toLower)
      | throw (.uncovered s!"'mrs' of the system register '{name}'")
    match out.startsWith "%[", ← a64Arg names locs widths out with
    | true, .reg (.loc l) .x =>
      if l.isMem then throw (.uncovered s!"operand '{out}' is a memory operand")
      written := l :: written
    | _, _ => throw (.uncovered s!"'mrs {out}, {name}' writes no output of the block")
    regs := regs ++ [reg]
  if regs.isEmpty then throw (.uncovered "no 'mrs' in the block")
  unless locs.all written.contains do throw (.violation "an output is not written by the block")
  return regs

/-- The derived entry of a block of environment reads. -/
def asmEnvEntry? (arch source : String) (outputs inputs : Array AsmOperand) (clobbers : List String) :
    Option AsmAllowEntry := do
  let regs ← (asmEnvBlock arch source outputs inputs clobbers).toOption
  return {
    template := source
    constraints := (outputs.map (·.constraint)).toList
    clobbers
    target := asmTargetArch arch
    semantics := .envRead
    fault := .never
    os := ["linux", "macos"].filter fun os => regs.all (·.os.contains os)
    reason := "; ".intercalate (regs.map fun r => s!"{r.name}: {r.reason}")
    reviewerNote := "derived from the reviewed registers asmA64EnvRegs" }

/-- Why a block without an entry has none, on an architecture whose model accepts blocks by
itself; empty elsewhere. -/
def asmIsaNoEntryNote (arch source : String) (outputs inputs : Array AsmOperand) : String :=
  if (AsmIsaArch.of? arch).any (!·.model.reviewed) then
    match asmIsaCovers arch source outputs inputs with
    | .error e =>
      let env := match asmEnvBlock arch source outputs inputs [] with
        | .error e => if (source.splitOn "mrs").length > 1 then s!"; as an environment read it is \
            {e.message}" else ""
        | .ok _ => ""
      s!"; it is {e.message}{env}"
    | .ok _ => ""
  else ""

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
  let some a := AsmIsaArch.of? arch
    | throw (.uncovered s!"there is no instruction model for target '{asmTargetArch arch}'")
  let widths ← asmIsaOperandWidths (outputs ++ inputs) (outBits ++ inBits)
  .regs a <$> asmIsaRegsBlock a.model stmts outputs inputs widths clobbers

/-- A string block as a Lean structure instance body (`airIsaFx_<hash>_block`). -/
def asmIsaRenderStrBlock (b : StrBlock) : List String :=
  let list (xs : List (Fin 16)) : String := "[" ++ ", ".intercalate (xs.map (toString ·.val)) ++ "]"
  [s!"  op := {match b.op with | .stos => ".stos" | .movs => ".movs"}",
   s!"  w := {asmIsaRenderWidth b.w}",
   s!"  params := {list b.params}",
   s!"  outputs := {list b.outputs}"]

end Air2Lean
