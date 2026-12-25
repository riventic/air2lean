import Air2Lean.Air.Op

/-!
# Inline asm effect contract (A01)

The operand grammar that `Check.lean` accepts for an `assembly` instruction and that `Emit.lean`
lowers (`docs/generated-code.md` §Inline asm, `ZigLean/Asm.lean`, premise ASM-03):

| Constraint | Operand | Lowering |
|---|---|---|
| `=r`, `=&r`, `={reg}`, `=&{reg}` | the result (`-> T`) or an lvalue (pointer `ref`) | opaque output; an lvalue is stored after the call |
| `+r`, `+{reg}` | an lvalue | old value loaded before, passed to the opaque, new value stored after |
| `=m` | an lvalue | opaque output stored to the pointee (the memory operand) |
| `+m` | an lvalue | as `+r`, through the memory operand |
| input `r`, `{reg}` | an integer value | opaque input |
| input digit `k` | an integer value | opaque input tied to the write-only register output `k` |
| `x` (x86_64), `w` (aarch64) for `r`; `{xmm0}`, `{v0}` | a 128-bit vector of integers, only in a block of the instruction model (A02) | the register's 128 bits, lane 0 lowest |

Clobbers name registers and flags (`cc`, `rax`, `eax`, …): none is Lean-visible state, but a
clobbered register may not also be a pinned (`{reg}`) operand. A `"memory"` clobber is rejected
unless the whole block is an `asmPureRegistry` entry.
-/

namespace Air2Lean

/-- The body of a register constraint. The class is part of the operand's meaning: the same
mnemonic on a general and on a vector register is two instructions. -/
inductive AsmRegBody where
  /-- `r`: a general register. -/
  | general
  /-- `x`, `w`: the vector class of x86_64 or aarch64 (`AsmIsaModel.vecClass` says which letter the
  target has). -/
  | vec (letter : String)
  /-- `{reg}`. -/
  | pin (name : String)
  deriving BEq, Repr

def AsmRegBody.pin? : AsmRegBody → Option String
  | .pin name => some name
  | _ => none

/-- The register constraint body `body`. -/
def asmRegBody? (body : String) : Option AsmRegBody :=
  if body == "r" then some .general
  else if body == "x" || body == "w" then some (.vec body)
  else if body.startsWith "{" && body.endsWith "}" && body.length > 2 then
    some (.pin ((body.drop 1).dropEnd 1).toString)
  else none

/-- One parsed output constraint. -/
structure AsmOutput where
  /-- `+`: the asm reads the old value too. -/
  readWrite : Bool
  /-- `&`: written before every input is read (cannot share an input's register). -/
  earlyClobber : Bool
  /-- `m`: a memory operand (the pointee itself), not a register. -/
  memory : Bool
  /-- The register's class or name; none for a memory operand. -/
  reg : Option AsmRegBody
  deriving BEq, Repr

/-- The pinned register name of `{reg}`. -/
def AsmOutput.pin (o : AsmOutput) : Option String := o.reg.bind (·.pin?)

/-- Parse an output constraint: `=r`, `=&r`, `={reg}`, `=&{reg}`, `+r`, `+{reg}`, `=m`, `+m`, and
`x` or `w` for `r`. Anything else (`=&m`, `+&r`, `rm`, an immediate class, several alternatives) is
`none`. -/
def parseAsmOutput (c : String) : Option AsmOutput :=
  if c.startsWith "=&" then
    (asmRegBody? (c.drop 2).toString).map fun reg =>
      { readWrite := false, earlyClobber := true, memory := false, reg := some reg }
  else if c.startsWith "=" || c.startsWith "+" then
    let rw := c.startsWith "+"
    let body := (c.drop 1).toString
    if body == "m" then some { readWrite := rw, earlyClobber := false, memory := true, reg := none }
    else (asmRegBody? body).map fun reg =>
      { readWrite := rw, earlyClobber := false, memory := false, reg := some reg }
  else none

/-- Is this output read-write (`+r`, `+{reg}`, `+m`)? -/
def AsmOperand.isReadWrite (o : AsmOperand) : Bool :=
  ((parseAsmOutput o.constraint).map (·.readWrite)).getD false

/-- The lanes (count, bits) of a type whose values fill a 128-bit vector register: a vector of 8-, 16-,
32- or 64-bit integers. Lane 0 is in the lowest bits. -/
def asmVecLanes? (types : Array Ty) (t : TyId) : Option (Nat × Nat) :=
  match types[t]? with
  | some (.vector n child) => match types[child]? with
    | some (.int _ w) => if [8, 16, 32, 64].contains w && n * w == 128 then some (n, w) else none
    | _ => none
  | _ => none

/-- The bits of an operand's type, as the block's function has them; 0 for a type that no register
holds. -/
def asmTyBits (types : Array Ty) (t : TyId) : Nat :=
  match types[t]? with
  | some (.int _ b) => b
  | _ => if (asmVecLanes? types t).isSome then 128 else 0

/-- Does the output need the Lean effect wrapper beyond plain register outputs (a read of the old
value, or a memory operand)? -/
def AsmOutput.isEffect (o : AsmOutput) : Bool := o.readWrite || o.memory

/-! ## Operand names

A template refers to an operand by name, `%[name]` or `%[name:modifier]`. The Zig compiler
resolves the name against the operands' names (`src/codegen/llvm/FuncGen.zig` `airAssembly`,
0.15 to 0.17): `_` names no operand, two operands with one name are an error, and so is a name
that no operand has. Sema does not check them ("we should validate the assembly in Sema"), so
the exported AIR of a program that does not compile can carry such a block. The checker
resolves every reference of every asm block with the same rule (`checkAsmOperandNames`), so an
allowlist entry, which matches the template text, never matches a block whose template names
another operand, and a device event never declares one. -/

/-- The scanner state of `asmTemplateRefs`, the states of the compiler's template rewrite. -/
private inductive AsmRefState where
  | text
  | percent
  /-- Inside `%[`: the name so far, reversed. -/
  | name (rev : List Char)
  /-- After `%[name:`, up to the `]`; `name` for the diagnostic. -/
  | modifier (name : String)

/-- The operand names that a template refers to, in order, read as the compiler reads them:
`%%` is a `%`, `%=` a unique number, `%[name]` and `%[name:modifier]` refer to the operand
`name`, any other `%c` is text. A reference that the template ends inside is an error. -/
def asmTemplateRefs (template : String) : Except String (List String) :=
  let step : AsmRefState × List String → Char → AsmRefState × List String
    | (.text, refs), c => (if c == '%' then .percent else .text, refs)
    | (.percent, refs), c => (if c == '[' then .name [] else .text, refs)
    | (.name rev, refs), c =>
      let name := String.ofList rev.reverse
      if c == ']' then (.text, name :: refs)
      else if c == ':' then (.modifier name, name :: refs)
      else (.name (c :: rev), refs)
    | (.modifier name, refs), c => (if c == ']' then .text else .modifier name, refs)
  match template.toList.foldl step (.text, []) with
  | (.name rev, _) => throw s!"'%[{String.ofList rev.reverse}' is not closed by ']'"
  | (.modifier name, _) => throw s!"'%[{name}:' is not closed by ']'"
  | (_, refs) => pure refs.reverse

/-- The operand (AIR order: outputs, then inputs) that the reference `%[name]` names. -/
def asmOperandIndex (names : Array String) (name : String) : Except String Nat :=
  match names.findIdx? (· == name) with
  | some k => if name != "_" then pure k else unknown
  | none => unknown
where
  unknown : Except String Nat := throw s!"'%[{name}]' names no operand of the block (its operands are named \
    {names.toList}; `_` names none)"

/-- Every operand reference of the template names exactly one operand (`names`, AIR order). -/
def checkAsmOperandNames (template : String) (names : Array String) : Except String Unit := do
  for (n, k) in names.zipIdx do
    if n != "_" && names.findIdx? (· == n) != some k then
      throw s!"two operands of the block are named '{n}'"
  for name in ← asmTemplateRefs template do
    discard <| asmOperandIndex names name

/-- The x86_64 general-purpose register family (0 = `rax` … 15 = `r15`) of a register name, at
any width (`rax`, `eax`, `ax`, `al`, `ah`, `r8`, `r8d`, `r8w`, `r8b`). Clobber names and `{reg}`
pins of one family are the same physical register. -/
def x86RegFamily (name : String) : Option Nat :=
  let legacy : List (List String) := [
    ["rax", "eax", "ax", "al", "ah"], ["rcx", "ecx", "cx", "cl", "ch"],
    ["rdx", "edx", "dx", "dl", "dh"], ["rbx", "ebx", "bx", "bl", "bh"],
    ["rsp", "esp", "sp", "spl"], ["rbp", "ebp", "bp", "bpl"],
    ["rsi", "esi", "si", "sil"], ["rdi", "edi", "di", "dil"]]
  match legacy.findIdx? (·.contains name) with
  | some k => some k
  | none =>
    (List.range 8).findSome? fun k =>
      let r := s!"r{k + 8}"
      if [r, r ++ "d", r ++ "w", r ++ "b"].contains name then some (k + 8) else none

/-- A reviewed asm block whose `"memory"` clobber has no effect on the model state. The whole
block must match: template, volatility, constraint list and clobber set. -/
structure AsmPureEntry where
  name : String
  source : String
  isVolatile : Bool
  constraints : Array String
  clobbers : Array String
  /-- Why the block has no model-visible effect (`docs/premises.md` ASM-03). -/
  reason : String

/-- The reviewed registry of `"memory"`-clobber blocks with no model-visible effect. -/
def asmPureRegistry : Array AsmPureEntry := #[
  { name := "compiler-barrier", source := "", isVolatile := true, constraints := #[],
    clobbers := #["memory"],
    reason := "an empty template executes no instruction: the clobber only stops the compiler \
      from moving memory accesses across it. The model runs accesses in program order, so it \
      has no effect there (it adds no synchronization either: THR/ORD premises are unchanged)." }]

/-- The registry entry that covers this block, if any. -/
def asmPureEntry? (source : String) (isVolatile : Bool) (clobbers : Array String)
    (outputs inputs : Array AsmOperand) : Option AsmPureEntry :=
  let constraints := outputs.map (·.constraint) ++ inputs.map (·.constraint)
  let sameSet (a b : Array String) := a.all b.contains && b.all a.contains
  asmPureRegistry.find? fun e =>
    e.source == source && e.isVolatile == isVolatile && e.constraints == constraints &&
      sameSet e.clobbers clobbers

/-- Does this block lower to the effect form (`airAsmFx_<hash>`, ASM-03): a read-write or memory
output, or a registry-approved `"memory"` clobber? Every other accepted block is register-only
(`airAsm_<hash>`, ASM-01) and keeps its exact earlier lowering. -/
def asmIsEffect (clobbers : Array String) (outputs : Array AsmOperand) : Bool :=
  clobbers.contains "memory" ||
    outputs.any fun o => ((parseAsmOutput o.constraint).map (·.isEffect)).getD false

end Air2Lean
