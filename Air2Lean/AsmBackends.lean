import Air2Lean.AsmIsa
import Air2Lean.Air.Dialect

/-!
# Which backend assembles which modelled instruction (A02, assemble-and-disassemble row)

A defined asm block (`Air2Lean/AsmIsa.lean`) is a theorem about the instructions the translator
decodes from the template (premise ASM-07). The binary holds what the program's *backend*
assembled from the same template, and Zig has two x86_64 assemblers: LLVM's (`stage2_llvm`) and
the self-hosted backend's own encoder (`stage2_x86_64`). They differ: at the baseline CPU the
self-hosted encoder has no encoding for `lzcnt` and `popcnt` (upstream draft 05 of issue #131),
where LLVM assembles them. So the model holds of a binary only where the backend is known to
encode the decoded instruction.

**The family.** Every instruction form of the model (`asmIsaForms`: each `Instr` constructor and
operation, each width, each operand kind: register, memory, immediate) is one *shape*
(`AsmIsaShape`: mnemonic stem, width, operand kinds). `asmIsaInstances` renders each form as
templates, the way a program writes them: register operands through `%[name]` with an `r`
constraint, pinned to each general register but `rsp`, and as `%%reg`; with and without the AT&T
size suffix; immediates at the ends of the encodable range. Each instance is decoded by the
translator's own decoder (`asmIsaBlock`), which must give back the form's instruction.

**The evidence.** `tests/roadmap/asm-semantics/check-assembler.py` compiles every instance with
each backend and Zig version, at the CPUs of both modes below, disassembles the object
(`llvm-objdump`) and compares each instruction with the decoded one: mnemonic and width, the
registers (a pinned one exactly; an `r` operand at the operand's width, the same register for the
same operand), memory operands and immediate values. A shape is qualified for a (version,
backend, mode) when every instance of the shape compiles and matches.

**The table** (`asmBackendTable`) is that result, committed; the script fails when the probe and
the table differ in either direction. The CPU mode: `has` where the program's CPU
(`profile.features`) has the instruction's features (`Air2Lean/AsmFeatures.lean`; probed at the
baseline CPU plus those features, and at `x86_64_v4`), `lacks` where only
`--assume-asm-cpu-features` admits them (premise ASM-09; probed at the baseline CPU).

**The rule** (`checkAsmIsaBackend`, run by `Check.lean` on every decoded block): an instruction
whose shape the table does not qualify for the program's Zig version, backend and CPU mode is
rejected. Fail closed: a backend without probe rows (`stage2_c`, a legacy profile's unverified
backend) qualifies nothing.

What the probe does not show: the CPU features beyond the instruction's own are those of the
two probed CPUs, not every CPU; an encoder that picked another encoding of the same instruction
(register, memory, immediate forms of one mnemonic and operand size) is the same instruction to
the model, which is keyed by the instruction, not by the encoding.
-/

namespace Air2Lean

open Zig.Isa.X86

/-! ## The family -/

def asmIsaWidths : List Width := [.w8, .w16, .w32, .w64]

def asmIsaBinOps : List BinOp := [.mov, .add, .sub, .and, .or, .xor]
def asmIsaUnOps : List UnOp := [.inc, .dec, .neg, .not, .bswap]
def asmIsaCntOps : List CntOp := [.lzcnt, .tzcnt, .popcnt, .bsr, .bsf]

/-- The lists are complete: a new operation of the model is in the family or this fails. -/
theorem asmIsaBinOps_complete (op : BinOp) : op ∈ asmIsaBinOps := by cases op <;> decide
theorem asmIsaUnOps_complete (op : UnOp) : op ∈ asmIsaUnOps := by cases op <;> decide
theorem asmIsaCntOps_complete (op : CntOp) : op ∈ asmIsaCntOps := by cases op <;> decide
theorem asmIsaWidths_complete (w : Width) : w ∈ asmIsaWidths := by cases w <;> decide

/-- The mnemonic without size suffix, as `asmIsaInstr` decodes it. -/
def isaStem : Instr → String
  | .bin op .. => match op with
    | .mov => "mov" | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
  | .un op .. => match op with
    | .inc => "inc" | .dec => "dec" | .neg => "neg" | .not => "not" | .bswap => "bswap"
  | .cnt op .. => match op with
    | .lzcnt => "lzcnt" | .tzcnt => "tzcnt" | .popcnt => "popcnt" | .bsr => "bsr" | .bsf => "bsf"
  | .xchg .. => "xchg"
  | .div .. => "div"

def isaInstrWidth : Instr → Width
  | .bin _ w .. | .un _ w _ | .cnt _ w .. | .xchg w .. | .div w _ => w

/-- The operands the template spells, in AT&T order (source first). `div`'s `rax`/`rdx` are
implicit. -/
def isaExplicit : Instr → List Src
  | .bin _ _ src dst => [src, .loc dst]
  | .un _ _ dst => [.loc dst]
  | .cnt _ _ src dst => [.loc src, .loc dst]
  | .xchg _ a b => [.loc a, .loc b]
  | .div _ src => [.loc src]

/-- The instruction with each location and immediate replaced. -/
def isaMap (f : Loc → Loc) (g : BitVec 64 → BitVec 64) : Instr → Instr
  | .bin op w src dst =>
    .bin op w (match src with | .loc l => .loc (f l) | .imm v => .imm (g v)) (f dst)
  | .un op w dst => .un op w (f dst)
  | .cnt op w src dst => .cnt op w (f src) (f dst)
  | .xchg w a b => .xchg w (f a) (f b)
  | .div w src => .div w (f src)

/-- What the assembler sees of an operand the template spells. -/
inductive AsmIsaKind where
  | reg
  | mem
  | imm
  deriving DecidableEq, Repr

def AsmIsaKind.letter : AsmIsaKind → String
  | .reg => "r"
  | .mem => "m"
  | .imm => "i"

def AsmIsaKind.ofSrc : Src → AsmIsaKind
  | .imm _ => .imm
  | .loc (.mem _) => .mem
  | .loc _ => .reg

/-- An instruction form, independent of the registers and values: what the table qualifies. -/
structure AsmIsaShape where
  stem : String
  width : Width
  kinds : List AsmIsaKind
  deriving DecidableEq, Repr

/-- `add.32.rm`: stem, width, operand kinds in AT&T order. -/
def AsmIsaShape.key (s : AsmIsaShape) : String :=
  s!"{s.stem}.{s.width.bits}.{String.join (s.kinds.map (·.letter))}"

def isaShape (i : Instr) : AsmIsaShape :=
  { stem := isaStem i, width := isaInstrWidth i, kinds := (isaExplicit i).map AsmIsaKind.ofSrc }

/-- Every form of the model: operand slot `j` of kind register is `.vreg j`, of kind memory
`.mem j`, an immediate `.imm 0`; only the forms that exist (`Instr.encodable`). -/
def asmIsaForms : List Instr :=
  let locs (j : Nat) : List Loc := [.vreg j, .mem j]
  let srcs : List Src := (locs 0).map .loc ++ [.imm 0]
  (asmIsaWidths.flatMap fun w =>
    (asmIsaBinOps.flatMap fun op => srcs.flatMap fun s => (locs 1).map (Instr.bin op w s)) ++
    (asmIsaUnOps.flatMap fun op => (locs 0).map (Instr.un op w)) ++
    (asmIsaCntOps.flatMap fun op =>
      (locs 0).flatMap fun s => (locs 1).map (Instr.cnt op w s)) ++
    ((locs 0).flatMap fun a => (locs 1).map (Instr.xchg w a)) ++
    ((locs 0).map (Instr.div w))).filter Instr.encodable

def asmIsaShapes : List AsmIsaShape := asmIsaForms.map isaShape

/-! ## Instances -/

/-- The name of general register `r` at width `w` (`x86Gpr?`'s inverse). -/
def x86GprName (r : Fin 16) (w : Width) : String :=
  let legacy : Width → List String
    | .w64 => ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"]
    | .w32 => ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"]
    | .w16 => ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"]
    | .w8 => ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"]
  match (legacy w)[r.val]? with
  | some name => name
  | none => s!"r{r.val}" ++ match w with | .w64 => "" | .w32 => "d" | .w16 => "w" | .w8 => "b"

def x86SizeSuffix : Width → String
  | .w8 => "b" | .w16 => "w" | .w32 => "l" | .w64 => "q"

/-- The registers a register operand may get: all but `rsp`. -/
def asmIsaProbeRegs : List (Fin 16) := (List.finRange 16).filter (·.val != 4)

/-- The immediates probed at width `w`: the ends of what `asmIsaImmFits` admits, and around 0. -/
def asmIsaProbeImms : Width → List Int
  | .w8 => [-128, -1, 0, 1, 127, 255]
  | .w16 => [-32768, -1, 0, 1, 32767, 65535]
  | .w32 => [-2147483648, -1, 0, 1, 2147483647, 4294967295]
  | .w64 => [-2147483648, -1, 0, 1, 2147483647]

/-- How one instance spells its form. -/
structure AsmIsaVariant where
  /-- Register slot `j` gets `asmIsaProbeRegs[(rot + 5 j) % 15]` (distinct for the two
  slots); immediates rotate too. -/
  rot : Nat
  /-- Register slots pinned (`{reg}`), else an `r` constraint the compiler allocates. -/
  pinned : Bool
  /-- A pinned register slot spelt `%%reg` (else `%[name]`). -/
  literal : Bool
  /-- The AT&T size suffix (always present where no register slot gives the width). -/
  suffix : Bool

/-- Over the instances of a form, each register slot gets every register of
`asmIsaProbeRegs` both as `%[name]` and as `%%reg`, and an `r` constraint with and without the
suffix; the suffix alternates. -/
def asmIsaVariants : List AsmIsaVariant :=
  let n := asmIsaProbeRegs.length
  ((List.range n).flatMap fun rot =>
    [false, true].map fun literal => { rot, pinned := true, literal, suffix := rot % 2 == 0 }) ++
  [false, true].map fun suffix => { rot := 0, pinned := false, literal := false, suffix }

/-- One operand of an instance. -/
structure AsmIsaProbeOperand where
  name : String
  constraint : String
  bits : Nat
  deriving Repr

/-- The disassembly an instance must give: the mnemonic with its size suffix and the operands
in AT&T order. -/
inductive AsmIsaExpectArg where
  | reg (name : String)
  /-- An `r` operand: some general register at `bits`, the same for the same operand. -/
  | vreg (k : Nat) (bits : Nat)
  | mem (k : Nat)
  /-- The immediate as an unsigned value of the width. -/
  | imm (v : Nat)

structure AsmIsaInstance where
  form : Instr
  shape : AsmIsaShape
  /-- The template has a register operand and it is pinned (else `r`, which the compiler
  allocates, or no register operand). -/
  pinned : Bool
  template : String
  outputs : List AsmIsaProbeOperand
  inputs : List AsmIsaProbeOperand
  mnemonic : String
  expect : List AsmIsaExpectArg
  /-- `xchg`: the assembler may print the operands in either order. -/
  commutative : Bool

/-- The instance of `form` (from `asmIsaForms`) in spelling `v`, decoded back by `asmIsaBlock`:
an error when the decoder does not give the instruction the instance was rendered from. -/
def asmIsaInstance (form : Instr) (v : AsmIsaVariant) : Except String AsmIsaInstance := do
  let regs := asmIsaProbeRegs
  let regAt (j : Nat) : Fin 16 := regs[(v.rot + 5 * j) % regs.length]!
  let w := isaInstrWidth form
  let stem := isaStem form
  let imms := asmIsaProbeImms w
  let imm : BitVec 64 := BitVec.ofInt 64 (imms[v.rot % imms.length]!)
  -- Stand-ins: register slot `j` is its register when pinned, else `.vreg j` (an `r` operand);
  -- memory slot `j` is `.mem (100 + j)`.
  let stand := isaMap (fun
    | .vreg j => if v.pinned then .reg (regAt j) else .vreg j
    | .mem j => .mem (100 + j)
    | l => l) (fun _ => imm) form
  let explicit := isaExplicit stand
  let hasRegSlot := explicit.any fun | .loc (.mem _) | .imm _ => false | _ => true
  -- The operands: one per location, outputs (written) first, in order of appearance.
  let foot := stand.reads ++ stand.writes
  let locs := ((explicit.filterMap fun | .loc l => some l | _ => none) ++
    foot.map (·.1)).eraseDups
  -- An operand's type is as wide as the widest access (`divb`'s `ax`).
  let widthOf (l : Loc) : Width :=
    (foot.filter (·.1 == l)).foldl (fun acc (_, x) => if x.bits > acc.bits then x else acc) w
  -- With a memory operand, a write-only register output is early-clobber: its register may not
  -- hold the memory operand's address (`Block.check`'s stale address). A read-write output
  -- cannot be (`+&` is outside the subset), so `xchg` of a register and memory has no
  -- declaration the decoder accepts: its instances are errors of the footprint check.
  let hasMem := explicit.any fun | .loc (.mem _) => true | _ => false
  let written := locs.filter fun l => stand.writes.any (·.1 == l)
  let readOnly := locs.filter fun l => !written.contains l
  let ordered := written ++ readOnly
  let indexOf (l : Loc) : Nat := ordered.idxOf l
  let body : Loc → String
    | .mem _ => "m"
    | .reg r => "{" ++ x86GprName r .w64 ++ "}"
    | .vreg _ => "r"
  let operand (l : Loc) (pre : String) : AsmIsaProbeOperand :=
    { name := s!"o{indexOf l}", constraint := pre ++ body l, bits := (widthOf l).bits }
  let outputs := written.map fun l =>
    if stand.reads.any (·.1 == l) then operand l "+"
    else operand l (if hasMem && !l.isMem then "=&" else "=")
  let inputs := readOnly.map (operand · "")
  -- What the decoder gives for each location.
  let final (l : Loc) : Loc := match l with
    | .mem _ => .mem (indexOf l)
    | .vreg _ => .vreg (indexOf l)
    | l => l
  let expected := isaMap final id stand
  let spell : Src → String
    | .imm _ => s!"${imms[v.rot % imms.length]!}"
    -- `%[name]` prints the register at the operand's type width; where that is not the
    -- slot's width (`divb %al`, whose `rax` operand is 16 bits), only `%%reg` spells it.
    | .loc (.reg r) =>
      if v.literal || widthOf (.reg r) != w then s!"%%{x86GprName r w}"
      else s!"%[o{indexOf (.reg r)}]"
    | .loc l => s!"%[o{indexOf l}]"
  let suffixed := v.suffix || !hasRegSlot
  let mnemonic := stem ++ x86SizeSuffix w
  let template := (if suffixed then mnemonic else stem) ++ " " ++
    ", ".intercalate (explicit.map spell)
  let asOperand (o : AsmIsaProbeOperand) : AsmOperand :=
    { constraint := o.constraint, name := o.name, ref := none }
  let block ← (asmIsaBlock "x86_64" template (outputs.map asOperand).toArray
      (inputs.map asOperand).toArray (outputs.map (·.bits)).toArray (inputs.map (·.bits)).toArray
      #[] []).mapError fun e => s!"'{template}': {e.message}"
  unless block.instrs == [expected] do
    throw s!"'{template}' decodes to {repr block.instrs}, not {repr expected}"
  let expectArg : Src → AsmIsaExpectArg
    | .imm x => .imm (x.setWidth w.bits).toNat
    | .loc (.reg r) => .reg (x86GprName r w)
    | .loc (.vreg k) => .vreg k w.bits
    | .loc (.mem k) => .mem k
  pure { form, shape := isaShape form, pinned := v.pinned && hasRegSlot, template, outputs,
         inputs, mnemonic,
         expect := (isaExplicit expected).map expectArg, commutative := stem == "xchg" }

/-- Every instance of every form, with the form's shape. -/
def asmIsaInstances : List (AsmIsaShape × Except String AsmIsaInstance) :=
  asmIsaForms.flatMap fun form => asmIsaVariants.map fun v => (isaShape form, asmIsaInstance form v)

/-! ## The table -/

/-- Does the program's CPU have the instruction's features (`Air2Lean/AsmFeatures.lean`)? -/
inductive AsmCpuMode where
  /-- `profile.features` lists them (an instruction without features always). -/
  | has
  /-- Only `--assume-asm-cpu-features` admits them (premise ASM-09): the compiler targeted a CPU
  without them. -/
  | lacks
  deriving DecidableEq, Repr

def AsmCpuMode.name : AsmCpuMode → String
  | .has => "has"
  | .lacks => "lacks"

/-- The CPU features of a stem (`asmFeatureRow?`; none for a stem outside the table). -/
def asmIsaStemFeatures (stem : String) : Option (List String) :=
  (asmFeatureRow? "x86_64" stem).map (·.2.features)

def asmCpuMode (features : Array String) (stem : String) : AsmCpuMode :=
  match asmIsaStemFeatures stem with
  | some fs => if fs.all features.contains then .has else .lacks
  | none => .lacks

/-- The shapes of `stems` at `widths` with operand kinds `kinds`, qualified for `backend` at
`versions` in CPU mode `mode`. -/
structure AsmBackendRow where
  backend : String
  versions : List ZigVersion
  mode : AsmCpuMode
  stems : List String
  widths : List Width := asmIsaWidths
  kinds : List (List AsmIsaKind)

/-- The probe's result (module comment; `tests/roadmap/asm-semantics/check-assembler.py` checks
that it is exactly what the probe shows). -/
def asmBackendTable : List AsmBackendRow := []

def asmIsaQualified (version : ZigVersion) (backend : String) (mode : AsmCpuMode)
    (s : AsmIsaShape) : Bool :=
  asmBackendTable.any fun row =>
    row.backend == backend && row.versions.contains version && row.mode == mode &&
      row.stems.contains s.stem && row.widths.contains s.width && row.kinds.contains s.kinds

/-- The rule (module comment): every instruction of a decoded block is qualified for the
program's backend. `dialect` is `none` for a function without a profile: nothing qualifies. -/
def checkAsmIsaBackend (dialect : Option Dialect) (block : Block) : Except String Unit := do
  for (i, n) in block.instrs.zipIdx do
    let s := isaShape i
    let (version, backend, mode) := match dialect with
      | some d => (some d.version, d.backend, asmCpuMode d.features s.stem)
      | none => (none, "unknown", .lacks)
    unless version.any (asmIsaQualified · backend mode s) do
      throw s!"instruction {n} ({s.key}) is not qualified for the backend '{backend}' of Zig \
        {(version.map toString).getD "unknown"} on a CPU that {mode.name} its features: no \
        assemble-and-disassemble probe shows that this backend encodes it as the instruction \
        the model decodes (Air2Lean/AsmBackends.lean, \
        tests/roadmap/asm-semantics/check-assembler.py)"

end Air2Lean
