import Air2Lean.AsmIsaBlock
import Air2Lean.Air.Dialect

/-!
# Which backend assembles which modelled instruction (A02, assemble-and-disassemble row)

A defined asm block (`Air2Lean/AsmIsa.lean`) is a theorem about the instructions the translator
decodes from the template (premise ASM-07). The binary holds what the program's *backend*
assembled from the same template, and Zig has two assemblers for each architecture. On x86_64: LLVM's (`stage2_llvm`) and
the self-hosted backend's own encoder (`stage2_x86_64`). They differ: at the baseline CPU the
self-hosted encoder has no encoding for `lzcnt` and `popcnt` (upstream draft 05 of issue #131),
where LLVM assembles them. So the model holds of a binary only where the backend is known to
encode the decoded instruction.

**The family.** Every instruction form of the model (`asmIsaForms` and, for the vector instructions,
whose operands have the class `x` and no suffix, `asmIsaVecForms`: each `Instr` constructor and
operation, each width, each operand kind: register, memory, immediate) is rendered by
`asmIsaInstances` as templates, the way a program writes them: each register operand spelt as
`%[name]` with an `r` constraint, as `%[name]` pinned to a register (`{reg}`, every general
register but `rsp`, the pin's name at each width), and as `%%reg`; with and without the AT&T size
suffix; immediates at the ends of the encodable range. Each instance is decoded by the
translator's own decoder (`asmIsaBlock`), which must give back the form's instruction. The
*shape* (`AsmIsaShape`) is what the rule can see of a block: mnemonic stem, width, whether the
suffix is written, and each operand's spelling (`AsmIsaKind`: `r`, pinned, `%%` naming an operand,
`%%` naming a clobber, memory, immediate). The distinction matters because a clobbered register
must stay free of compiler-assigned operands and their addresses. A backend can assemble one spelling of an
instruction right and another wrong (below).

**The evidence.** `tests/roadmap/asm-semantics/check-assembler.py` compiles every instance with
each backend and Zig version, at the CPUs of both modes below, disassembles the object
(`llvm-objdump`) and compares each instruction with the decoded one: mnemonic and width, the
registers (a pinned or named one exactly; an `r` operand any register of the operand's width, the
same one for the same operand, distinct from the other operands' registers unless the operand is
an input tied to an output), memory operands and immediate values. Each instance either matches,
mismatches (the backend produced another instruction: a miscompile), or is refused (a compile
error; no binary exists, so it cannot contradict the model). A shape is qualified for a (version,
backend, mode) when no instance mismatches and an instance matches at every probed CPU of the
mode.

**The table** (`asmBackendTable`) is that result, committed; the script fails when the probe and
the table differ in either direction. The CPU mode: `has` where the program's CPU
(`profile.features`) has the instruction's features (`Air2Lean/AsmFeatures.lean`; probed at the
baseline CPU plus those features, and at `x86_64_v4`), `lacks` where only
`--assume-asm-cpu-features` admits them (premise ASM-09; probed at the baseline CPU).

**The rule** (`checkAsmIsaBackend`, run by `Check.lean` on every decoded block): an instruction
whose shape the table does not qualify for the program's Zig version, backend and CPU mode is
rejected. Fail closed: a backend without probe rows (`stage2_c`, a legacy profile's unverified
backend) qualifies nothing.

**aarch64.** The rule and the table are the same; the family and its probe are
`tests/roadmap/asm-semantics/A64Probe.lean`, which runs each instance on the CPU instead of
disassembling it.

What the probes do not show: the CPU features beyond the instruction's own are those of the
two probed CPUs, not every CPU; an encoder that picked another encoding of the same instruction
(register, memory, immediate forms of one mnemonic and operand size) is the same instruction to
the model, which is keyed by the instruction, not by the encoding.
-/

namespace Air2Lean

open Zig.Isa hiding Block Fault
open Zig.Isa.X86

/-! ## The family -/

/-- The widths of a general register: no instruction of the family has a 128-bit operand
(`Instr.encodable`). -/
def asmIsaWidths : List Width := [.w8, .w16, .w32, .w64]

def asmIsaBinOps : List BinOp := [.mov, .add, .sub, .and, .or, .xor]
def asmIsaUnOps : List UnOp := [.inc, .dec, .neg, .not, .bswap]
def asmIsaCntOps : List CntOp := [.lzcnt, .tzcnt, .popcnt, .bsr, .bsf]

/-- The lists are complete: a new operation of the model is in the family or this fails. -/
theorem asmIsaBinOps_complete (op : BinOp) : op ∈ asmIsaBinOps := by cases op <;> decide
theorem asmIsaUnOps_complete (op : UnOp) : op ∈ asmIsaUnOps := by cases op <;> decide
theorem asmIsaCntOps_complete (op : CntOp) : op ∈ asmIsaCntOps := by cases op <;> decide
theorem asmIsaWidths_complete (w : Width) (h : w ≠ .w128) : w ∈ asmIsaWidths := by
  cases w <;> first | decide | exact absurd rfl h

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
  | .vec op vex .. => (if vex then "v" else "") ++ x86VecStem op

/-- The operands the template spells, in AT&T order (source first). `div`'s `rax`/`rdx` and
`sha256rnds2`'s `xmm0` are implicit. -/
def isaExplicit : Instr → List Src
  | .bin _ _ src dst => [src, .loc dst]
  | .un _ _ dst => [.loc dst]
  | .cnt _ _ src dst => [.loc src, .loc dst]
  | .xchg _ a b => [.loc a, .loc b]
  | .div _ src => [.loc src]
  | .vec op vex src2 src1 dst =>
    ((x86VecImm? op).toList.map fun n => .imm (n.setWidth 64)) ++ [.loc src2] ++
      (if vex then [.loc src1] else []) ++ [.loc dst]

/-- Is the instruction with its first two operands (AT&T) exchanged the same? `xchg`, and `vpaddd`
(`X86.paddd_comm`), whose sources LLVM exchanges when that gives a shorter encoding. The two-operand
`paddd` has its destination there. -/
def isaCommutes : Instr → Bool
  | .xchg .. | .vec .paddd true .. => true
  | _ => false

/-- The instruction with each location and immediate replaced. -/
def isaMap (f : Loc Reg → Loc Reg) (g : BitVec 64 → BitVec 64) : Instr → Instr
  | .bin op w src dst =>
    .bin op w (match src with | .loc l => .loc (f l) | .imm v => .imm (g v)) (f dst)
  | .un op w dst => .un op w (f dst)
  | .cnt op w src dst => .cnt op w (f src) (f dst)
  | .xchg w a b => .xchg w (f a) (f b)
  | .div w src => .div w (f src)
  | .vec op vex src2 src1 dst =>
    let op := match op with
      | .palignr n => .palignr ((g (n.setWidth 64)).setWidth 8)
      | op => op
    .vec op vex (f src2) (f src1) (f dst)

/-- An instruction as the template spells it, independent of the registers and values: what
the table qualifies. -/
structure AsmIsaShape where
  stem : String
  width : Width
  /-- The mnemonic carries the AT&T size suffix (never on aarch64). -/
  suffix : Bool
  /-- The operands in the order of the statement. -/
  kinds : List AsmIsaKind
  deriving DecidableEq, Repr

/-- The AT&T suffix of a general register width; an instruction on vector registers has none. -/
def x86SizeSuffix : Width → String
  | .w8 => "b" | .w16 => "w" | .w32 => "l" | .w64 => "q" | .w128 => ""

/-- `addl.32.pr`: the mnemonic as spelt, the width, the operand kinds in AT&T order. -/
def AsmIsaShape.key (s : AsmIsaShape) : String :=
  let mnemonic := s.stem ++ if s.suffix then x86SizeSuffix s.width else ""
  s!"{mnemonic}.{s.width.bits}.{String.join (s.kinds.map (·.letter))}"

/-- The shape of each instruction of a decoded block (`block`, from `asmIsaBlock` on the same
template and operands), on any architecture: its width from the decoded instruction, the stem,
the suffix and the operand kinds from the template's statement and the operand locations. -/
def asmIsaShapesOf (a : AsmIsaArch) (source : String) (outputs inputs : Array AsmOperand)
    (block : Zig.Isa.Block a.I a.R) : Except String (List AsmIsaShape) := do
  let stmts ← asmTemplateStmts (toString a) source
  -- The names of the pinned registers were checked against the operands' widths.
  let locs ← (asmIsaLocsOf a.model outputs inputs none).mapError (·.message)
  let names := (outputs ++ inputs).map (·.name)
  unless stmts.length == block.instrs.length do
    throw "the template's statements are not the decoded instructions"
  (stmts.zip block.instrs).mapM fun (s, i) => do
    pure { stem := s.stem, width := a.model.width i, suffix := s.mnemonic != s.stem,
           kinds := ← s.operands.mapM (a.model.kind names locs) }

/-- Every form of the general-register instructions: operand slot `j` of kind register is `.vreg j`, of
kind memory `.mem j`, an immediate `.imm 0`; only the forms that exist (`Instr.encodable`). -/
def asmIsaForms : List Instr :=
  let locs (j : Nat) : List (Loc Reg) := [.vreg j, .mem j]
  let srcs : List Src := (locs 0).map .loc ++ [.imm 0]
  (asmIsaWidths.flatMap fun w =>
    (asmIsaBinOps.flatMap fun op => srcs.flatMap fun s => (locs 1).map (Instr.bin op w s)) ++
    (asmIsaUnOps.flatMap fun op => (locs 0).map (Instr.un op w)) ++
    (asmIsaCntOps.flatMap fun op =>
      (locs 0).flatMap fun s => (locs 1).map (Instr.cnt op w s)) ++
    ((locs 0).flatMap fun a => (locs 1).map (Instr.xchg w a)) ++
    ((locs 0).map (Instr.div w))).filter Instr.encodable

/-- Every form of the vector instructions, as `asmIsaForms`: a register slot is `.vec j`. -/
def asmIsaVecForms : List Instr :=
  ((x86VecOps 0).flatMap fun op =>
    [Instr.vec op false (.vec 0) (.vec 1) (.vec 1), .vec op true (.vec 0) (.vec 1) (.vec 2)]).filter
      Instr.encodable

/-! ## Instances -/

/-- The name of register `r` at width `w` (`x86Gpr?`'s and `x86Xmm?`'s inverse). A general register
has no name at 128 bits. -/
def x86RegNameAt : Reg → Width → String
  | .xmm r, _ => s!"xmm{r.val}"
  | .gpr r, w =>
    let legacy : Width → List String
      | .w64 => ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"]
      | .w32 => ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"]
      | .w16 => ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"]
      | .w8 => ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"]
      | .w128 => []
    match (legacy w)[r.val]? with
    | some name => name
    | none => s!"r{r.val}" ++ match w with
      | .w64 => "" | .w32 => "d" | .w16 => "w" | .w8 => "b" | .w128 => "?"

/-- The registers a general-register operand may get: all but `rsp`. -/
def asmIsaProbeRegs : List Reg := ((List.finRange 16).filter (·.val != 4)).map .gpr

/-- The registers a vector operand of `form` may get: all, but for `sha256rnds2` not `xmm0`, which is an
operand of its own there. -/
def asmIsaProbeVecRegs : Instr → List Reg
  | .vec .sha256rnds2 .. => ((List.finRange 16).filter (·.val != 0)).map .xmm
  | _ => (List.finRange 16).map .xmm

/-- The registers of a form's operands: a vector instruction has no general one. -/
def asmIsaFormRegs (form : Instr) : List Reg :=
  match form with
  | .vec .. => asmIsaProbeVecRegs form
  | _ => asmIsaProbeRegs

/-- The width of a form's immediate: the operand size, but 8 bits in a vector instruction. -/
def isaImmWidth : Instr → Width
  | .vec .. => .w8
  | form => isaInstrWidth form

/-- The immediates probed at width `w`: the ends of what `asmIsaImmFits` admits, and around 0. -/
def asmIsaProbeImms : Width → List Int
  | .w8 => [-128, -1, 0, 1, 127, 255]
  | .w16 => [-32768, -1, 0, 1, 32767, 65535]
  | .w32 => [-2147483648, -1, 0, 1, 2147483647, 4294967295]
  | .w64 => [-2147483648, -1, 0, 1, 2147483647]
  | .w128 => []

/-- How one instance spells its form. -/
structure AsmIsaVariant where
  /-- A pinned or named register slot `j` gets the register `(rot + 5 j) % n` of the `n` of
  `asmIsaFormRegs` (distinct for the slots), a general pin is spelt at width `asmIsaWidths[rot % 4]`
  (`{rdi}`, `{edi}`, …);
  immediates rotate too. -/
  rot : Nat
  /-- The spelling of register slot `j` (`.reg`, `.pin`, `.lit` or `.clob`), by slot number. -/
  spell : Nat → AsmIsaKind
  /-- The AT&T size suffix (always present where no register slot gives the width). -/
  suffix : Bool

/-- The register slots of a form (`.vreg j` and `.vec j` operands). -/
def asmIsaRegSlots (form : Instr) : List Nat :=
  (isaExplicit form).filterMap fun | .loc (.vreg j) | .loc (.vec j) => some j | _ => none

/-- The spellings of a form: each register slot of its class (`r`, `x`), pinned, named operand or named clobber,
with and without the suffix (a vector instruction has none); a spelling with a pinned or named slot at every
rotation (each slot gets every register of `asmIsaFormRegs`), one with an immediate at every probed value. -/
def asmIsaVariants (form : Instr) : List AsmIsaVariant :=
  let slots := asmIsaRegSlots form
  let spellings : List (List AsmIsaKind) :=
    slots.foldr (fun _ acc =>
      [AsmIsaKind.reg, .pin, .lit, .clob].flatMap fun k => acc.map (k :: ·)) [[]]
  let hasImm := (isaExplicit form).any fun | .imm _ => true | _ => false
  spellings.flatMap fun spelling =>
    let spell (j : Nat) : AsmIsaKind := (spelling[slots.idxOf j]?).getD .reg
    let rots := if spelling.any (· != .reg) then (asmIsaFormRegs form).length
      else if hasImm then (asmIsaProbeImms (isaImmWidth form)).length else 1
    let suffixes := if isaInstrWidth form == .w128 then [false] else
      if slots.isEmpty then [true] else [false, true]
    suffixes.flatMap fun suffix =>
      (List.range rots).map fun rot => { rot, spell, suffix }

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
  /-- An operand of a register class: some register of it at `bits`, the same for the same
  operand. -/
  | vreg (k : Nat) (bits : Nat)
  | mem (k : Nat)
  /-- The immediate as an unsigned value of `bits` bits. -/
  | imm (v bits : Nat)

structure AsmIsaInstance where
  shape : AsmIsaShape
  template : String
  outputs : List AsmIsaProbeOperand
  inputs : List AsmIsaProbeOperand
  /-- The clobbered registers (64-bit names). -/
  clobbers : List String
  /-- The clobbered registers the template zeroes before the instruction (`xorl %%ecx, %%ecx`,
  32-bit names), in order. -/
  zeroed : List String
  mnemonic : String
  expect : List AsmIsaExpectArg
  /-- The assembler may exchange the first two operands (`isaCommutes`). -/
  commutative : Bool

/-- The instance of `form` (from `asmIsaForms` or `asmIsaVecForms`) in spelling `v`, decoded back by
`asmIsaBlock`: an error when the decoder does not give the instruction the instance was rendered from. -/
def asmIsaInstance (form : Instr) (v : AsmIsaVariant) : Except String AsmIsaInstance := do
  let regs := asmIsaFormRegs form
  let regAt (j : Nat) : Reg := (regs[(v.rot + 5 * j) % regs.length]?).getD (.gpr 0)
  let w := isaInstrWidth form
  let stem := isaStem form
  let imms := asmIsaProbeImms (isaImmWidth form)
  let immValue : Int := (imms[v.rot % imms.length]?).getD 0
  let imm : BitVec 64 := BitVec.ofInt 64 immValue
  -- Stand-ins: register slot `j` is its register when pinned or named, else `.vreg j` or `.vec j` (an
  -- operand of the register class); memory slot `j` is `.mem (100 + j)`.
  let stand := isaMap (fun
    | .vreg j => if v.spell j == .reg then .vreg j else .reg (regAt j)
    | .vec j => if v.spell j == .reg then .vec j else .reg (regAt j)
    | .mem j => .mem (100 + j)
    | l => l) (fun _ => imm) form
  let explicit := isaExplicit stand
  let hasRegSlot := !(asmIsaRegSlots form).isEmpty
  let named (r : Reg) : Bool :=
    (asmIsaRegSlots form).any fun j => (v.spell j == .lit || v.spell j == .clob) && regAt j == r
  -- A clobbered slot's register is no operand; one the instruction reads is zeroed first
  -- (`xorl %%ecx, %%ecx`), the only way a block defines a register that is not an input. The model has
  -- no such instruction for a vector register: a block that reads a clobbered one is not declarable.
  let clobbered := ((asmIsaRegSlots form).filterMap fun j =>
    if v.spell j == .clob then some (regAt j) else none).eraseDups
  let foot := stand.reads ++ stand.writes
  let zeroed := clobbered.filter fun r => isGeneral (.reg r) && stand.reads.any (·.1 == .reg r)
  let pre : List Instr := zeroed.map fun r => .bin .xor .w32 (.loc (.reg r)) (.reg r)
  let pinWidth := asmIsaWidths[v.rot % 4]!
  -- The operands: one per location but the clobbered registers, outputs (written) first, in
  -- order of appearance.
  let locs := (((explicit.filterMap fun | .loc l => some l | _ => none) ++
    foot.map (·.1)).eraseDups).filter fun
      | .reg r => !clobbered.contains r
      | _ => true
  -- An operand's type is as wide as the widest access (`divb`'s `ax`).
  let widthOf (l : Loc Reg) : Width :=
    (foot.filter (·.1 == l)).foldl (fun acc (_, x) => if x.bits > acc.bits then x else acc) w
  -- With a memory operand, a write-only register output is early-clobber: its register may not
  -- hold the memory operand's address (`Block.check`'s stale address). A read-write output
  -- cannot be (`+&` is outside the subset), so `xchg` of a register and memory has no
  -- declaration the decoder accepts: its instances are errors of the footprint check.
  let hasMem := explicit.any fun | .loc (.mem _) => true | _ => false
  let written := locs.filter fun l => stand.writes.any (·.1 == l)
  let readOnly := locs.filter fun l => !written.contains l
  let ordered := written ++ readOnly
  let indexOf (l : Loc Reg) : Nat := ordered.idxOf l
  let body : Loc Reg → String
    | .mem _ => "m"
    | .reg r => "{" ++ x86RegNameAt r pinWidth ++ "}"
    | .vreg _ => "r"
    | .vec _ => "x"
  let operand (l : Loc Reg) (pre : String) : AsmIsaProbeOperand :=
    { name := s!"o{indexOf l}", constraint := pre ++ body l, bits := (widthOf l).bits }
  let outputs := written.map fun l =>
    if stand.reads.any (·.1 == l) then operand l "+"
    else operand l (if hasMem && !l.isMem then "=&" else "=")
  let inputs := readOnly.map (operand · "")
  -- What the decoder gives for each location.
  let final (l : Loc Reg) : Loc Reg := match l with
    | .mem _ => .mem (indexOf l)
    | .vreg _ => .vreg (indexOf l)
    | .vec _ => .vec (indexOf l)
    | l => l
  let expected := isaMap final id stand
  let spell : Src → String
    | .imm _ => s!"${immValue}"
    -- `%[name]` prints the register at the operand's type width; where that is not the
    -- slot's width (`divb %al`, whose `rax` operand is 16 bits), only `%%reg` spells it.
    | .loc (.reg r) =>
      if named r || widthOf (.reg r) != w then s!"%%{x86RegNameAt r w}"
      else s!"%[o{indexOf (.reg r)}]"
    | .loc l => s!"%[o{indexOf l}]"
  let suffixed := v.suffix || !hasRegSlot
  let mnemonic := stem ++ x86SizeSuffix w
  let template := "\n".intercalate (zeroed.map (fun r =>
      let e := x86RegNameAt r .w32
      s!"xorl %%{e}, %%{e}") ++
    [(if suffixed then mnemonic else stem) ++ " " ++ ", ".intercalate (explicit.map spell)])
  let asOperand (o : AsmIsaProbeOperand) : AsmOperand :=
    { constraint := o.constraint, name := o.name, ref := none }
  let clobbers := clobbered.map (x86RegNameAt · .w64)
  let .regs .x86_64 block ← (asmIsaBlock "x86_64" template (outputs.map asOperand).toArray
      (inputs.map asOperand).toArray (outputs.map (·.bits)).toArray (inputs.map (·.bits)).toArray
      clobbers.toArray []).mapError fun e => s!"'{template}': {e.message}"
    | throw "register probe not decoded as an x86_64 register block"
  unless block.instrs == pre ++ [expected] do
    throw s!"'{template}' decodes to {repr block.instrs}, not {repr (pre ++ [expected])}"
  let expectArg : Src → AsmIsaExpectArg
    | .imm x => let bits := (isaImmWidth form).bits; .imm (x.setWidth bits).toNat bits
    | .loc (.reg r) => .reg (x86RegNameAt r w)
    | .loc (.vreg k) | .loc (.vec k) => .vreg k w.bits
    | .loc (.mem k) => .mem k
  let asOperands (os : List AsmIsaProbeOperand) := (os.map asOperand).toArray
  let shape ← match asmIsaShapesOf .x86_64 template (asOperands outputs) (asOperands inputs)
      block with
    | .ok shapes => match shapes.getLast? with
      | some s => pure s
      | none => throw s!"'{template}': no instruction"
    | .error e => throw s!"'{template}': {e}"
  pure { shape, template, outputs, inputs, clobbers,
         zeroed := zeroed.map (x86RegNameAt · .w32), mnemonic,
         -- The disassembler spells the implicit `xmm0` of `sha256rnds2` as the first operand.
         expect := (if stem == "sha256rnds2" then [.reg "xmm0"] else []) ++
           (isaExplicit expected).map expectArg, commutative := isaCommutes form }

/-- Repeated string instructions use implicit operands and a mandatory size suffix. -/
def asmStrShape (op : StrOp) (w : Width) : AsmIsaShape :=
  { stem := if op == .stos then "stos" else "movs", width := w, suffix := true, kinds := [] }

private def stringForms : List (StrOp × Width) :=
  [StrOp.stos, .movs].flatMap fun op => asmIsaWidths.map fun w => (op, w)

private def stringTemplate (shape : AsmIsaShape) : String :=
  "rep " ++ shape.stem ++ x86SizeSuffix shape.width

/-- The public ISA table enumerates the same string forms as the backend probes. -/
def asmIsaStrMnemonics : List String :=
  stringForms.map fun (op, w) => stringTemplate (asmStrShape op w)

/-- Every operand has a fixed register and is implicit in the template. Decode the probe
against the corresponding region layout before counting it as evidence. -/
def asmStrInstance (op : StrOp) (w : Width) : Except String AsmIsaInstance := do
  let shape := asmStrShape op w
  let template := stringTemplate shape
  let regs := if op == .stos then ["rdi", "rcx"] else ["rdi", "rsi", "rcx"]
  let outputs : List AsmIsaProbeOperand := regs.zipIdx.map fun (r, k) =>
    { name := s!"o{k}", constraint := "+{" ++ r ++ "}", bits := 64 }
  let inputs : List AsmIsaProbeOperand := if op == .stos then
    [{ name := "i2", constraint := "{" ++ x86RegNameAt (.gpr 0) w ++ "}", bits := w.bits }] else []
  let len : AsmLen := { operand := regs.length - 1, scale := w.bytes }
  let regions := (if op == .stos then [] else [{ base := 1, len, access := .read : AsmRegion }]) ++
    [{ base := 0, len, access := .write }]
  let operands (os : List AsmIsaProbeOperand) : Array AsmOperand :=
    os.toArray.map fun o => { name := o.name, constraint := o.constraint, ref := none }
  let .str b ← (asmIsaBlock "x86_64" template (operands outputs) (operands inputs)
      (outputs.map (·.bits)).toArray (inputs.map (·.bits)).toArray #["memory"] regions).mapError
      fun e => e.message | throw "string probe decoded as a register block"
  unless b.op == op && b.w == w do throw "wrong string operation or width"
  return {
    shape, template, outputs, inputs, clobbers := ["memory"], zeroed := [],
    mnemonic := template, expect := [], commutative := false }

def asmIsaInstances (forms : List Instr) : List (String × Except String AsmIsaInstance) :=
  (forms.flatMap fun form => (asmIsaVariants form).map fun v => (reprStr form, asmIsaInstance form v)) ++
    (stringForms.map fun (op, w) => ((asmStrShape op w).key, asmStrInstance op w))

/-- The shapes of the instances: every spelling of every form that decodes. -/
def asmIsaShapes (instances : List (String × Except String AsmIsaInstance)) : List AsmIsaShape :=
  (instances.filterMap fun (_, i) => i.toOption.map (·.shape)).eraseDups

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
def asmIsaStemFeatures (stem : String) (a : AsmIsaArch := .x86_64) : Option (List String) :=
  (asmFeatureRow? (toString a) stem).map (·.2.features)

def asmCpuMode (features : Array String) (stem : String) (a : AsmIsaArch := .x86_64) : AsmCpuMode :=
  match asmIsaStemFeatures stem a with
  | some fs => if fs.all features.contains then .has else .lacks
  | none => .lacks

/-- The shapes of `stems` at `widths`, with or without the suffix (`suffix`), with operand
kinds `kinds` or any combination of `each`, qualified for `backend` on `arch` at `versions` in CPU
mode `mode`. -/
structure AsmBackendRow where
  arch : AsmIsaArch := .x86_64
  backend : String
  versions : List ZigVersion := ZigVersion.all
  mode : AsmCpuMode
  stems : List String
  widths : List Width := asmIsaWidths
  suffix : List Bool := [false, true]
  kinds : List (List AsmIsaKind) := []
  each : List AsmIsaKind := []

/-- Both backends keep pinned and explicitly named operand registers distinct from a
clobber. Only LLVM also keeps a compiler-allocated register distinct from it. -/
private def namedClobbers : List (List AsmIsaKind) :=
  [[.clob, .clob], [.clob, .lit], [.clob, .pin], [.lit, .clob], [.pin, .clob]]

private def llvmClobbers : List (List AsmIsaKind) :=
  namedClobbers ++ [[.reg, .clob], [.clob, .reg]]

/-- The operands of a two-operand vector instruction that LLVM compiles. It refuses the read-write
destination that is pinned (`+{xmm1}`: "Broken module"). -/
private def llvmVecPairs : List (List AsmIsaKind) := [[.lit, .vec], [.pin, .vec], [.vec, .vec]]

/-- The two sources and the destination of a three-operand vector instruction, in every spelling. A
clobbered register is no source: no block of one instruction defines it. -/
private def llvmVecTriples : List (List AsmIsaKind) :=
  [AsmIsaKind.vec, .pin, .lit].flatMap fun a => [AsmIsaKind.vec, .pin, .lit].flatMap fun b =>
    [AsmIsaKind.vec, .pin, .lit, .clob].map fun d => [a, b, d]

/-- As `llvmVecTriples`, for the self-hosted backend: without a register of its choice before a pinned
source, or beside a clobbered register (it can give both the same one). -/
private def stage2VecTriples : List (List AsmIsaKind) :=
  llvmVecTriples.filter fun
    | [a, b, d] => !(a == .vec && b != .vec) && !(b == .vec && d == .clob)
    | _ => false

/-- The probe's result (module comment; `tests/roadmap/asm-semantics/check-assembler.py` checks
that it is exactly what the probe shows). Every row holds at every supported Zig version (0.14.1
to 0.17.1 give the same result).

* `stage2_llvm` compiles every spelling it accepts as written; it refuses a read-write memory
  operand (`+m`: "Broken module", every version), so no shape writing memory it also reads is
  qualified, and it assembles `lzcnt`/`tzcnt`/`popcnt` for a CPU without the feature (`lacks`).
* `stage2_x86_64` misassembles two spellings: a pinned operand prints at the width of the pin's
  name (`add $1, %[x]` with a `u8` `{rdi}` operand is `addq`,
  `docs/upstream/x86_64-stage2-asm-pin-width.md`), and an `r` or `x` operand can get the register of a
  pinned or named one, including an explicit clobber
  (`docs/upstream/x86_64-stage2-asm-shared-register.md`); those shapes are
  missing below. It refuses a memory operand without the size suffix and the feature
  instructions on a CPU without the feature (no `lacks` row).
* On aarch64 the evidence is native (`tests/roadmap/asm-semantics/check-a64.sh`): compiled by
  `stage2_llvm` of every version, every spelling and operand kind gives the model's result and
  flags on every input. The self-hosted aarch64 backend is not probed: no row. -/
def asmBackendTable : List AsmBackendRow := [
  { arch := .aarch64, backend := "stage2_llvm", mode := .has,
    stems := "mrs" :: asmIsaA64Mnemonics,
    widths := [.w32, .w64], suffix := [false],
    each := [.reg, .pin, .lit, .clob, .imm, .zero, .modifier, .sys] },
  { backend := "stage2_llvm", mode := .has, stems := ["stos", "movs"], suffix := [true], kinds := [[]] },
  { backend := "stage2_x86_64", mode := .has, stems := ["stos", "movs"], suffix := [true], kinds := [[]] },
  { backend := "stage2_llvm", mode := .has, stems := ["paddd", "sha256msg1", "sha256msg2", "sha256rnds2"],
    widths := [.w128], suffix := [false], kinds := llvmVecPairs },
  { backend := "stage2_llvm", mode := .has, stems := ["palignr"], widths := [.w128], suffix := [false],
    kinds := llvmVecPairs.map (.imm :: ·) },
  { backend := "stage2_llvm", mode := .has, stems := ["vpaddd"], widths := [.w128], suffix := [false],
    kinds := llvmVecTriples },
  { backend := "stage2_llvm", mode := .has, stems := ["vpalignr"], widths := [.w128], suffix := [false],
    kinds := llvmVecTriples.map (.imm :: ·) },
  { backend := "stage2_llvm", mode := .lacks, stems := ["sha256msg1", "sha256msg2", "sha256rnds2"],
    widths := [.w128], suffix := [false], kinds := llvmVecPairs },
  { backend := "stage2_llvm", mode := .lacks, stems := ["palignr"], widths := [.w128], suffix := [false],
    kinds := llvmVecPairs.map (.imm :: ·) },
  { backend := "stage2_llvm", mode := .lacks, stems := ["vpaddd"], widths := [.w128], suffix := [false],
    kinds := llvmVecTriples },
  { backend := "stage2_llvm", mode := .lacks, stems := ["vpalignr"], widths := [.w128], suffix := [false],
    kinds := llvmVecTriples.map (.imm :: ·) },
  { backend := "stage2_x86_64", mode := .has, stems := ["paddd", "sha256msg1", "sha256msg2"],
    widths := [.w128], suffix := [false],
    kinds := [[.lit, .lit], [.lit, .pin], [.pin, .lit], [.pin, .pin], [.vec, .lit], [.vec, .pin], [.vec, .vec]] },
  { backend := "stage2_x86_64", mode := .has, stems := ["palignr"], widths := [.w128], suffix := [false],
    kinds := [[.imm, .lit, .lit], [.imm, .lit, .pin], [.imm, .pin, .lit], [.imm, .pin, .pin],
      [.imm, .vec, .lit], [.imm, .vec, .pin], [.imm, .vec, .vec]] },
  { backend := "stage2_x86_64", mode := .has, stems := ["sha256rnds2"], widths := [.w128],
    suffix := [false], kinds := [[.lit, .lit], [.lit, .pin], [.pin, .lit], [.pin, .pin]] },
  { backend := "stage2_x86_64", mode := .has, stems := ["vpaddd"], widths := [.w128], suffix := [false],
    kinds := stage2VecTriples },
  { backend := "stage2_x86_64", mode := .has, stems := ["vpalignr"], widths := [.w128], suffix := [false],
    kinds := stage2VecTriples.map (.imm :: ·) },
  { backend := "stage2_llvm", mode := .has,
    stems := ["inc", "dec", "neg", "not", "div"], kinds := [[.clob]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["bswap"], widths := [.w32, .w64], kinds := [[.clob]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor"],
    kinds := llvmClobbers ++ [[.imm, .clob], [.mem, .clob]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov"], kinds := [[.clob, .mem]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["xchg"], kinds := llvmClobbers },
  { backend := "stage2_llvm", mode := .has,
    stems := ["lzcnt", "tzcnt", "popcnt", "bsr", "bsf"], widths := [.w16, .w32, .w64],
    kinds := llvmClobbers ++ [[.mem, .clob]] },
  { backend := "stage2_llvm", mode := .lacks,
    stems := ["lzcnt", "tzcnt", "popcnt"], widths := [.w16, .w32, .w64],
    kinds := llvmClobbers ++ [[.mem, .clob]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["inc", "dec", "neg", "not", "div"], kinds := [[.clob]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["bswap"], widths := [.w32, .w64], kinds := [[.clob]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor"], kinds := namedClobbers ++ [[.imm, .clob]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["xchg"], kinds := namedClobbers },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "xchg"], suffix := [true],
    kinds := [[.mem, .clob], [.clob, .mem]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["lzcnt", "tzcnt", "popcnt", "bsr", "bsf"], widths := [.w16, .w32, .w64],
    kinds := namedClobbers },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["lzcnt", "tzcnt", "popcnt", "bsr", "bsf"], widths := [.w16, .w32, .w64],
    suffix := [true], kinds := [[.mem, .clob]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor"],
    widths := [.w8, .w16, .w32, .w64],
    kinds := [[.imm, .lit], [.imm, .pin], [.imm, .reg]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["div"],
    widths := [.w8, .w16, .w32, .w64], suffix := [true],
    kinds := [[.mem]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf"],
    widths := [.w16, .w32, .w64],
    kinds := [[.mem, .lit], [.mem, .pin], [.mem, .reg]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor"],
    widths := [.w8],
    kinds := [[.mem, .lit], [.mem, .pin], [.mem, .reg]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov"],
    widths := [.w8, .w16, .w32, .w64], suffix := [true],
    kinds := [[.imm, .mem], [.lit, .mem], [.pin, .mem], [.reg, .mem]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov"],
    widths := [.w8, .w16, .w32, .w64], suffix := [false],
    kinds := [[.lit, .mem], [.pin, .mem], [.reg, .mem]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["inc", "dec", "neg", "not", "bswap", "div"],
    widths := [.w32, .w64],
    kinds := [[.lit], [.pin], [.reg]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["inc", "dec", "neg", "not", "div"],
    widths := [.w8, .w16],
    kinds := [[.lit], [.pin], [.reg]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf",
      "xchg"],
    widths := [.w16, .w32, .w64],
    kinds := [[.lit, .lit], [.lit, .pin], [.lit, .reg], [.pin, .lit], [.pin, .pin], [.pin, .reg],
      [.reg, .lit], [.reg, .pin], [.reg, .reg]] },
  { backend := "stage2_llvm", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "xchg"],
    widths := [.w8],
    kinds := [[.lit, .lit], [.lit, .pin], [.lit, .reg], [.pin, .lit], [.pin, .pin], [.pin, .reg],
      [.reg, .lit], [.reg, .pin], [.reg, .reg]] },
  { backend := "stage2_llvm", mode := .lacks,
    stems := ["lzcnt", "tzcnt", "popcnt"],
    widths := [.w16, .w32, .w64],
    kinds := [[.lit, .lit], [.lit, .pin], [.lit, .reg], [.mem, .lit], [.mem, .pin], [.mem, .reg],
      [.pin, .lit], [.pin, .pin], [.pin, .reg], [.reg, .lit], [.reg, .pin], [.reg, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor"],
    widths := [.w8, .w16, .w32, .w64], suffix := [false],
    kinds := [[.imm, .lit], [.imm, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor"],
    widths := [.w8, .w16, .w32, .w64], suffix := [true],
    kinds := [[.imm, .lit], [.imm, .mem], [.imm, .pin], [.imm, .reg], [.lit, .mem], [.pin, .mem],
      [.reg, .mem]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf", "xchg"],
    widths := [.w16, .w32, .w64], suffix := [true],
    kinds := [[.lit, .reg], [.pin, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "xchg"],
    widths := [.w8], suffix := [true],
    kinds := [[.lit, .reg], [.pin, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf", "xchg"],
    widths := [.w16, .w32, .w64], suffix := [false],
    kinds := [[.lit, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "xchg"],
    widths := [.w8], suffix := [false],
    kinds := [[.lit, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["inc", "dec", "neg", "not", "div"],
    widths := [.w8, .w16, .w32, .w64], suffix := [true],
    kinds := [[.mem]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf",
      "xchg"],
    widths := [.w16, .w32, .w64], suffix := [true],
    kinds := [[.lit, .lit], [.lit, .pin], [.mem, .lit], [.mem, .pin], [.mem, .reg], [.pin, .lit],
      [.pin, .pin], [.reg, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "xchg"],
    widths := [.w8], suffix := [true],
    kinds := [[.lit, .lit], [.lit, .pin], [.mem, .lit], [.mem, .pin], [.mem, .reg], [.pin, .lit],
      [.pin, .pin], [.reg, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf",
      "xchg"],
    widths := [.w16, .w32, .w64], suffix := [false],
    kinds := [[.lit, .lit], [.lit, .pin], [.pin, .lit], [.reg, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "xchg"],
    widths := [.w8], suffix := [false],
    kinds := [[.lit, .lit], [.lit, .pin], [.pin, .lit], [.reg, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf",
      "xchg"],
    widths := [.w16, .w32, .w64], suffix := [false],
    kinds := [[.pin, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "xchg"],
    widths := [.w8], suffix := [false],
    kinds := [[.pin, .reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["inc", "dec", "neg", "not", "bswap", "div"],
    widths := [.w32, .w64], suffix := [false],
    kinds := [[.lit], [.reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["inc", "dec", "neg", "not", "div"],
    widths := [.w8, .w16], suffix := [false],
    kinds := [[.lit], [.reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["inc", "dec", "neg", "not", "bswap", "div"],
    widths := [.w32, .w64], suffix := [true],
    kinds := [[.lit], [.pin], [.reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["inc", "dec", "neg", "not", "div"],
    widths := [.w8, .w16], suffix := [true],
    kinds := [[.lit], [.pin], [.reg]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf"],
    widths := [.w16, .w32, .w64], suffix := [false],
    kinds := [[.reg, .lit]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor"],
    widths := [.w8], suffix := [false],
    kinds := [[.reg, .lit]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf"],
    widths := [.w16, .w32, .w64], suffix := [true],
    kinds := [[.reg, .lit], [.reg, .pin]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor"],
    widths := [.w8], suffix := [true],
    kinds := [[.reg, .lit], [.reg, .pin]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf",
      "xchg"],
    widths := [.w16, .w64], suffix := [false],
    kinds := [[.reg, .pin]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "xchg"],
    widths := [.w8], suffix := [false],
    kinds := [[.reg, .pin]] },
  { backend := "stage2_x86_64", mode := .has,
    stems := ["mov", "add", "sub", "and", "or", "xor", "lzcnt", "tzcnt", "popcnt", "bsr", "bsf"],
    widths := [.w32], suffix := [false],
    kinds := [[.reg, .pin]] }]

def asmIsaQualified (version : ZigVersion) (backend : String) (mode : AsmCpuMode)
    (s : AsmIsaShape) (a : AsmIsaArch := .x86_64) : Bool :=
  asmBackendTable.any fun row =>
    row.arch = a && row.backend == backend && row.versions.contains version && row.mode == mode &&
      row.stems.contains s.stem && row.widths.contains s.width && row.suffix.contains s.suffix &&
      (row.kinds.contains s.kinds || (!row.each.isEmpty && s.kinds.all row.each.contains))

/-- The rule (module comment): every instruction of a decoded block (`block`, from `asmIsaBlock`
on the same template and operands) is qualified for the program's backend. `dialect` is `none`
for a function without a profile: nothing qualifies. -/
def checkAsmIsaBackend (dialect : Option Dialect) (source : String)
    (outputs inputs : Array AsmOperand) (block : IsaBlock) : Except String Unit := do
  let (arch, shapes) ← match block with
    | .regs a b => (a, ·) <$> asmIsaShapesOf a source outputs inputs b
    | .str b => pure (.x86_64, [asmStrShape b.op b.w])
  for (s, n) in shapes.zipIdx do
    let (version, backend, mode) := match dialect with
      | some d => (some d.version, d.backend, asmCpuMode d.features s.stem arch)
      | none => (none, "unknown", .lacks)
    unless version.any (asmIsaQualified · backend mode s arch) do
      throw s!"instruction {n} ({s.key}) is not qualified for the backend '{backend}' of Zig \
        {(version.map toString).getD "unknown"} on a CPU that {mode.name} its features: no \
        assemble-and-disassemble probe shows that this backend encodes it as the instruction \
        the model decodes (Air2Lean/AsmBackends.lean, \
        tests/roadmap/asm-semantics/check-assembler.py)"

/-- The rule for an environment read whose entry names systems (`AsmAllowEntry.os`; aarch64 `mrs`):
the program's system must be one of them, since the read traps elsewhere, and its backend one that
assembles `mrs`. -/
def checkAsmEnvRead (dialect : Option Dialect) (entry : AsmAllowEntry) : Except String Unit := do
  if entry.semantics != .envRead || entry.target != "aarch64" then return
  let some d := dialect | throw "an environment read without a known target"
  unless entry.os.contains d.os do
    throw s!"the target system '{d.os}' is not one on which a program can read every register of the \
      block ({entry.os}): the read traps or is not known there (Air2Lean/AsmAllowlist.lean asmA64EnvRegs)"
  let shape : AsmIsaShape := { stem := "mrs", width := .w64, suffix := false, kinds := [.reg, .sys] }
  unless asmIsaQualified d.version d.backend .has shape .aarch64 do
    throw s!"'mrs' is not qualified for the backend '{d.backend}' of Zig {d.version}"

end Air2Lean
