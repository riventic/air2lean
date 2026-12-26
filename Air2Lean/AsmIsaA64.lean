import Air2Lean.AsmIsaCore
import ZigLean.Isa.A64Syntax

/-!
# aarch64 inline asm as instructions of the model (A02 phase 4, premise ASM-07)

The aarch64 decoder: the statements of a template (the one statement scanner,
`asmTemplateStmts`) as instructions of `ZigLean/Isa/A64Syntax.lean`. `asmIsaA64` is what the general
rule (`Air2Lean/AsmIsa.lean`) needs of the architecture.
`tests/roadmap/asm-semantics/check-a64.sh` decodes each probed template with it and compares the
model with the CPU.

**Statements.** One instruction per line. A template with a `;` is rejected: the ELF assembler
starts a statement there, Apple's a comment, so the instructions after it run on one target only.

**Operands.** The accepted spellings are:

* `%[name:x]` and `%[name:w]`: the operand's `x` or `w` register; `%[name]` only for an operand of a
  64-bit type, as the `x` register. (For a narrower operand LLVM prints the `x` register too, whose
  upper bits are not the operand's.)
* `x0` … `x30`, `w0` … `w30`, `xzr`, `wzr`. `sp`, `wsp`, `fp`, `lr`, `ip0` and `ip1` are not
  accepted.
* `#n`, a decimal or `0x` integer.
* after the register operands: a condition code; `lsl`, `lsr`, `asr`, `ror` or an extension
  (`uxtb`, …) with its amount.

A register name without a size in it does not exist on aarch64, so the size of an instruction is
the size of its operands, which must agree; the second source of an extended `add`/`sub` has the
size of the extension.

**Aliases** (Arm ARM C6.2, "is an alias of") are decoded as the instruction they stand for: `cmp`,
`cmn`, `neg`, `negs`, `ngc`, `ngcs`, `tst`, `mvn`, `mov`, `mul`, `mneg`, `cset`, `csetm`, `cinc`,
`cinv`, `cneg`, `ubfx`, `sbfx`, `bfxil`, `ubfiz`, `sbfiz`, `bfi`, `uxtb`, `uxth`, `sxtb`, `sxth`, `sxtw`,
`smull`, `umull`, `smnegl`, `umnegl`, `nop`, `yield`, `sev`, `sevl` (`hint #n`). The immediate forms of
`lsl`, `lsr`, `asr` and `ror` (aliases of `ubfm`, `sbfm`, `extr`) are the model's shifts. `bfc` is not
accepted (an alias of Armv8.2-A assemblers).

**Mixed sizes.** The source of `uxtb`, `uxth`, `sxtb`, `sxth`, `sxtw` and the factors of a long multiply
are `w` registers whatever the destination's size, and the data of `crc32x` and `crc32cx` is an `x`
register though the checksum is a `w` one (Arm ARM C6.2); every other instruction has registers of
one size.

Everything else is rejected with the operand or instruction that is not covered.
-/

namespace Air2Lean

open Zig.Isa
open Zig.Isa.A64

/-- A general register name (`x7`, `w7`): the register and its size. -/
def a64Gpr? (name : String) : Option (Fin 31 × Size) := do
  let (sz, digits) ← match name.toList with
    | 'x' :: ds => some (Size.x, ds)
    | 'w' :: ds => some (Size.w, ds)
    | _ => none
  guard (!digits.isEmpty && digits.all Char.isDigit)
  let n ← (String.ofList digits).toNat?
  guard (toString n == String.ofList digits)
  if h : n < 31 then some (⟨n, h⟩, sz) else none

/-- The number of a vector register name: `v0` to `v31`. -/
def a64Vec? (name : String) : Option (Fin 32) :=
  (List.finRange 32).find? fun n => name == s!"v{n.val}"

/-- The register of a clobber's name. The names of a part of a vector register (`q0`, `d0`, …) and
of the scalable register that contains it (`z0`) clobber it. -/
def a64Reg? (name : String) : Option Reg :=
  if name == "nzcv" then some .nzcv
  else (a64Gpr? name).map (.x ·.1) <|>
    (if ["v", "q", "d", "s", "h", "b", "z"].any (name.startsWith ·) then
      (a64Vec? ("v" ++ (name.drop 1).toString)).map .v else none)

/-- The register of the pin `name` of an operand of width `w`: a vector register for a 128-bit
operand, else a general register (`nzcv` is no operand) that the compiler gives to operands
(`Reg.reserved`). A `w` register does not hold a 64-bit operand. -/
def a64Pin? (name : String) (w : Width) : Option Reg := do
  if w == .w128 then return .v (← a64Vec? name)
  let (n, sz) ← a64Gpr? name
  guard (sz == .x || w != .w64)
  guard (!(Reg.x n).reserved)
  return .x n

def a64RegName : Reg → String
  | .x n => s!"x{n.val}"
  | .v n => s!"v{n.val}"
  | .nzcv => "the condition flags (declare the clobber 'nzcv')"

def a64Cond? : String → Option Cond
  | "eq" => some .eq | "ne" => some .ne
  | "cs" | "hs" => some .cs | "cc" | "lo" => some .cc
  | "mi" => some .mi | "pl" => some .pl
  | "vs" => some .vs | "vc" => some .vc
  | "hi" => some .hi | "ls" => some .ls
  | "ge" => some .ge | "lt" => some .lt
  | "gt" => some .gt | "le" => some .le
  | "al" => some .al | "nv" => some .nv
  | _ => none

def a64Shift? : String → Option Shift
  | "lsl" => some .lsl | "lsr" => some .lsr | "asr" => some .asr | "ror" => some .ror
  | _ => none

def a64Ext? : String → Option Ext
  | "uxtb" => some .uxtb | "uxth" => some .uxth | "uxtw" => some .uxtw | "uxtx" => some .uxtx
  | "sxtb" => some .sxtb | "sxth" => some .sxth | "sxtw" => some .sxtw | "sxtx" => some .sxtx
  | _ => none

/-- One operand of an instruction. -/
inductive A64Arg where
  | reg (r : Src) (sz : Size)
  | imm (v : Int)
  | mod (m : Mod)
  | cond (c : Cond)

/-- `#n`. -/
def a64Imm? (text : String) : Option Int :=
  match text.toList with
  | '#' :: rest => asmIsaInt? (String.ofList rest)
  | _ => none

/-- The operand text `text` of an instruction (module comment). -/
def a64Arg (names : Array String) (locs : Array (Loc Reg)) (widths : Array Width)
    (text : String) : Except AsmIsaError A64Arg := do
  if text.startsWith "%[" then
    unless text.endsWith "]" && !(text.drop 2 |>.dropEnd 1).contains ']' do
      throw (.uncovered s!"operand '{text}' (trailing text)")
    let (name, modifier) ← match ((text.drop 2).dropEnd 1).toString.splitOn ":" with
      | [name] => pure (name, "")
      | [name, modifier] => pure (name, modifier)
      | _ => throw (.uncovered s!"operand '{text}'")
    let k ← (asmOperandIndex names name).mapError .uncovered
    let some l := locs[k]? | throw (.uncovered s!"operand '{text}' has no location")
    if l.isMem then
      throw (.uncovered s!"operand '{text}' is a memory operand (no load or store is modelled)")
    unless isGpr l do
      throw (.uncovered s!"operand '{text}' is in a vector register (no instruction on one is \
        modelled)")
    match modifier with
    | "x" => return .reg (.loc l) .x
    | "w" => return .reg (.loc l) .w
    | "" =>
      unless widths[k]? == some .w64 do
        throw (.uncovered s!"operand '{text}' is not 64 bits wide: '%[{name}]' names its whole x \
          register; write '%[{name}:w]' or '%[{name}:x]'")
      return .reg (.loc l) .x
    | m => throw (.uncovered s!"operand '{text}' (the modifier '{m}')")
  if text == "xzr" then return .reg .zr .x
  if text == "wzr" then return .reg .zr .w
  if let some (r, sz) := a64Gpr? text then return .reg (.loc (.reg (.x r))) sz
  if let some v := a64Imm? text then return .imm v
  if let some c := a64Cond? text then return .cond c
  -- A shift needs its amount; an extension's defaults to 0.
  let words := (text.splitOn " ").filter (!·.isEmpty)
  let amount? : Option Nat := match words with
    | [_, n] => (a64Imm? n).bind fun v => if 0 ≤ v then some v.toNat else none
    | _ => none
  match words with
  | [w, _] =>
    if let (some sh, some k) := (a64Shift? w, amount?) then return .mod (.shift sh k)
    if let (some e, some k) := (a64Ext? w, amount?) then return .mod (.ext e k)
  | [w] => if let some e := a64Ext? w then return .mod (.ext e 0)
  | _ => pure ()
  throw (.uncovered s!"operand '{text}' (not a general register, an immediate '#n', a shift, an \
    extension or a condition)")

/-- An immediate as a value of the operand size: a negative one as its two's complement. `none`
outside the size's signed and unsigned ranges. -/
def a64ImmVal? (sz : Size) (v : Int) : Option (BitVec 64) :=
  let n := sz.width.bits
  if -(2 ^ (n - 1) : Int) ≤ v && v < 2 ^ n then some ((BitVec.ofInt n v).setWidth 64) else none

/-- `mov` of the immediate `v` at size `sz`: the `movz`, else the `movn`, else the logical immediate
that gives it (the assembler's order; the value is `v` in each). -/
def a64MovImm? (sz : Size) (dst : Loc Reg) (v : BitVec 64) : Option Instr :=
  let n := sz.width.bits
  let wide (op : MovOp) (x : BitVec 64) : Option Instr :=
    ((List.range (n / 16)).map (16 * ·)).findSome? fun k =>
      let half := (x >>> k) &&& 0xffff
      if half <<< k == x then
        some { op := .movWide op k, sz, dst := some dst, srcs := [.imm half] }
      else none
  let i : Instr := { op := .logic .orr false false .lsl 0, sz, dst := some dst,
                     srcs := [.zr, .imm v] }
  wide .movz v <|> wide .movn ((~~~(v.setWidth n)).setWidth 64) <|>
    if i.encodable then some i else none

/-- `nop`, `yield`, `sev`, `sevl`, `isb` (also `isb sy`) and `hint #n` with the number of one of the first
four. None of them changes a register, the flags or memory; what `isb` synchronizes (the instruction
stream, system registers) is not in the model. The other hints are rejected: `wfe` (2) and `wfi` (3)
can suspend the program, `xpaclri` and its kind (7 to 31) write registers on a CPU with pointer
authentication, and the meaning of the rest depends on the CPU. -/
def a64Hint? (stmt : AsmStmt) : Except AsmIsaError (Option Instr) := do
  let hint : Instr := { op := .hint, sz := .x, dst := none, srcs := [] }
  match stmt.mnemonic, stmt.operands with
  | "nop", [] | "yield", [] | "sev", [] | "sevl", [] | "isb", [] | "isb", ["sy"] => pure (some hint)
  | "hint", [n] =>
    if [some 0, some 1, some 4, some 5].contains (a64Imm? n) then pure (some hint) else
      throw (.uncovered s!"'hint {n}': only nop (#0), yield (#1), sev (#4) and sevl (#5) are modelled")
  | "nop", _ | "yield", _ | "sev", _ | "sevl", _ | "isb", _ | "hint", _ =>
    throw (.uncovered s!"'{stmt.mnemonic} {", ".intercalate stmt.operands}': no modelled form has these \
      operands")
  | _, _ => pure none

/-- The mnemonics that the decoder reads. -/
def asmIsaA64Mnemonics : List String :=
  ["add", "adds", "sub", "subs", "cmp", "cmn", "neg", "negs", "adc", "adcs", "sbc", "sbcs", "ngc",
   "ngcs", "and", "ands", "orr", "eor", "bic", "bics", "orn", "eon", "tst", "mvn", "mov", "lsl", "lsr",
   "asr", "ror", "clz", "cls", "rbit", "rev", "rev16", "rev32", "madd", "msub", "mul", "mneg", "udiv",
   "sdiv", "movz", "movn", "movk", "csel", "csinc", "csinv", "csneg", "cset", "csetm", "cinc", "cinv",
   "cneg", "ubfm", "sbfm", "bfm", "ubfx", "sbfx", "bfxil", "ubfiz", "sbfiz", "bfi", "uxtb", "uxth",
   "sxtb", "sxth", "sxtw", "extr", "ccmp", "ccmn", "smaddl", "umaddl", "smsubl", "umsubl", "smull",
   "umull", "smnegl", "umnegl", "smulh", "umulh", "crc32b", "crc32h", "crc32w", "crc32x",
   "crc32cb", "crc32ch", "crc32cw", "crc32cx", "nop", "yield", "sev", "sevl", "isb", "hint"]

/-- One statement as an instruction of the model. -/
def asmIsaA64Instr (names : Array String) (locs : Array (Loc Reg)) (widths : Array Width)
    (stmt : AsmStmt) : Except AsmIsaError Instr := do
  if let some i ← a64Hint? stmt then return i
  let args ← stmt.operands.mapM (a64Arg names locs widths)
  let text := s!"'{stmt.mnemonic} {", ".intercalate stmt.operands}'"
  let bad {α : Type} : Except AsmIsaError α :=
    throw (.uncovered s!"{text}: no modelled form has these operands")
  let dstOf : Src → Except AsmIsaError (Option (Loc Reg))
    | .loc l => pure (some l)
    | .zr => pure none
    | .imm _ => bad
  -- The registers of an instruction whose register operands all have one size.
  let sameSize (szs : List Size) : Except AsmIsaError Size :=
    match szs with
    | sz :: rest => if rest.all (· == sz) then pure sz else
        throw (.uncovered s!"{text}: w and x registers in one instruction")
    | [] => bad
  let make (op : A64.Op) (sz : Size) (dst : Option (Loc Reg)) (srcs : List Src) :
      Except AsmIsaError Instr := do
    let i : Instr := { op, sz, dst, srcs }
    unless i.encodable do
      throw (.uncovered s!"{text} has no encoding (an immediate or an amount out of range, or \
        the zero register where the encoding means sp)")
    pure i
  let imm (sz : Size) (v : Int) : Except AsmIsaError Src :=
    match a64ImmVal? sz v with
    | some v => pure (.imm v)
    | none => throw (.uncovered s!"{text}: the immediate {v} does not fit the operand size")
  -- `op dst, n, <m>` where `<m>` is a register with an optional shift or extension, or an
  -- immediate with an optional `lsl #0` or `lsl #12`.
  let addSub (sub setFlags : Bool) (sz : Size) (dst : Option (Loc Reg)) (n : Src)
      (rest : List A64Arg) : Except AsmIsaError Instr := do
    match rest with
    | [.reg m szm] =>
      make (.addSub sub setFlags (.shift .lsl 0)) (← sameSize [sz, szm]) dst [n, m]
    | [.reg m szm, .mod (.shift sh k)] =>
      make (.addSub sub setFlags (.shift sh k)) (← sameSize [sz, szm]) dst [n, m]
    | [.reg m szm, .mod (.ext e k)] =>
      let want := if e = .uxtx ∨ e = .sxtx then sz else .w
      unless szm == want do
        throw (.uncovered s!"{text}: the extended register has the wrong size")
      make (.addSub sub setFlags (.ext e k)) sz dst [n, m]
    -- A negative immediate would be the opposite instruction, with other flags.
    | [.imm v] => if v < 0 then bad else
      make (.addSub sub setFlags (.shift .lsl 0)) sz dst [n, .imm (BitVec.ofInt 64 v)]
    | [.imm v, .mod (.shift .lsl k)] =>
      unless 0 ≤ v && v < 4096 && (k == 0 || k == 12) do bad
      make (.addSub sub setFlags (.shift .lsl 0)) sz dst [n, .imm (BitVec.ofInt 64 v <<< k)]
    | _ => bad
  let logic (op : LogicOp) (invert setFlags : Bool) (sz : Size) (dst : Option (Loc Reg)) (n : Src)
      (rest : List A64Arg) : Except AsmIsaError Instr := do
    match rest with
    | [.reg m szm] =>
      make (.logic op invert setFlags .lsl 0) (← sameSize [sz, szm]) dst [n, m]
    | [.reg m szm, .mod (.shift sh k)] =>
      make (.logic op invert setFlags sh k) (← sameSize [sz, szm]) dst [n, m]
    | [.imm v] => make (.logic op invert setFlags .lsl 0) sz dst [n, ← imm sz v]
    | _ => bad
  -- `op d, <regs>`: a destination and register sources of one size.
  let regs (op : A64.Op) (count : Nat) (extra : List Src := []) : Except AsmIsaError Instr := do
    let rs ← args.mapM fun
      | .reg r sz => pure (r, sz)
      | _ => bad
    let (d, _) :: srcs := rs | bad
    unless srcs.length == count do bad
    make op (← sameSize (rs.map (·.2))) (← dstOf d) (srcs.map (·.1) ++ extra)
  -- `op d, [n, [m,]] cond`.
  let sel (op : SelOp) (count : Nat) (alias : Bool) : Except AsmIsaError Instr := do
    let some (.cond c) := args.getLast? | bad
    -- The aliases are the instruction with the inverted condition; `al` and `nv` have none.
    if alias && (c == .al || c == .nv) then bad
    let rs ← args.dropLast.mapM fun
      | .reg r sz => pure (r, sz)
      | _ => bad
    let (d, _) :: srcs := rs | bad
    unless srcs.length == count do bad
    let operands ← match srcs.map (·.1) with
      | [] => pure [.zr, .zr]
      | [n] => pure [n, n]
      | ns => pure ns
    make (.sel op (if alias then c.invert else c)) (← sameSize (rs.map (·.2))) (← dstOf d) operands
  let dnRest (k : Size → Option (Loc Reg) → Src → List A64Arg → Except AsmIsaError Instr) :
      Except AsmIsaError Instr := do
    match args with
    | .reg d szd :: .reg n szn :: rest => k (← sameSize [szd, szn]) (← dstOf d) n rest
    | _ => bad
  let nRest (k : Size → Src → List A64Arg → Except AsmIsaError Instr) :
      Except AsmIsaError Instr :=
    match args with
    | .reg n sz :: rest => k sz n rest
    | _ => bad
  let movWide (op : MovOp) : Except AsmIsaError Instr := do
    let (d, sz, v, k) ← match args with
      | [.reg d sz, .imm v] => pure (d, sz, v, 0)
      | [.reg d sz, .imm v, .mod (.shift .lsl k)] => pure (d, sz, v, k)
      | _ => bad
    if v < 0 then bad
    let old := if op == .movk then [d] else []
    make (.movWide op k) sz (← dstOf d) (old ++ [.imm (BitVec.ofInt 64 v)])
  let bitfield (op : BfOp) (sz : Size) (d n : Src) (immr imms : Nat) : Except AsmIsaError Instr := do
    make (.bitfield op immr imms) sz (← dstOf d) (if op == .bfm then [d, n] else [n])
  -- `op d, n, #i, #j`; `fields bits i j` are the immediates of the bit-field move.
  let bits (op : BfOp) (fields : Nat → Nat → Nat → Option (Nat × Nat)) :
      Except AsmIsaError Instr := do
    match args with
    | [.reg d szd, .reg n szn, .imm i, .imm j] =>
      let sz ← sameSize [szd, szn]
      if i < 0 || j < 0 then bad
      let some (immr, imms) := fields sz.width.bits i.toNat j.toNat
        | throw (.uncovered s!"{text} has no encoding (the field is empty or does not fit the \
            register)")
      bitfield op sz d n immr imms
    | _ => bad
  -- The field of `width` bits at `lsb`, of the source (`ubfx`, …) or of the destination (`ubfiz`, …).
  let extractField (n lsb width : Nat) : Option (Nat × Nat) :=
    if 0 < width && lsb + width ≤ n then some (lsb, lsb + width - 1) else none
  let insertField (n lsb width : Nat) : Option (Nat × Nat) :=
    if 0 < width && lsb + width ≤ n then some ((n - lsb) % n, width - 1) else none
  -- `op d, wn`: the extension of the low `width` bits of a `w` register.
  let extend (op : BfOp) (width : Nat) (sizes : List Size) : Except AsmIsaError Instr := do
    match args with
    | [.reg d sz, .reg n .w] =>
      unless sizes.contains sz do bad
      bitfield op sz d n 0 (width - 1)
    | _ => bad
  let condCmp (sub : Bool) : Except AsmIsaError Instr := do
    let (n, m, sz, f, c) ← match args with
      | [.reg n szn, .reg m szm, .imm f, .cond c] => pure (n, m, ← sameSize [szn, szm], f, c)
      | [.reg n sz, .imm v, .imm f, .cond c] =>
        if v < 0 then bad else pure (n, .imm (BitVec.ofInt 64 v), sz, f, c)
      | _ => bad
    unless 0 ≤ f && f < 16 do
      throw (.uncovered s!"{text} has no encoding (the flags are 4 bits)")
    make (.condCmp sub (.ofBits (BitVec.ofInt 64 f <<< 28)) c) sz none [n, m]
  -- `op xd, wn, wm[, xa]`.
  let long (signed sub withA : Bool) : Except AsmIsaError Instr := do
    match args, withA with
    | [.reg d .x, .reg n .w, .reg m .w, .reg a .x], true =>
      make (.mulAddLong signed sub) .x (← dstOf d) [n, m, a]
    | [.reg d .x, .reg n .w, .reg m .w], false =>
      make (.mulAddLong signed sub) .x (← dstOf d) [n, m, .zr]
    | _, _ => bad
  -- `op wd, wn, wm`, for 64-bit data `op wd, wn, xm`.
  let crc (castagnoli : Bool) (data : Width) : Except AsmIsaError Instr := do
    match args with
    | [.reg d .w, .reg n .w, .reg m szm] =>
      unless szm == (if data == .w64 then .x else .w) do bad
      make (.crc32 castagnoli data) .w (← dstOf d) [n, m]
    | _ => bad
  match stmt.mnemonic with
  | "add" => dnRest (addSub false false)
  | "adds" => dnRest (addSub false true)
  | "sub" => dnRest (addSub true false)
  | "subs" => dnRest (addSub true true)
  | "cmp" => nRest fun sz n => addSub true true sz none n
  | "cmn" => nRest fun sz n => addSub false true sz none n
  | "neg" => nRest fun sz d rest => do
      let .reg _ _ :: _ := rest | bad
      addSub true false sz (← dstOf d) .zr rest
  | "negs" => nRest fun sz d rest => do
      let .reg _ _ :: _ := rest | bad
      addSub true true sz (← dstOf d) .zr rest
  | "adc" => regs (.adcSbc false false) 2
  | "adcs" => regs (.adcSbc false true) 2
  | "sbc" => regs (.adcSbc true false) 2
  | "sbcs" => regs (.adcSbc true true) 2
  | "ngc" | "ngcs" =>
    match args with
    | [.reg d szd, .reg m szm] =>
      make (.adcSbc true (stmt.mnemonic == "ngcs")) (← sameSize [szd, szm]) (← dstOf d) [.zr, m]
    | _ => bad
  | "and" => dnRest (logic .and false false)
  | "ands" => dnRest (logic .and false true)
  | "orr" => dnRest (logic .orr false false)
  | "eor" => dnRest (logic .eor false false)
  | "bic" => dnRest (logic .and true false)
  | "bics" => dnRest (logic .and true true)
  | "orn" => dnRest (logic .orr true false)
  | "eon" => dnRest (logic .eor true false)
  | "tst" => nRest fun sz n => logic .and false true sz none n
  | "mvn" => nRest fun sz d rest => do logic .orr true false sz (← dstOf d) .zr rest
  | "mov" =>
    match args with
    | [.reg d szd, .reg m szm] =>
      make (.logic .orr false false .lsl 0) (← sameSize [szd, szm]) (← dstOf d) [.zr, m]
    | [.reg (.loc d) sz, .imm v] =>
      match (a64ImmVal? sz v).bind (a64MovImm? sz d) with
      | some i => make i.op i.sz i.dst i.srcs
      | none => throw (.uncovered s!"{text}: no single instruction moves this immediate")
    | _ => bad
  | "lsl" | "lsr" | "asr" | "ror" =>
    let some sh := a64Shift? stmt.mnemonic | bad
    match args with
    | [.reg d szd, .reg n szn, .imm k] =>
      if k < 0 then bad
      make (.shift sh) (← sameSize [szd, szn]) (← dstOf d) [n, .imm (BitVec.ofInt 64 k)]
    | _ => regs (.shift sh) 2
  | "clz" => regs (.un .clz) 1
  | "cls" => regs (.un .cls) 1
  | "rbit" => regs (.un .rbit) 1
  | "rev" => regs (.un .rev) 1
  | "rev16" => regs (.un .rev16) 1
  | "rev32" => regs (.un .rev32) 1
  | "madd" => regs (.mulAdd false) 3
  | "msub" => regs (.mulAdd true) 3
  | "mul" => regs (.mulAdd false) 2 [.zr]
  | "mneg" => regs (.mulAdd true) 2 [.zr]
  | "udiv" => regs (.div false) 2
  | "sdiv" => regs (.div true) 2
  | "movz" => movWide .movz
  | "movn" => movWide .movn
  | "movk" => movWide .movk
  | "csel" => sel .csel 2 false
  | "csinc" => sel .csinc 2 false
  | "csinv" => sel .csinv 2 false
  | "csneg" => sel .csneg 2 false
  | "cset" => sel .csinc 0 true
  | "csetm" => sel .csinv 0 true
  | "cinc" => sel .csinc 1 true
  | "cinv" => sel .csinv 1 true
  | "cneg" => sel .csneg 1 true
  | "ubfm" => bits .ubfm fun _ r s => some (r, s)
  | "sbfm" => bits .sbfm fun _ r s => some (r, s)
  | "bfm" => bits .bfm fun _ r s => some (r, s)
  | "ubfx" => bits .ubfm extractField
  | "sbfx" => bits .sbfm extractField
  | "bfxil" => bits .bfm extractField
  | "ubfiz" => bits .ubfm insertField
  | "sbfiz" => bits .sbfm insertField
  | "bfi" => bits .bfm insertField
  | "uxtb" => extend .ubfm 8 [.w]
  | "uxth" => extend .ubfm 16 [.w]
  | "sxtb" => extend .sbfm 8 [.w, .x]
  | "sxth" => extend .sbfm 16 [.w, .x]
  | "sxtw" => extend .sbfm 32 [.x]
  | "extr" =>
    match args with
    | [.reg d szd, .reg n szn, .reg m szm, .imm k] =>
      if k < 0 then bad
      make (.extr k.toNat) (← sameSize [szd, szn, szm]) (← dstOf d) [n, m]
    | _ => bad
  | "ccmp" => condCmp true
  | "ccmn" => condCmp false
  | "smaddl" => long true false true
  | "umaddl" => long false false true
  | "smsubl" => long true true true
  | "umsubl" => long false true true
  | "smull" => long true false false
  | "umull" => long false false false
  | "smnegl" => long true true false
  | "umnegl" => long false true false
  | "smulh" => regs (.mulHigh true) 2
  | "umulh" => regs (.mulHigh false) 2
  | "crc32b" => crc false .w8
  | "crc32h" => crc false .w16
  | "crc32w" => crc false .w32
  | "crc32x" => crc false .w64
  | "crc32cb" => crc true .w8
  | "crc32ch" => crc true .w16
  | "crc32cw" => crc true .w32
  | "crc32cx" => crc true .w64
  | _ => throw (.uncovered s!"instruction '{stmt.mnemonic}' is not modelled")

/-- How a decoded statement spells the operand `text`. -/
def asmIsaA64Kind (names : Array String) (locs : Array (Loc Reg)) (text : String) :
    Except String AsmIsaKind := do
  if text == "sy" then return .sys
  -- The widths do not matter here: a statement that reads a bare `%[x]` decoded already.
  match ← (a64Arg names locs (locs.map fun _ => .w64) text).mapError (·.message) with
  | .reg .zr _ => pure .zero
  | .reg (.loc l) _ =>
    if text.startsWith "%[" then pure (.ofLoc l) else pure (if locs.contains l then .lit else .clob)
  | .imm _ => pure .imm
  | .mod _ | .cond _ => pure .modifier
  | .reg (.imm _) _ => throw s!"operand '{text}'"

/-! ## Rendering -/

def asmIsaA64RenderReg : Reg → String
  | .x n => s!"(.x {n.val})"
  | .v n => s!"(.v {n.val})"
  | .nzcv => ".nzcv"

def asmIsaA64RenderInstr (i : Instr) : String :=
  let bool (b : Bool) : String := toString b
  let loc := asmIsaRenderLoc asmIsaA64RenderReg
  let shift : Shift → String
    | .lsl => ".lsl" | .lsr => ".lsr" | .asr => ".asr" | .ror => ".ror"
  let ext : Ext → String
    | .uxtb => ".uxtb" | .uxth => ".uxth" | .uxtw => ".uxtw" | .uxtx => ".uxtx"
    | .sxtb => ".sxtb" | .sxth => ".sxth" | .sxtw => ".sxtw" | .sxtx => ".sxtx"
  let mod : Mod → String
    | .shift sh k => s!"(.shift {shift sh} {k})"
    | .ext e k => s!"(.ext {ext e} {k})"
  let cond : Cond → String
    | .eq => ".eq" | .ne => ".ne" | .cs => ".cs" | .cc => ".cc" | .mi => ".mi" | .pl => ".pl"
    | .vs => ".vs" | .vc => ".vc" | .hi => ".hi" | .ls => ".ls" | .ge => ".ge" | .lt => ".lt"
    | .gt => ".gt" | .le => ".le" | .al => ".al" | .nv => ".nv"
  let op := match i.op with
    | .addSub sub s m => s!".addSub {bool sub} {bool s} {mod m}"
    | .adcSbc sub s => s!".adcSbc {bool sub} {bool s}"
    | .logic op inv s sh k =>
      let o := match op with | .and => ".and" | .orr => ".orr" | .eor => ".eor"
      s!".logic {o} {bool inv} {bool s} {shift sh} {k}"
    | .shift sh => s!".shift {shift sh}"
    | .un op =>
      let o := match op with
        | .clz => ".clz" | .cls => ".cls" | .rbit => ".rbit" | .rev => ".rev" | .rev16 => ".rev16"
        | .rev32 => ".rev32"
      s!".un {o}"
    | .mulAdd sub => s!".mulAdd {bool sub}"
    | .div signed => s!".div {bool signed}"
    | .movWide op k =>
      let o := match op with | .movz => ".movz" | .movn => ".movn" | .movk => ".movk"
      s!".movWide {o} {k}"
    | .sel op c =>
      let o := match op with
        | .csel => ".csel" | .csinc => ".csinc" | .csinv => ".csinv" | .csneg => ".csneg"
      s!".sel {o} {cond c}"
    | .bitfield op r s =>
      let o := match op with | .ubfm => ".ubfm" | .sbfm => ".sbfm" | .bfm => ".bfm"
      s!".bitfield {o} {r} {s}"
    | .extr k => s!".extr {k}"
    | .condCmp sub f c =>
      s!".condCmp {bool sub} ⟨{bool f.n}, {bool f.z}, {bool f.c}, {bool f.v}⟩ {cond c}"
    | .mulAddLong signed sub => s!".mulAddLong {bool signed} {bool sub}"
    | .mulHigh signed => s!".mulHigh {bool signed}"
    | .crc32 c data => s!".crc32 {bool c} {asmIsaRenderWidth data}"
    | .hint => ".hint"
  let src : Src → String
    | .loc l => s!".loc {loc l}"
    | .zr => ".zr"
    | .imm v => s!".imm {v.toNat}#64"
  let sz := match i.sz with | .w => ".w" | .x => ".x"
  let dst := match i.dst with | some l => s!"some {loc l}" | none => "none"
  s!"\{ op := {op}, sz := {sz}, dst := {dst}, srcs := [{", ".intercalate (i.srcs.map src)}] }"

def asmIsaA64 : AsmIsaModel Instr Reg where
  leanNamespace := "Zig.Isa.A64"
  reviewed := false
  pin? := a64Pin?
  clobber? := a64Reg?
  vecClass := "w"
  isVec | .v _ => true | .x _ | .nzcv => false
  regName := a64RegName
  covers source stmts := do
    if source.contains ';' then
      throw (.uncovered "a template with ';': it separates statements on ELF targets and starts a \
        comment on Apple targets (write one instruction per line)")
    for stmt in stmts do
      if stmt.mnemonic == "mrs" then
        throw (.uncovered "'mrs' reads the environment: only a block of 'mrs' and hints alone is an \
          environment read (Air2Lean/AsmIsa.lean asmEnvBlock)")
      unless asmIsaA64Mnemonics.contains stmt.mnemonic do
        throw (.uncovered s!"instruction '{stmt.mnemonic}' is not modelled")
  decode := asmIsaA64Instr
  width i := i.sz.width
  kind := asmIsaA64Kind
  renderReg := asmIsaA64RenderReg
  renderInstr := asmIsaA64RenderInstr

end Air2Lean
