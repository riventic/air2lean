/-! # CPU features of inline-asm instructions (A02, premise ASM-09)

The single table from an instruction mnemonic to the CPU features it needs, for every target with
inline asm (`x86_64`, `aarch64`). Data and a statement scanner only: `Check.lean`'s
`checkAsmCpuFeatures` compares the features of every instruction of every asm block (allowlisted
or declared by a device contract) with the `features` of the profile the program is translated
for, which are the features of the CPU the compiler targeted (`zig-patch/air-json/json.zig`
writes `target.cpu.features`).

Why it matters: an instruction's encoding on a CPU without its feature is another instruction
or a fault. `lzcnt` (`F3 0F BD`) on a CPU without LZCNT executes as `bsr` (Intel SDM vol. 2A,
LZCNT: the `F3` prefix is ignored), so `lzcnt(1)` is 0 there, not 63; `tzcnt` without BMI1
executes as `bsf`; `popcnt` and `rdrand` are #UD. A model of the instruction is therefore sound
only on a CPU with the feature.

**Fail closed.** An instruction that is not in the table is rejected, never taken as needing no
feature. So is every statement that is not an instruction of the table: a directive (`.byte`), a
label (`1:`, `nop : popcnt …`, whose `nop` is a label), a symbol assignment (`nop = 1`), a
comment, an upper-case mnemonic. Statements end at a newline, a carriage return or `;` (LLVM's
`AsmLexer` and `MCAsmInfo::SeparatorString`); an aarch64 template with `%%` is rejected, as
`%%` separates statements on Apple targets (`AArch64MCAsmInfoDarwin`). A prefix (`rep`, `lock`)
changes the instruction it stands before (`rep bsf` is `tzcnt` on a CPU with BMI1, `rep bsr` is
`lzcnt`), so it is accepted only before the instructions it is defined for, and never at the end
of a template, where it would prefix the compiler's next instruction.

**Feature names** are Zig's `std.Target.<arch>.Feature` names (`lib/std/Target/x86.zig`,
`aarch64.zig`), which are LLVM's `SubtargetFeature` names (`llvm/lib/Target/X86/X86.td`,
`AArch64/AArch64Features.td`) and the spelling of `profile.features`.

**Sources.**
* x86_64: the feature column of the Zig compiler's own encoding table,
  `src/codegen/x86_64/encodings.zon` (0.17.1; its rows over general registers, memory and
  immediates; for a mnemonic without such a row, its rows over `xmm` registers), which agrees
  with the CPUID feature flag of each instruction's entry in the Intel
  SDM vol. 2. Two rows are stricter than that file: `cmpxchg16b` needs `cx16` (LLVM `X86.td`
  `HasCX16`, CPUID.01H:ECX[13]; the file says none), and `rdtscp` is left out (CPUID.80000001H:
  EDX[27]; no Zig/LLVM feature names it, so the profile cannot show it).
* The **x86-64 base** is not listed as a requirement: every CPU that runs 64-bit code has CMOV,
  CX8, FXSR, MMX, SSE, SSE2 and the TSC (System V x86-64 psABI, micro-architecture level
  x86-64-v1; AMD64 APM vol. 1). So `cmov`, `pause`, `mfence` and `rdtsc` need nothing here,
  although the encoding table marks `cmov`. ASM-09 is about the CPU that runs the program;
  `-mcpu=x86_64-cmov` changes what the compiler emits, not what an x86-64 CPU has. The levels
  x86-64-v2 (`cx16`, `sahf`, `popcnt`, `crc32`) and x86-64-v3 (`bmi`, `bmi2`, `lzcnt`, `movbe`)
  are not base.
* aarch64: the Arm ARM (DDI 0487) base A64 instructions (section C6.2: no `FEAT_` condition;
  `src/codegen/aarch64/instructions.zon` gives them no `.requires`) and `FEAT_CRC32` for the
  `crc32*` family (Zig/LLVM `crc`). What a read of a system register (`mrs`) needs depends on the
  register: the table has the ones that every Armv8.0-A CPU has (`asmA64SysRegs`), and any other
  register is rejected by name. A write (`msr`) is not in the table.

`tests/roadmap/asm-semantics/feature_table.py` compares `air2lean --print-asm-feature-table`
with both Zig files.

The table is by mnemonic, for instructions over general registers, memory and immediates, and for the
vector instructions of the instruction model on `xmm` registers. It
does not decode operands: `movq` with an `%xmm` operand is the SSE2 instruction, which is base
too, and a VEX vector instruction on `ymm` registers can need another feature (`vpaddd`: AVX2); the
instruction model has no `ymm` operand. Other vector, x87 and system instructions are not in the table. -/
namespace Air2Lean

/-- Instructions with one feature requirement. -/
structure AsmFeatureRow where
  /-- Lower-case mnemonics, as the template spells them. -/
  mnemonics : List String
  /-- AT&T (x86_64): the mnemonic may carry one operand-size suffix `b`, `w`, `l` or `q`. -/
  sized : Bool := false
  /-- A prefix (`rep`, `lock`): the instructions (mnemonics without size suffix) it may stand
  before. The rest of its statement, or else the next statement, is the prefixed instruction. -/
  prefixOf : List String := []
  /-- The CPU features the instructions need beyond the target's base ISA. -/
  features : List String
  deriving Repr

/-- The x86 condition codes of `setcc` and `cmovcc`. -/
private def x86Conditions : List String :=
  ["a", "ae", "b", "be", "c", "e", "g", "ge", "l", "le", "na", "nae", "nb", "nbe", "nc", "ne",
   "ng", "nge", "nl", "nle", "no", "np", "ns", "nz", "o", "p", "pe", "po", "s", "z"]

/-- x86_64, AT&T syntax (see the module comment for the sources). -/
def asmFeaturesX86_64 : List AsmFeatureRow := [
  -- 8086 to 80486 integer instructions: in every x86-64 CPU.
  { mnemonics := ["adc", "add", "and", "bsf", "bsr", "bswap", "bt", "btc", "btr", "bts", "cmp",
      "cmpxchg", "dec", "div", "idiv", "imul", "in", "inc", "lea", "mov", "mul", "neg", "not",
      "or", "out", "pop", "push", "rcl", "rcr", "rol", "ror", "sal", "sar", "sbb", "shl", "shld",
      "shr", "shrd", "sub", "test", "xadd", "xchg", "xor",
      -- string instructions (`stosb`, `movsq`)
      "cmps", "lods", "movs", "scas", "stos"],
    sized := true, features := [] },
  { mnemonics := ["clc", "cld", "cmc", "cpuid", "nop", "stc", "std"], features := [] },
  -- Prefixes, with the instructions they are defined for (Intel SDM vol. 2B, REP/REPE/REPNE and
  -- LOCK). Before any other instruction the prefix byte selects another one (`F3 0F BC`, `rep
  -- bsf`, is `tzcnt`) or faults.
  { mnemonics := ["rep"], prefixOf := ["cmps", "lods", "movs", "scas", "stos", "nop"],
    features := [] },                                                     -- `rep nop` is `pause`
  { mnemonics := ["repe", "repz", "repne", "repnz"], prefixOf := ["cmps", "scas"], features := [] },
  { mnemonics := ["lock"], prefixOf := ["adc", "add", "and", "btc", "btr", "bts", "cmpxchg",
      "cmpxchg8b", "cmpxchg16b", "dec", "inc", "neg", "not", "or", "sbb", "sub", "xadd", "xchg",
      "xor"], features := [] },
  { mnemonics := x86Conditions.map ("set" ++ ·), features := [] },
  -- x86-64 base (x86-64-v1): CMOV, CX8, SSE (`sfence`), SSE2 (`lfence`, `mfence`; `pause` is
  -- `rep nop` on an older CPU), TSC.
  { mnemonics := x86Conditions.map ("cmov" ++ ·), sized := true, features := [] },
  { mnemonics := ["cmpxchg8b", "lfence", "mfence", "sfence", "pause", "rdtsc"], features := [] },
  -- Not base: each needs its CPUID feature.
  { mnemonics := ["lzcnt"], sized := true, features := ["lzcnt"] },       -- else runs as `bsr`
  { mnemonics := ["popcnt"], sized := true, features := ["popcnt"] },     -- else #UD
  { mnemonics := ["tzcnt", "andn", "bextr", "blsi", "blsmsk", "blsr"], sized := true,
    features := ["bmi"] },                                                -- `tzcnt` else runs as `bsf`
  { mnemonics := ["bzhi", "mulx", "pdep", "pext", "rorx", "sarx", "shlx", "shrx"], sized := true,
    features := ["bmi2"] },
  { mnemonics := ["adcx", "adox"], sized := true, features := ["adx"] },
  { mnemonics := ["movbe"], sized := true, features := ["movbe"] },
  { mnemonics := ["crc32"], sized := true, features := ["crc32"] },
  { mnemonics := ["rdrand"], sized := true, features := ["rdrnd"] },
  { mnemonics := ["rdseed"], sized := true, features := ["rdseed"] },
  { mnemonics := ["rdfsbase", "rdgsbase", "wrfsbase", "wrgsbase"], sized := true,
    features := ["fsgsbase"] },
  { mnemonics := ["rdpid"], features := ["rdpid"] },
  { mnemonics := ["lahf", "sahf"], features := ["sahf"] },                -- absent in early 64-bit CPUs
  { mnemonics := ["cmpxchg16b"], features := ["cx16"] },
  -- Vector instructions on `xmm` registers (`Zig.Isa.X86.VecOp`). A `v` form is the VEX encoding.
  { mnemonics := ["paddd"], features := [] },                             -- SSE2: base
  { mnemonics := ["palignr"], features := ["ssse3"] },
  { mnemonics := ["vpaddd", "vpalignr"], features := ["avx"] },
  { mnemonics := ["sha256rnds2", "sha256msg1", "sha256msg2"], features := ["sha"] }]

/-- aarch64 (see the module comment for the sources). -/
def asmFeaturesAarch64 : List AsmFeatureRow := [
  -- Armv8.0-A base A64 instructions over general registers.
  { mnemonics := ["nop", "yield", "isb", "sev", "sevl", "hint", "rev", "rev16", "rev32",
      "clz", "cls", "rbit", "udiv", "sdiv"], features := [] },
  -- The other instructions and aliases of the instruction model (`Air2Lean/AsmIsaA64.lean`), Armv8.0-A
  -- base. (`tests/roadmap/asm-semantics/check-a64.sh` assembles every form with `-mcpu=generic`.)
  { mnemonics := ["add", "adds", "sub", "subs", "cmp", "cmn", "neg", "negs", "adc", "adcs", "sbc",
      "sbcs", "ngc", "ngcs", "and", "ands", "orr", "eor", "bic", "bics", "orn", "eon", "tst", "mvn",
      "mov", "movz", "movn", "movk", "lsl", "lsr", "asr", "ror", "madd", "msub", "mul", "mneg", "csel",
      "csinc", "csinv", "csneg", "cset", "csetm", "cinc", "cinv", "cneg",
      "ubfm", "sbfm", "bfm", "ubfx", "sbfx", "bfxil", "ubfiz", "sbfiz", "bfi", "uxtb", "uxth", "sxtb",
      "sxth", "sxtw", "extr", "ccmp", "ccmn", "smaddl", "umaddl", "smsubl", "umsubl", "smull", "umull",
      "smnegl", "umnegl", "smulh", "umulh"], features := [] },
  -- Of the registers `asmA64SysRegs` (`asmWordInstrs` rejects any other).
  { mnemonics := ["mrs"], features := [] },
  -- FEAT_CRC32 (optional in Armv8.0-A).
  { mnemonics := ["crc32b", "crc32h", "crc32w", "crc32x", "crc32cb", "crc32ch", "crc32cw",
      "crc32cx"], features := ["crc"] }]

/-- The system registers that `mrs` may read (lower case; the assembler ignores the case): in every
Armv8.0-A CPU (Arm ARM D19.2: no `FEAT_` condition; the encoding of an ID register that a CPU does not
define reads as 0). -/
def asmA64SysRegs : List String :=
  ["tpidr_el0", "tpidrro_el0", "dczid_el0", "ctr_el0", "cntvct_el0", "cntfrq_el0", "midr_el1",
   "id_aa64pfr0_el1", "id_aa64pfr1_el1", "id_aa64dfr0_el1", "id_aa64dfr1_el1", "id_aa64afr0_el1",
   "id_aa64afr1_el1", "id_aa64isar0_el1", "id_aa64isar1_el1", "id_aa64mmfr0_el1", "id_aa64mmfr1_el1",
   "id_aa64mmfr2_el1"]

/-- The feature table of each target architecture with inline asm. -/
def asmFeatureTable : List (String × List AsmFeatureRow) :=
  [("x86_64", asmFeaturesX86_64), ("aarch64", asmFeaturesAarch64)]

/-- The architecture of the asm tables for a dialect's `arch` (empty: a legacy profile without a
target, the x86_64 reference model, premise PRF-01). -/
def asmTargetArch (arch : String) : String := if arch.isEmpty then "x86_64" else arch

/-- Every feature name that a row of some table requires: the names
`--assume-asm-cpu-features` accepts. -/
def asmKnownFeatures : List String :=
  (asmFeatureTable.flatMap fun (_, rows) => rows.flatMap (·.features)).eraseDups

/-- The row of `mnemonic` on `arch` and the mnemonic of the row it matched: the exact mnemonic,
else (a `sized` row) the mnemonic without one AT&T size suffix. -/
def asmFeatureRow? (arch mnemonic : String) : Option (String × AsmFeatureRow) := do
  let rows ← asmFeatureTable.lookup (asmTargetArch arch)
  match rows.find? (·.mnemonics.contains mnemonic) with
  | some row => some (mnemonic, row)
  | none =>
    match mnemonic.toList.reverse with
    | suffix :: stem =>
      let stem := String.ofList stem.reverse
      if ['b', 'w', 'l', 'q'].contains suffix then
        (stem, ·) <$> rows.find? fun row => row.sized && row.mnemonics.contains stem
      else none
    | [] => none

/-! ### Text

The scanner and the decoder read a template by recursion on its characters, and by no `String` function with an
iterator or a well-founded recursion (`splitOn`, `trimAscii`, `contains`, `toNat?`): the kernel evaluates them where a
certificate states the allowlist entry of a block (`Air2Lean/CertAsm.lean`). -/

/-- The pieces of `cs` between the characters that satisfy `p`; empty pieces are kept. -/
def asmCut (p : Char → Bool) (cs : List Char) : List (List Char) :=
  let (pieces, last) := cs.foldl (init := (([] : List (List Char)), ([] : List Char)))
    fun (pieces, piece) c => if p c then (piece :: pieces, []) else (pieces, c :: piece)
  (last :: pieces).reverse.map List.reverse

/-- `asmCut` without the empty pieces. -/
def asmPieces (p : Char → Bool) (cs : List Char) : List (List Char) :=
  (asmCut p cs).filter (!·.isEmpty)

/-- `cs` without white space at its ends. -/
def asmTrim (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Is the character `c` twice in a row in the list? -/
def asmTwice (c : Char) : List Char → Bool
  | a :: rest => a == c && rest.head? == some c || asmTwice c rest
  | [] => false

/-- The number that the decimal digits `cs` write; `none` for another character or none at all. -/
def asmNat? (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)

/-- The words of a template, statement by statement; `none` ends a statement. A statement ends
at a newline, a carriage return or `;` (LLVM `AsmLexer`, `MCAsmInfo::SeparatorString`). -/
private def asmWords (template : List Char) : List (Option String) :=
  (asmPieces (fun c => c == '\n' || c == '\r' || c == ';') template).flatMap fun statement =>
    (asmPieces Char.isWhitespace statement).map (some ∘ String.ofList) ++ [none]

/-- One instruction (or prefix) of a template, as the statement scanner reads it. -/
structure AsmStmt where
  /-- The mnemonic as the template spells it (`divl`). -/
  mnemonic : String
  /-- The mnemonic of the feature row it matched: without its AT&T size suffix (`div`). -/
  stem : String
  features : List String
  /-- A prefix (`rep`, `lock`): the next entry is the instruction it stands before. -/
  isPrefix : Bool
  /-- The operand text, cut at commas (empty for a prefix). -/
  operands : List String
  deriving Repr

/-- The instructions of a template's words. `pending` is the prefix before the next instruction
(its mnemonic and `prefixOf`); `mnemonic` holds where the next word is a mnemonic: at the start
of a statement and after a prefix. The other words are operands. -/
private def asmWordInstrs (arch : String) : Option (String × List String) → Bool →
    List (Option String) → Except String (List AsmStmt)
  | some (p, _), _, [] =>
    throw s!"prefix '{p}' ends the template: it would prefix the instruction after the asm"
  | none, _, [] => pure []
  | pending, _, none :: words => asmWordInstrs arch pending true words
  | pending, false, some _ :: words => asmWordInstrs arch pending false words
  | pending, true, some word :: words => do
    let some (stem, row) := asmFeatureRow? arch word
      | throw s!"instruction '{word}' is not in the CPU-feature table of target \
          '{asmTargetArch arch}' (Air2Lean/AsmFeatures.lean)"
    if let some (p, allowed) := pending then
      unless allowed.contains stem do
        throw s!"prefix '{p}' before '{word}': the prefix is defined only before {allowed} \
          (before another instruction it selects a different one, `rep bsf` is `tzcnt`)"
    if let some (some next) := words.head? then
      if next.startsWith ":" || next.startsWith "=" then
        throw s!"'{word} {next}' is a label or a symbol assignment, not an instruction"
    let isPrefix := !row.prefixOf.isEmpty
    let rest ← asmWordInstrs arch (if isPrefix then some (word, row.prefixOf) else none) isPrefix
      words
    -- The operands: the other words of the statement, cut at commas.
    let operandText := " ".intercalate ((words.takeWhile (·.isSome)).filterMap id)
    let operands := if isPrefix then [] else
      ((asmCut (· == ',') operandText.toList).map asmTrim |>.filter (!·.isEmpty)).map String.ofList
    if stem == "mrs" && !(operands[1]?.any fun r => asmA64SysRegs.contains r.toLower) then
      throw s!"'{word} {operandText}': the system register is not in the CPU-feature table \
        (Air2Lean/AsmFeatures.lean asmA64SysRegs)"
    pure ({ mnemonic := word, stem, features := row.features, isPrefix, operands } :: rest)

/-- The instructions of an asm template on `arch`, in order: mnemonic, CPU features and operand
text. An empty template has no instruction. An error names the first word that is not an
instruction of the table, or the construct that hides one (fail closed; see the module comment).
The one statement scanner: the CPU-feature check and the instruction decoder
(`Air2Lean/AsmIsa.lean`) both read its result. -/
def asmTemplateStmts (arch template : String) : Except String (List AsmStmt) := do
  if asmTargetArch arch == "aarch64" && asmTwice '%' template.toList then
    throw "an aarch64 template with '%%': '%%' separates statements on Apple targets (LLVM \
      AArch64MCAsmInfoDarwin), so its instructions are not known"
  asmWordInstrs arch none true (asmWords template.toList)

/-- Does the template end with the x86 direction flag set? `std` sets it, `cld` clears it; no
other instruction of the table writes DF (`popf`, `iret` are not in it, so a template with one is
rejected by the feature check). A template that does not scan is `false` here: the feature check
rejects it. On every other target there is no direction flag. -/
def asmLeavesDirectionFlagSet (arch template : String) : Bool :=
  asmTargetArch arch == "x86_64" &&
    match asmTemplateStmts arch template with
    | .ok stmts => stmts.foldl (init := false) fun df s =>
        if s.stem == "std" then true else if s.stem == "cld" then false else df
    | .error _ => false

/-- The instructions of an asm template on `arch`, in order, each with the features it needs
(`asmTemplateStmts`). -/
def asmTemplateInstrs (arch template : String) : Except String (List (String × List String)) :=
  (asmTemplateStmts arch template).map fun stmts => stmts.map fun s => (s.mnemonic, s.features)

end Air2Lean
