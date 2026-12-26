import Air2Lean.AsmIsa
import ZigLean.Isa.A64

/-!
# The aarch64 instruction model against the CPU (A02 phase 4, `check-a64.sh`)

    lean --run A64Probe.lean emit VERSION pinned|mixed base|crc
                                          the Zig probe of one group: one function per instance
    lean --run A64Probe.lean check FILE   compare the probes' output FILE (all groups) with the model
    lean --run A64Probe.lean env-emit     the Zig probe of the environment reads
    lean --run A64Probe.lean env-check OS FILE
                                          compare its output with `asmA64EnvRegs`

An instance is one instruction as a template spells it. `groups` renders every mnemonic of the
decoder at both sizes, with register, zero-register and immediate operands, shifts, extensions and
conditions, in up to three spellings (`%[d:w]`, `w0`, and `%[d]` for a 64-bit instruction). The
probe runs each on `inputs` (the old destination, three sources, the flags) and prints the whole
destination register and the flags after it. `check` decodes the same text with the translator's
decoder (`asmIsaA64Instr`) and requires, for every instance and input, exactly the model's
register and flags. So a row is evidence for the decoder, the assembler and the semantics
together.

**CPU features.** A group is the instructions that need one CPU feature (`Air2Lean/AsmFeatures.lean`),
`base` those that need none. Each is a probe of its own, built for a CPU with that feature and no
other, so a row is also evidence for the feature table.

**Backend.** The same instances run with every operand kind that the translator accepts
(`Operands`), compiled by each supported stock Zig with its LLVM backend; the outputs must be
identical. That is the evidence of the aarch64 row of `asmBackendTable`
(`Air2Lean/AsmBackends.lean`).

**Environment reads.** The second probe reads every system register of `asmA64EnvRegs`, in every
spelling and operand kind, in a process of its own. On a system of the register's list each read must
return; on any other one each must be an illegal instruction, so the lists are exact for the two
systems. The two reads of the counter must differ: the value is not a constant.

**Coverage.** `family_complete` (kernel-checked): every encodable operation of the model is, up to
its shift amount, in `family`; `check` fails unless an instance decodes to every member at every
size it has. So an operation added to the model without a probe fails here.

**Mutants** (`assurance/mutation-map.json`, A02): the model with one deliberate error each. The
native results must refute every one, else the probe could not have found that error:

- `"sub-borrow"`: `subs` and `sbcs` set C on a borrow (the x86 convention).
- `"w-upper-kept"`: a write to a `w` register keeps the upper half (the x86 8/16-bit rule).
- `"sxtw-unsigned"`: `sxtw` extends with zeros.
- `"condition-inverted"`: `csel` and its aliases select on the opposite condition.
- `"rev32-whole"`: `rev32` reverses all eight bytes.
- `"logic-flags-kept"`: `ands` and `bics` leave C and V as they were.
- `"shift-not-reduced"`: a register shift amount is not reduced modulo the size.
- `"div-zero-ones"`: a division by zero gives all ones (the RISC-V rule).
- `"sbfm-unsigned"`: `sbfx`, `sxtb` and their kind fill with zeros.
- `"bfm-clears"`: `bfi` and `bfxil` clear the bits outside the field.
- `"extr-swapped"`: `extr` takes its first source as the lower half.
- `"ccmp-flags-kept"`: a conditional compare whose condition fails keeps the flags.
- `"ccmp-unconditional"`: a conditional compare always compares.
- `"smull-unsigned"`: `smaddl` and its kind extend their factors with zeros.
- `"smulh-unsigned"`: `smulh` is `umulh`.
- `"crc-polynomial-swapped"`: `crc32*` uses the polynomial of `crc32c*` and the other way round.
- `"crc-unreflected"`: the data goes in highest bit first.
- `"crc-inverted"`: the checksum is inverted before and after, as the CRC-32 algorithm does around the
  whole message.
- `"crc-data-wide"`: `crc32b` and `crc32h` take in the 32 bits of the register.
-/

open Air2Lean hiding Op
open Zig.Isa hiding Block Fault
open Zig.Isa.A64

namespace A64Probe

/-! ## Instances -/

inductive Spelling where
  | modifier | literal | bare
  deriving DecidableEq

/-- Operand slot `r` (`d`, `a`, `b`, `c`, or `z` for the zero register) at a size. -/
def reg (sp : Spelling) (sz : Size) (r : Char) : String :=
  let s := if sz == .w then "w" else "x"
  if r == 'z' then s ++ "zr" else
  match sp with
  | .modifier => s!"%[{r}:{s}]"
  | .literal => s!"{s}{("dabc".toList.idxOf r)}"
  | .bare => if sz == .x then s!"%[{r}]" else s!"%[{r}:w]"

def conds : List String :=
  ["eq", "ne", "cs", "hs", "cc", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le",
   "al", "nv"]

/-- The instances at one size in one spelling. -/
def lines (sp : Spelling) (sz : Size) : List String :=
  let r := reg sp sz
  let bits := sz.width.bits
  let ops (rs : String) : String := ", ".intercalate (rs.toList.map r)
  let amounts := [0, 1, 7, bits - 1]
  let shifted (shs : List String) : List String :=
    shs.flatMap fun s => amounts.map fun k => s!", {s} #{k}"
  let extended : List (String × String) :=
    ["uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx"].flatMap fun e =>
      let m := if e.endsWith "x" then r 'b' else reg sp .w 'b'
      (m, s!", {e}") :: [0, 1, 4].map fun k => (m, s!", {e} #{k}")
  let addImms := ["#0", "#1", "#4095", "#4096", "#0xfff000", "#1, lsl #12", "#4095, lsl #12",
    "#7, lsl #0"]
  let logicImms := match sz with
    | .w => ["#1", "#-2", "#0x55555555", "#0x0f0f0f0f", "#0x7fffffff", "#0x80000001", "#0xff00"]
    | .x => ["#1", "#-2", "#0x5555555555555555", "#0x00ff00ff00ff00ff", "#0x7fffffffffffffff",
        "#0x8000000000000001", "#0xffffffff", "#0x0000fffe0000fffe"]
  let movImms := match sz with
    | .w => ["#0", "#1", "#0x10000", "#0xffff0000", "#-1", "#-65537", "#0x55555555",
        "#-2147483648", "#4294967295"]
    | .x => ["#0", "#1", "#0x1234000000000000", "#-1", "#-65537", "#0x5555555555555555",
        "#0xffffffff", "#-9223372036854775808", "#18446744073709551615"]
  let wideShifts := (List.range (bits / 16)).map (16 * ·)
  -- add and sub
  (["add", "adds", "sub", "subs"].flatMap fun m =>
    ["dab", "dba", "daz", "dzb", "zab", "ddb", "dad", "ddd"].map (s!"{m} {ops ·}") ++
    (shifted ["lsl", "lsr", "asr"]).map (s!"{m} {ops "dab"}{·}") ++
    extended.map (fun (b, e) => s!"{m} {ops "da"}, {b}{e}") ++
    addImms.map (s!"{m} {ops "da"}, {·}")) ++
  (["cmp", "cmn"].flatMap fun m =>
    ["ab", "az", "zb"].map (s!"{m} {ops ·}") ++
    (shifted ["lsl", "lsr", "asr"]).map (s!"{m} {ops "ab"}{·}") ++
    extended.map (fun (b, e) => s!"{m} {ops "a"}, {b}{e}") ++
    addImms.map (s!"{m} {ops "a"}, {·}")) ++
  (["neg", "negs"].flatMap fun m =>
    ["db", "dz", "dd"].map (s!"{m} {ops ·}") ++
    (shifted ["lsl", "lsr", "asr"]).map (s!"{m} {ops "db"}{·}")) ++
  (["adc", "adcs", "sbc", "sbcs"].flatMap fun m =>
    ["dab", "daz", "dzb", "zab"].map (s!"{m} {ops ·}")) ++
  (["ngc", "ngcs"].map fun m => s!"{m} {ops "db"}") ++
  -- logic
  (["and", "ands", "orr", "eor", "bic", "bics", "orn", "eon"].flatMap fun m =>
    ["dab", "daz", "dzb", "zab", "ddd"].map (s!"{m} {ops ·}") ++
    (shifted ["lsl", "lsr", "asr", "ror"]).map (s!"{m} {ops "dab"}{·}")) ++
  (["and", "ands", "orr", "eor"].flatMap fun m => logicImms.map (s!"{m} {ops "da"}, {·}")) ++
  logicImms.map (s!"orr {ops "dz"}, {·}") ++ logicImms.map (s!"tst {ops "a"}, {·}") ++
  (["tst " ++ ops "ab", "mvn " ++ ops "db"].flatMap fun i =>
    i :: (shifted ["lsl", "lsr", "asr", "ror"]).map (i ++ ·)) ++
  ["db", "dz", "zb"].map (s!"mov {ops ·}") ++ movImms.map (s!"mov {ops "d"}, {·}") ++
  -- shifts
  (["lsl", "lsr", "asr", "ror"].flatMap fun m =>
    ["dab", "daz", "dzb", "dda"].map (s!"{m} {ops ·}") ++
    amounts.map (s!"{m} {ops "da"}, #{·}")) ++
  -- one source
  ((["clz", "cls", "rbit", "rev", "rev16"] ++ if sz == .x then ["rev32"] else []).flatMap fun m =>
    ["da", "dd", "dz"].map (s!"{m} {ops ·}")) ++
  -- multiply and divide
  (["madd", "msub"].flatMap fun m => ["dabc", "dabz", "dddd"].map (s!"{m} {ops ·}")) ++
  (["mul", "mneg", "udiv", "sdiv"].flatMap fun m =>
    ["dab", "dba", "daz", "ddb"].map (s!"{m} {ops ·}")) ++
  -- wide moves
  (["movz", "movn", "movk"].flatMap fun m =>
    s!"{m} {ops "d"}, #65535" :: wideShifts.map (s!"{m} {ops "d"}, #0x1234, lsl #{·}")) ++
  -- conditional selects
  (["csel", "csinc", "csinv", "csneg"].flatMap fun m => conds.map (s!"{m} {ops "dab"}, {·}")) ++
  ["csel", "csinc"].map (s!"{·} {ops "dzb"}, lt") ++
  ((conds.filter fun c => c != "al" && c != "nv").flatMap fun c =>
    ["cset", "csetm"].map (s!"{·} {ops "d"}, {c}") ++
    ["cinc", "cinv", "cneg"].map (s!"{·} {ops "da"}, {c}")) ++
  -- bit-field moves
  (["ubfm", "sbfm", "bfm"].flatMap fun m =>
    s!"{m} {ops "dd"}, #7, #11" :: [0, 1, 8, bits - 1].flatMap fun immr =>
      [0, 7, 15, 30, bits - 1].map fun imms => s!"{m} {ops "da"}, #{immr}, #{imms}") ++
  (["ubfx", "sbfx", "bfxil", "ubfiz", "sbfiz", "bfi"].flatMap fun m =>
    s!"{m} {ops "dz"}, #3, #5" ::
      [(0, 1), (0, 8), (0, bits), (4, 16), (7, 9), (1, bits - 1), (bits - 1, 1)].map
        fun (lsb, width) => s!"{m} {ops "da"}, #{lsb}, #{width}") ++
  ["ubfx", "sbfiz"].map (s!"{·} {ops "za"}, #3, #5") ++
  ((["sxtb", "sxth"] ++ if sz == .x then ["sxtw"] else ["uxtb", "uxth"]).flatMap fun m =>
    ["a", "d", "z"].map fun n => s!"{m} {ops "d"}, {reg sp .w (n.toList.headD 'z')}") ++
  (["dab", "dba", "daa", "dza", "daz"].flatMap fun rs =>
    amounts.map fun k => s!"extr {ops rs}, #{k}") ++
  -- conditional compares
  (["ccmp", "ccmn"].flatMap fun m =>
    (conds.zipIdx.flatMap fun (c, k) =>
      [s!"{m} {ops "ab"}, #{k % 16}, {c}", s!"{m} {ops "a"}, #{k * 7 % 32}, #{(k + 5) % 16}, {c}"]) ++
    (List.range 16).map (fun f => s!"{m} {ops "ab"}, #{f}, ne") ++
    [s!"{m} {ops "a"}, #31, #0, hs", s!"{m} {ops "az"}, #4, eq", s!"{m} {ops "zb"}, #8, lt"]) ++
  -- long multiplies: 32-bit factors, 64-bit results
  if sz == .w then [] else
    let long (d n m : Char) : String := s!"{r d}, {reg sp .w n}, {reg sp .w m}"
    (["smaddl", "umaddl", "smsubl", "umsubl"].flatMap fun m =>
      [s!"{m} {long 'd' 'a' 'b'}, {r 'c'}", s!"{m} {long 'd' 'a' 'b'}, {r 'z'}",
       s!"{m} {long 'd' 'd' 'd'}, {r 'd'}"]) ++
    (["smull", "umull", "smnegl", "umnegl"].flatMap fun m =>
      [s!"{m} {long 'd' 'a' 'b'}", s!"{m} {long 'd' 'b' 'd'}", s!"{m} {long 'd' 'a' 'z'}"]) ++
    (["smulh", "umulh"].flatMap fun m => ["dab", "dba", "ddb", "daz"].map (s!"{m} {ops ·}")) ++
    ["nop", "yield", "sev", "sevl", "isb", "isb sy", "hint #0", "hint #1", "hint #4", "hint #5"]

/-- The CRC32 instructions: the checksum is a `w` register, so is data of at most 32 bits. -/
def crcLines (sp : Spelling) : List String :=
  ["crc32", "crc32c"].flatMap fun m =>
    [("b", Size.w), ("h", .w), ("w", .w), ("x", .x)].flatMap fun (s, sz) =>
      ["dab", "dba", "daz", "dzb", "zab", "ddd"].map fun rs =>
        let r := rs.toList
        s!"{m}{s} {reg sp .w r[0]!}, {reg sp .w r[1]!}, {reg sp sz r[2]!}"

/-- The groups of instances (module comment), in the order of the native rows. -/
def groups : List (String × List String) :=
  [("base", [Size.w, .x].flatMap fun sz =>
      ([Spelling.modifier, .literal] ++ if sz == .x then [Spelling.bare] else []).flatMap (lines · sz)),
   ("crc", [Spelling.modifier, .literal, .bare].flatMap crcLines)]

def instances : List String := groups.flatMap (·.2)

/-! ## Inputs -/

def samples : Array (BitVec 64) :=
  #[0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff,
    0x100000000, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0x0123456789abcdef,
    0xdeadbeefcafebabe]

/-- The inputs: every pair of samples as `a` and `b`; `d`, `c` and the flags vary with them. -/
def inputs : Array (Array (BitVec 64)) :=
  let n := samples.size
  (Array.range (n * n)).map fun k =>
    #[samples[(k * 5 + 1) % n]!, samples[k / n]!, samples[k % n]!, samples[(k * 7 + 3) % n]!,
      BitVec.ofNat 64 ((k * 11 + k / n) % 16) <<< 28]

/-! ## The native probe -/

/-- How the probe declares the operands. `pinned`: each in its own `x` register (`{xN}`), at 64
bits. `mixed`: `d`, `a` and `c` in registers of the compiler's choice (`r`), `b` pinned, and each
source 32 bits wide (`b` then as `{w2}`) if the template reads only its `w` register; a template
that names registers itself runs on clobbered ones, loaded from `r` operands. -/
inductive Operands where
  | pinned | mixed
  deriving DecidableEq

/-- The input of slot `r` (`a`, `b`, `c`), number `k`, as Zig writes it. -/
def input (o : Operands) (t : String) (r : Char) (k : Nat) : String :=
  let tokens := (t.splitOn " ").flatMap (·.splitOn ",")
  let literal := !t.toList.contains '%'
  let wide := o == .pinned || literal || tokens.any fun s => s == s!"%[{r}]" || s == s!"%[{r}:x]"
  let pinned := o == .pinned || (k == 2 && !literal)
  let constraint := if !pinned then "r" else if wide then s!"\{x{k}}" else s!"\{w{k}}"
  let value := if wide then s!"i[{k}]" else s!"@as(u32, @truncate(i[{k}]))"
  s!"[{r}] \"{constraint}\" ({value})"

/-- The probe of `instances` for Zig `version` (0.14.1 writes clobbers as strings). -/
def emit (version : String) (o : Operands) (instances : List String) : IO Unit := do
  IO.println "// Generated by tests/roadmap/asm-semantics/A64Probe.lean; not committed."
  IO.println "const std = @import(\"std\");"
  for (t, k) in instances.toArray.zipIdx do
    let scratch := o == .mixed && !t.toList.contains '%'
    let (d, d0, g, f) :=
      if o == .pinned then ("={x0}", "{x0}", "={x4}", "{x4}")
      else if scratch then ("=r", "r", "=r", "r") else ("=r", "0", "=r", "r")
    let text := if !scratch then t else
      s!"mov x0, %[d0]\\nmov x1, %[a]\\nmov x2, %[b]\\nmov x3, %[c]\\n{t}\\nmov %[d], x0"
    let names := "nzcv" :: if scratch then ["x0", "x1", "x2", "x3"] else []
    let clobbers := if version == "0.14.1" then ", ".intercalate (names.map fun n => s!"\"{n}\"")
      else s!".\{ {", ".intercalate (names.map fun n => s!".{n} = true")} }"
    IO.println s!"fn case{k}(i: *const [5]u64, o: *[2]u64) void \{\
      \n    var d: u64 = undefined;\
      \n    var g: u64 = undefined;\
      \n    asm volatile (\"msr nzcv, %[f]\\n{text}\\nmrs %[g], nzcv\"\
      \n        : [d] \"{d}\" (d), [g] \"{g}\" (g),\
      \n        : [d0] \"{d0}\" (i[0]), {input o t 'a' 1}, {input o t 'b' 2}, {input o t 'c' 3}, \
      [f] \"{f}\" (i[4]),\
      \n        : {clobbers});\
      \n    o.* = .\{ d, g };\n}"
  IO.println "const fns = [_]*const fn (*const [5]u64, *[2]u64) void{"
  for k in [0:instances.length] do IO.println s!"    case{k},"
  IO.println "};"
  IO.println "const inputs = [_][5]u64{"
  for i in inputs do
    IO.println s!"    .\{ {", ".intercalate (i.toList.map fun v => toString v.toNat)} },"
  IO.println "};"
  IO.println "var buf: [128 << 20]u8 = undefined;\
    \npub fn main() void {\
    \n    var n: usize = 0;\
    \n    for (fns) |f| for (&inputs) |*i| {\
    \n        var o: [2]u64 = undefined;\
    \n        f(i, &o);\
    \n        n += (std.fmt.bufPrint(buf[n..], \"{x} {x}\\n\", .{ o[0], o[1] }) catch unreachable).len;\
    \n    };\
    \n    std.debug.print(\"{s}\", .{buf[0..n]});\
    \n}"

/-! ## The model -/

/-- The template's operands: `d`, `a`, `b`, `c` in `x0` to `x3`, all 64 bits wide. -/
def decode (t : String) : Except String Instr := do
  let [stmt] ← asmTemplateStmts "aarch64" t | throw "not one statement"
  (asmIsaA64Instr #["d", "a", "b", "c"] #[.reg (.x 0), .reg (.x 1), .reg (.x 2), .reg (.x 3)]
    #[.w64, .w64, .w64, .w64] stmt).mapError (·.message)

def initial (i : Array (BitVec 64)) : State Reg := fun
  | .reg (.x n) => (i[n.val]?.getD 0).setWidth 128
  | .reg .nzcv => i[4]!.setWidth 128
  | _ => 0

def hex (v : BitVec 64) : String := String.ofList (Nat.toDigits 16 v.toNat)

/-- The probe's line for the state after an instruction. -/
def row (s : State Reg) : String :=
  s!"{hex (s.get .w64 (.reg (.x 0)))} {hex (s.get .w64 flagsLoc)}"

/-! ## Coverage -/

/-- An operation up to its shift amount, and up to the flags of a conditional compare. The two
cases of a bit-field move (`BfOp.eval`) stay apart. -/
def norm : Op → Op
  | .addSub s f (.shift sh _) => .addSub s f (.shift sh 0)
  | .addSub s f (.ext e _) => .addSub s f (.ext e 0)
  | .logic op i f sh _ => .logic op i f sh 0
  | .bitfield op r s => .bitfield op (if r ≤ s then 0 else 1) 0
  | .extr _ => .extr 0
  | .condCmp s _ c => .condCmp s (.ofBits 0) c
  | op => op

def bools : List Bool := [false, true]

def allConds : List Cond :=
  [.eq, .ne, .cs, .cc, .mi, .pl, .vs, .vc, .hi, .ls, .ge, .lt, .gt, .le, .al, .nv]

def family : List Op :=
  (bools.flatMap fun s => bools.flatMap fun f =>
    [Shift.lsl, .lsr, .asr].map (fun sh => .addSub s f (.shift sh 0)) ++
    [Ext.uxtb, .uxth, .uxtw, .uxtx, .sxtb, .sxth, .sxtw, .sxtx].map (fun e =>
      .addSub s f (.ext e 0)) ++ [.adcSbc s f]) ++
  (bools.flatMap fun i => [Shift.lsl, .lsr, .asr, .ror].flatMap fun sh =>
    .logic .and i true sh 0 :: [LogicOp.and, .orr, .eor].map (fun op => .logic op i false sh 0)) ++
  [Shift.lsl, .lsr, .asr, .ror].map .shift ++
  [UnOp.clz, .cls, .rbit, .rev, .rev16, .rev32].map .un ++
  bools.map .mulAdd ++ bools.map .div ++
  ([MovOp.movz, .movn, .movk].flatMap fun op => [0, 16, 32, 48].map fun k => .movWide op k) ++
  ([SelOp.csel, .csinc, .csinv, .csneg].flatMap fun op =>
    allConds.map (.sel op)) ++
  ([BfOp.ubfm, .sbfm, .bfm].flatMap fun op => [0, 1].map fun r => .bitfield op r 0) ++
  [.extr 0] ++ (bools.flatMap fun s => allConds.map (.condCmp s (.ofBits 0))) ++
  (bools.flatMap fun s => bools.map (.mulAddLong s)) ++ bools.map .mulHigh ++
  (bools.flatMap fun c => [Width.w8, .w16, .w32, .w64].map (.crc32 c)) ++ [.hint]

/-- Every encodable operation is in the family. -/
theorem family_complete {op : Op} {sz : Size} {dst : Option (Loc Reg)} {srcs : List Src}
    (h : op.encodable sz dst srcs = true) : norm op ∈ family := by
  cases op with
  | addSub s f m =>
    cases m with
    | shift sh k =>
      have : sh ≠ .ror := by
        rintro rfl
        dsimp only [Op.encodable] at h
        split at h <;> simp_all
      show Op.addSub s f (.shift sh 0) ∈ family
      cases sh <;> first | exact absurd rfl this | (cases s <;> cases f <;> decide)
    | ext e k =>
      show Op.addSub s f (.ext e 0) ∈ family
      cases s <;> cases f <;> cases e <;> decide
  | adcSbc s f => cases s <;> cases f <;> decide
  | logic op i f sh k =>
    have : f = true → op = .and := by
      intro hf
      simp only [Op.encodable, Bool.and_eq_true] at h
      simpa [hf] using h.1
    show Op.logic op i f sh 0 ∈ family
    cases f
    · cases op <;> cases i <;> cases sh <;> decide
    · cases this rfl
      cases i <;> cases sh <;> decide
  | shift sh => cases sh <;> decide
  | un op => cases op <;> decide
  | mulAdd s => cases s <;> decide
  | div s => cases s <;> decide
  | movWide op k =>
    simp only [Op.encodable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hk : k < 64 := Nat.lt_of_lt_of_le h.1.2 (by cases sz <;> decide)
    have : k = 0 ∨ k = 16 ∨ k = 32 ∨ k = 48 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> cases op <;> decide
  | sel op c => cases op <;> cases c <;> decide
  | bitfield op r s =>
    show Op.bitfield op (if r ≤ s then 0 else 1) 0 ∈ family
    split <;> cases op <;> decide
  | extr k => exact show Op.extr 0 ∈ family by decide
  | condCmp s f c =>
    show Op.condCmp s (.ofBits 0) c ∈ family
    cases s <;> cases c <;> decide
  | mulAddLong s t => cases s <;> cases t <;> decide
  | mulHigh s => cases s <;> decide
  | crc32 c data => cases c <;> cases data <;> first | decide | simp [Op.encodable] at h
  | hint => decide

/-- Does the operation exist at the size? -/
def atSize (op : Op) (sz : Size) : Bool :=
  match op with
  | .un .rev32 | .mulAddLong .. | .mulHigh _ | .hint => sz == .x
  | .crc32 .. => sz == .w
  | .movWide _ k => k < sz.width.bits
  | _ => true

/-! ## Mutants -/

def mapFlags (g : Flags → Flags) (s : State Reg) : State Reg :=
  s.set .w64 flagsLoc (g (.ofBits (s.get .w64 flagsLoc))).toBits

/-- `crc32*` with its step changed. -/
def mapCrc (g : {n : Nat} → (BitVec 32 → BitVec n → BitVec 32) → BitVec 32 → BitVec n → BitVec 32)
    (i : Instr) (s : State Reg) : State Reg :=
  match i.op, i.dst with
  | .crc32 c data, some l =>
    let v := i.vals s
    s.set .w32 l (g (Zig.Crc.crc32 (if c then Zig.Crc.castagnoli else Zig.Crc.ieee)) (arg 32 v 0)
      (arg data.bits v 1))
  | _, _ => i.step s

/-- The mutated models (module comment). -/
def mutants : List (String × (Instr → State Reg → State Reg)) := [
  ("sub-borrow", fun i s => match i.op with
    | .addSub true true _ | .adcSbc true true => mapFlags (fun f => { f with c := !f.c }) (i.step s)
    | _ => i.step s),
  ("w-upper-kept", fun i s => match i.sz, i.dst with
    | .w, some l => (i.step s).set .w64 l
        ((s.get .w64 l &&& 0xffffffff00000000) ||| ((i.step s).get .w64 l &&& 0xffffffff))
    | _, _ => i.step s),
  ("sxtw-unsigned", fun i s => match i.op with
    | .addSub b f (.ext .sxtw k) => { i with op := .addSub b f (.ext .uxtw k) : Instr }.step s
    | _ => i.step s),
  ("condition-inverted", fun i s => match i.op with
    | .sel op c => { i with op := .sel op c.invert : Instr }.step s
    | _ => i.step s),
  ("rev32-whole", fun i s => match i.op with
    | .un .rev32 => { i with op := .un .rev : Instr }.step s
    | _ => i.step s),
  ("logic-flags-kept", fun i s => match i.op with
    | .logic _ _ true _ _ =>
      let old := Flags.ofBits (s.get .w64 flagsLoc)
      mapFlags (fun f => { f with c := old.c, v := old.v }) (i.step s)
    | _ => i.step s),
  ("shift-not-reduced", fun i s => match i.op, i.dst with
    | .shift _, some l =>
      if ((i.vals s)[1]?.getD 0).toNat ≥ i.sz.width.bits then s.set .w64 l 0 else i.step s
    | _, _ => i.step s),
  ("div-zero-ones", fun i s => match i.op, i.dst with
    | .div _, some l =>
      if (i.vals s)[1]?.getD 0 == 0 then s.set i.sz.width l (BitVec.allOnes _) else i.step s
    | _, _ => i.step s),
  ("sbfm-unsigned", fun i s => match i.op with
    | .bitfield .sbfm r t => { i with op := .bitfield .ubfm r t : Instr }.step s
    | _ => i.step s),
  ("bfm-clears", fun i s => match i.op with
    | .bitfield .bfm r t =>
      { i with op := .bitfield .ubfm r t, srcs := i.srcs.drop 1 : Instr }.step s
    | _ => i.step s),
  ("extr-swapped", fun i s => match i.op with
    | .extr _ => { i with srcs := i.srcs.reverse : Instr }.step s
    | _ => i.step s),
  ("ccmp-flags-kept", fun i s => match i.op with
    | .condCmp b _ c => { i with op := .condCmp b (.ofBits (s.get .w64 flagsLoc)) c : Instr }.step s
    | _ => i.step s),
  ("ccmp-unconditional", fun i s => match i.op with
    | .condCmp b f _ => { i with op := .condCmp b f .al : Instr }.step s
    | _ => i.step s),
  ("smull-unsigned", fun i s => match i.op with
    | .mulAddLong true b => { i with op := .mulAddLong false b : Instr }.step s
    | _ => i.step s),
  ("smulh-unsigned", fun i s => match i.op with
    | .mulHigh true => { i with op := .mulHigh false : Instr }.step s
    | _ => i.step s),
  ("crc-polynomial-swapped", fun i s => match i.op with
    | .crc32 c data => { i with op := .crc32 (!c) data : Instr }.step s
    | _ => i.step s),
  ("crc-unreflected", mapCrc fun step acc data => step acc data.reverse),
  ("crc-inverted", mapCrc fun step acc data => ~~~(step (~~~acc) data)),
  ("crc-data-wide", fun i s => match i.op with
    | .crc32 c .w8 | .crc32 c .w16 => { i with op := .crc32 c .w32 : Instr }.step s
    | _ => i.step s)]

/-! ## The comparison -/

/-- The first input on which `step` and the native rows from `base` differ. -/
def mismatch? (native : Array String) (base : Nat) (step : State Reg → State Reg) :
    Option (Nat × String) :=
  (List.range inputs.size).findSome? fun k =>
    let want := row (step (initial inputs[k]!))
    if native[base + k]? == some want then none else some (k, want)

def check (path : System.FilePath) : IO UInt32 := do
  let native ← IO.FS.lines path
  let insts := instances.toArray
  let mut bad := 0
  let mut decoded : Array (Nat × Instr) := #[]
  for (t, n) in insts.zipIdx do
    match decode t with
    | .error e => bad := bad + 1; IO.eprintln s!"'{t}': {e}"
    | .ok i =>
      decoded := decoded.push (n, i)
      if let some (k, want) := mismatch? native (n * inputs.size) i.step then
        bad := bad + 1
        IO.eprintln s!"'{t}' on {inputs[k]!.map hex}: model {want}, \
          native {native[n * inputs.size + k]?.getD "(no row)"}"
  unless native.size == insts.size * inputs.size do
    bad := bad + 1
    IO.eprintln s!"{native.size} native rows, not {insts.size} * {inputs.size}"
  for op in family do
    for sz in [Size.w, .x] do
      if atSize op sz && !decoded.any fun (_, i) => i.sz == sz && norm i.op == op then
        bad := bad + 1
        IO.eprintln s!"no instance probes {reprStr op} at {sz.width.bits} bits"
  let used := (insts.toList.map fun t => (t.splitOn " ").headD "").eraseDups
  for m in asmIsaA64Mnemonics do
    unless used.contains m do
      bad := bad + 1
      IO.eprintln s!"no instance uses the mnemonic '{m}'"
  if bad != 0 then
    IO.eprintln s!"{bad} differences"
    return 1
  IO.println s!"the A64 model agrees with the CPU: {insts.size} instances of {family.length} \
    operations on {inputs.size} inputs, result and flags"
  for (name, step) in mutants do
    match decoded.findSome? fun (n, i) =>
        (mismatch? native (n * inputs.size) (step i)).map (insts[n]!, ·) with
    | some (t, k, _) => IO.println s!"mutant {name}: refuted by '{t}' on {inputs[k]!.map hex}"
    | none => IO.eprintln s!"mutant {name}: not refuted"; return 1
  return 0

/-! ## Environment reads -/

/-- The spellings of a read: the operand with and without its modifier, the register's name in both
cases, the compiler's and a pinned register, and a hint before it. -/
def envSpellings (r : String) : List (String × String) :=
  [(s!"mrs %[r], {r}", "=r"), (s!"mrs %[r:x], {r.toUpper}", "={x9}"),
   (s!"isb\\n mrs %[r], {r}", "=r")]

def envInstances : List (AsmEnvReg × String × String) :=
  asmA64EnvRegs.flatMap fun r => (envSpellings r.name).map (r, ·)

/-- Each instance runs in a child process: a trap is a line of the output, not the end of it. -/
def envEmit : IO Unit := do
  IO.println "// Generated by tests/roadmap/asm-semantics/A64Probe.lean; not committed.\
    \nconst std = @import(\"std\");\
    \npub const std_options: std.Options = .{ .enable_segfault_handler = false };\
    \nextern \"c\" fn fork() c_int;\
    \nextern \"c\" fn waitpid(c_int, *c_int, c_int) c_int;\
    \nextern \"c\" fn _exit(c_int) noreturn;"
  for ((_, t, c), k) in envInstances.zipIdx do
    IO.println s!"fn read{k}() u64 \{\
      \n    return asm volatile (\"{t}\"\
      \n        : [r] \"{c}\" (-> u64),\
      \n    );\n}"
  IO.println "fn run(comptime f: fn () u64) void {\
    \n    const pid = fork();\
    \n    if (pid == 0) {\
    \n        std.mem.doNotOptimizeAway(f());\
    \n        _exit(0);\
    \n    }\
    \n    var status: c_int = 0;\
    \n    _ = waitpid(pid, &status, 0);\
    \n    std.debug.print(\"{d}\\n\", .{status});\
    \n}\
    \npub fn main() void {"
  for k in [0:envInstances.length] do IO.println s!"    run(read{k});"
  let some counter := envInstances.findIdx? (·.1.name == "cntvct_el0") | throw (.userError "no counter")
  IO.println s!"    const first = read{counter}();\
    \n    while (read{counter}() == first) \{}\
    \n    std.debug.print(\"counter\\n\", .\{});\n}"

/-- The wait status of a child that an illegal instruction killed (`SIGILL`). -/
def sigill : String := "4"

def envCheck (os : String) (path : System.FilePath) : IO UInt32 := do
  let native ← IO.FS.lines path
  let mut bad := 0
  for ((r, t, _), k) in envInstances.zipIdx do
    let want := if r.os.contains os then "0" else sigill
    unless native[k]? == some want do
      bad := bad + 1
      IO.eprintln s!"'{t}' on {os}: status {native[k]?.getD "(no row)"}, not {want}"
  unless native[envInstances.length]? == some "counter" do
    bad := bad + 1
    IO.eprintln "the counter did not change"
  if bad != 0 then return 1
  let traps := (asmA64EnvRegs.filter (!·.os.contains os)).length
  IO.println s!"{os}: {asmA64EnvRegs.length - traps} registers can be read, {traps} trap, as the \
    allowlist says ({envInstances.length} reads)"
  return 0

end A64Probe

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", version, operands, group] =>
    if let (some o, some instances) := ([("pinned", A64Probe.Operands.pinned), ("mixed", .mixed)].lookup
        operands, A64Probe.groups.lookup group) then
      A64Probe.emit version o instances
      return 0
  | ["check", path] => return ← A64Probe.check path
  | ["env-emit"] => A64Probe.envEmit; return 0
  | ["env-check", os, path] => return ← A64Probe.envCheck os path
  | _ => pure ()
  IO.eprintln "usage: A64Probe.lean emit VERSION pinned|mixed base|crc | check FILE | env-emit | \
    env-check OS FILE"
  return 2
