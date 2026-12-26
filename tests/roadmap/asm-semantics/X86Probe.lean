import Air2Lean.AsmBackends
import ZigLean.Isa.X86

/-!
# The x86_64 instruction model against the CPU (A02, `check-x86.sh`)

    lean --run X86Probe.lean emit         the Zig probe: every instance on every input
    lean --run X86Probe.lean check FILE   compare the probe's output FILE with the model

An instance is one instruction with its operands in named registers, in memory or immediate. The
instances are every form of the model (`asmIsaForms`: each constructor, operation, width and operand
kind, complete by the theorems next to it), with every immediate of `asmIsaProbeImms`, and each
form of two registers also with one register in both places. The probe runs each on `inputs` and
prints the whole registers `rax`, `rdx`, `rcx` and `rbx`, two memory cells and whether the
instruction raised #DE. `check` decodes the same text with the translator's decoder
(`asmIsaInstr`) and requires exactly the model's values and fault, so a row is evidence for the
result, for the bits that a narrow write keeps or clears, for the registers that the instruction
leaves alone and for the fault condition in both directions. Where the model gives no result
(`Fault.unspecified`: `bsr` and `bsf` of zero), only the absence of a fault is required.

How a backend assembles the spellings of an instruction is the other row of the premise
(`check-assembler.py`). The string instructions have their own rows (`probe_x86_64.zig`).

**Mutants** (`assurance/mutation-map.json`, A02): the model with one deliberate error each, which the
native results must refute:

- `"dword-upper-kept"`: a 32-bit register write keeps the upper half.
- `"word-zero-extended"`: an 8- or 16-bit register write clears the bits above it.
- `"dword-memory-extended"`: a 32-bit write to memory changes the four bytes after it.
- `"sub-operands-swapped"`: `sub` subtracts the destination from the source (the Intel order).
- `"immediate-zero-extended"`: a negative immediate of a 64-bit instruction is not sign-extended.
- `"lzcnt-is-bsr"`: `lzcnt` gives the index of the highest bit, as its encoding does without LZCNT.
- `"tzcnt-zero-source"`: `tzcnt` of zero is 0.
- `"div-results-swapped"`: `div` puts the remainder in `rax`.
- `"div-overflow-unchecked"`: a quotient that does not fit does not fault.
- `"div-byte-dividend"`: the byte form divides `al`, not `ax`.
-/

open Air2Lean hiding Op
open Zig.Isa hiding Block Fault
open Zig.Isa.X86

namespace X86Probe

/-! ## Instances -/

/-- The registers of the operand slots; `rax` and `rdx` are the implicit operands of `div`. -/
def slotReg : Nat → Reg
  | 0 => .gpr 1
  | _ => .gpr 3

/-- A form with its operands: register slot `j` in `slot j`, memory slot `j` in cell `j`. -/
def place (slot : Nat → Reg) (imm : Int) : Instr → Instr :=
  isaMap (fun | .vreg j => .reg (slot j) | l => l) fun _ => BitVec.ofInt 64 imm

/-- The instance as AT&T text with its size suffix; memory cell `j` is the operand `%[mj]`. -/
def render (imm : Int) (i : Instr) : String :=
  let w := isaInstrWidth i
  let arg : Src → String
    | .imm _ => s!"${imm}"
    | .loc (.reg r) => s!"%%{x86RegNameAt r w}"
    | .loc (.mem j) => s!"%[m{j}]"
    | .loc _ => "?"
  s!"{isaStem i}{x86SizeSuffix w} {", ".intercalate ((isaExplicit i).map arg)}"

def instancesOf (form : Instr) : List (String × Instr) :=
  let regs := asmIsaRegSlots form
  let slots := slotReg ::
    -- One register in both places; the implicit operands of `div` as its divisor.
    (if regs.length == 2 then [fun _ => .gpr 1] else []) ++
    (match form with | .div _ (.vreg _) => [fun _ => .gpr 0, fun _ => .gpr 2] | _ => [])
  let imms := if (isaExplicit form).any fun | .imm _ => true | _ => false then
    asmIsaProbeImms (isaInstrWidth form) else [0]
  slots.flatMap fun slot => imms.map fun v =>
    let i := place slot v form
    (render v i, i)

def instances : Array (String × Instr) := (asmIsaForms.flatMap instancesOf).toArray

/-! ## Inputs -/

def samples : Array (BitVec 64) :=
  #[0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff,
    0x100000000, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0x0123456789abcdef,
    0xdeadbeefcafebabe]

/-- The state's cells, in the order of the probe's rows. -/
def cells : List (Loc Reg) := [rax, rdx, .reg (slotReg 0), .reg (slotReg 1), .mem 0, .mem 1]

/-- The inputs, a value for each cell: every pair of samples in the two register slots, every pair in
every mix of slots with a memory cell. `rdx` is 0 or 1 in two of three inputs, so that `div`
has inputs with and without a fault. -/
def inputs : Array (Array (BitVec 64)) :=
  let n := samples.size
  (Array.range (n * n)).map fun k =>
    #[samples[(k * 5 + 1) % n]!, if k % 3 < 2 then BitVec.ofNat 64 (k % 3) else samples[(k * 7 + 3) % n]!,
      samples[k / n]!, samples[k % n]!, samples[(k / n + 5) % n]!, samples[(k % n + 7) % n]!]

/-! ## The native probe -/

/-- The cell operands as addresses: the probe's memory cells are its last two outputs. -/
def native (t : String) : String := (t.replace "%[m0]" "32(%%rdi)").replace "%[m1]" "40(%%rdi)"

/-- The probe. A #DE arrives as SIGFPE: its handler sets `r9` and goes on at the address in `r8`, the
end of the instruction. -/
def emit : IO Unit := do
  IO.println "// Generated by tests/roadmap/asm-semantics/X86Probe.lean; not committed.\
    \nconst std = @import(\"std\");\
    \nconst linux = std.os.linux;\
    \n\
    \n/// `gregs[r8]`, `gregs[r9]` and `gregs[rip]` of the kernel's `ucontext_t`.\
    \nfn onFpe(_: linux.SIG, _: *const linux.siginfo_t, context: ?*anyopaque) callconv(.c) void {\
    \n    const words: [*]u64 = @ptrCast(@alignCast(context.?));\
    \n    words[6] = 1;\
    \n    words[21] = words[5];\
    \n}\
    \n\
    \nfn run(comptime text: []const u8, i: *const [6]u64, o: *[7]u64) void {\
    \n    o[4] = i[4];\
    \n    o[5] = i[5];\
    \n    asm volatile (\"xorl %%r9d, %%r9d\\nleaq 1f(%%rip), %%r8\\nmovq (%%rsi), %%rax\\n\" ++\
    \n            \"movq 8(%%rsi), %%rdx\\nmovq 16(%%rsi), %%rcx\\nmovq 24(%%rsi), %%rbx\\n\" ++ text ++\
    \n            \"\\n1:\\nmovq %%rax, (%%rdi)\\nmovq %%rdx, 8(%%rdi)\\nmovq %%rcx, 16(%%rdi)\\n\" ++\
    \n            \"movq %%rbx, 24(%%rdi)\\nmovq %%r9, 48(%%rdi)\"\
    \n        :\
    \n        : [i] \"{rsi}\" (i),\
    \n          [o] \"{rdi}\" (o),\
    \n        : .{ .rax = true, .rbx = true, .rcx = true, .rdx = true, .r8 = true, .r9 = true, .memory = true, .cc = true });\
    \n}\
    \n\
    \n/// Without the instruction, `lzcnt` and `tzcnt` run as `bsr` and `bsf`.\
    \nfn cpuid(leaf: u32) [2]u32 {\
    \n    var b: u32 = undefined;\
    \n    var c: u32 = undefined;\
    \n    asm volatile (\"cpuid\"\
    \n        : [b] \"={ebx}\" (b),\
    \n          [c] \"={ecx}\" (c),\
    \n        : [leaf] \"{eax}\" (leaf),\
    \n          [sub] \"{ecx}\" (@as(u32, 0)),\
    \n        : .{ .rax = true, .rdx = true });\
    \n    return .{ b, c };\
    \n}\
    \n\
    \nconst texts = [_][]const u8{"
  for (t, _) in instances do IO.println s!"    \"{native t}\","
  IO.println "};\nconst inputs = [_][6]u64{"
  for i in inputs do
    IO.println s!"    .\{ {", ".intercalate (i.toList.map fun v => toString v.toNat)} },"
  IO.println "};\
    \nvar buf: [64 << 20]u8 = undefined;\
    \npub fn main() void {\
    \n    const lzcnt = cpuid(0x80000001)[1] >> 5 & 1;\
    \n    const popcnt = cpuid(1)[1] >> 23 & 1;\
    \n    const bmi = cpuid(7)[0] >> 3 & 1;\
    \n    if (lzcnt & popcnt & bmi == 0) @panic(\"the CPU has no lzcnt, popcnt or tzcnt\");\
    \n    const act: linux.Sigaction = .{\
    \n        .handler = .{ .sigaction = onFpe },\
    \n        .mask = std.mem.zeroes(linux.sigset_t),\
    \n        .flags = linux.SA.SIGINFO,\
    \n    };\
    \n    if (linux.sigaction(.FPE, &act, null) != 0) @panic(\"sigaction\");\
    \n    var n: usize = 0;\
    \n    @setEvalBranchQuota(100000);\
    \n    inline for (texts) |text| for (&inputs) |*i| {\
    \n        var o: [7]u64 = undefined;\
    \n        run(text, i, &o);\
    \n        for (o) |v| n += (std.fmt.bufPrint(buf[n..], \"{x} \", .{v}) catch unreachable).len;\
    \n        buf[n - 1] = '\\n';\
    \n    };\
    \n    std.debug.print(\"{s}\", .{buf[0..n]});\
    \n}"

/-! ## The model -/

def decode (t : String) : Except String Instr := do
  let [stmt] ← asmTemplateStmts "x86_64" t | throw "not one statement"
  (asmIsaInstr #["m0", "m1"] #[.mem 0, .mem 1] #[.w64, .w64] stmt).mapError (·.message)

def initial (i : Array (BitVec 64)) : State Reg := fun l => (i[cells.idxOf l]?.getD 0).setWidth 128

def hex (v : BitVec 64) : String := String.ofList (Nat.toDigits 16 v.toNat)

/-- One instruction's semantics: the fault on a state, and the state after it. -/
structure Sem where
  fault : Instr → State Reg → Option Zig.Isa.Fault := Instr.fault
  step : Instr → State Reg → State Reg := Instr.step

/-- The probe's line, or what it ends with if the values are not determined. -/
inductive Want where
  | row (line : String)
  | flag (fault : String)

def Want.holds : Want → String → Bool
  | .row line, got => got == line
  | .flag f, got => got.endsWith (" " ++ f)

def want (m : Sem) (i : Instr) (input : Array (BitVec 64)) : Want :=
  let s := initial input
  match m.fault i s with
  | some .trap => .flag "1"
  | some .unspecified => .flag "0"
  | none =>
    let t := m.step i s
    .row (" ".intercalate (cells.map (fun l => hex (t.get .w64 l)) ++ ["0"]))

/-! ## Mutants -/

/-- The register that a `bin`, `un` or `cnt` instruction writes. -/
def written? : Instr → Option (Width × Loc Reg)
  | .bin _ w _ d | .un _ w d | .cnt _ w _ d => some (w, d)
  | _ => none

/-- The instruction's write to a location of `w` bits, with the bits above them from `upper`. -/
def withUpper (w : Width) (register : Bool) (upper : BitVec 64 → BitVec 64) (i : Instr)
    (s : State Reg) : State Reg :=
  let t := i.step s
  match written? i with
  | some (w', l) =>
    if w' = w && l.isMem != register then
      let mask := (BitVec.allOnes w.bits).setWidth 64
      t.set .w64 l ((t.get .w64 l &&& mask) ||| (upper (s.get .w64 l) &&& ~~~mask))
    else t
  | none => t

def mutants : List (String × Sem) := [
  ("dword-upper-kept", { step := withUpper .w32 true id }),
  ("word-zero-extended", { step := withUpper .w16 true fun _ => 0 }),
  ("dword-memory-extended", { step := withUpper .w32 false fun _ => 0 }),
  ("sub-operands-swapped", { step := fun i s => match i with
    | .bin .sub w a b => s.set w b (a.val s w - s.get w b)
    | _ => i.step s }),
  ("immediate-zero-extended", { step := fun i s => match i with
    | .bin op .w64 (.imm v) d => (Instr.bin op .w64 (.imm (v &&& 0xffffffff)) d).step s
    | _ => i.step s }),
  ("lzcnt-is-bsr", { step := fun i s => match i with
    | .cnt .lzcnt w a d => (Instr.cnt .bsr w a d).step s
    | _ => i.step s }),
  ("tzcnt-zero-source", { step := fun i s => match i with
    | .cnt .tzcnt w a d => if s.get w a = 0 then s.set w d 0 else i.step s
    | _ => i.step s }),
  ("div-results-swapped", { step := fun i s =>
    let t := i.step s
    match i with
    | .div .w8 _ => t
    | .div w _ => (t.set w rax (t.get w rdx)).set w rdx (t.get w rax)
    | _ => t }),
  ("div-overflow-unchecked", { fault := fun i s => match i with
    | .div w src => if s.get w src = 0 then some .trap else none
    | _ => i.fault s }),
  ("div-byte-dividend", { step := fun i s => match i with
    | .div .w8 _ => i.step (s.set .w16 rax ((s.get .w8 rax).setWidth 16))
    | _ => i.step s })]

/-! ## The comparison -/

/-- The first input on which the model `m` and the native rows of instance `n` differ. -/
def mismatch? (rows : Array String) (m : Sem) (n : Nat) (i : Instr) : Option Nat :=
  (List.range inputs.size).find? fun k =>
    !(rows[n * inputs.size + k]?.any (want m i inputs[k]!).holds)

def check (path : System.FilePath) : IO UInt32 := do
  let rows ← IO.FS.lines path
  let mut bad := 0
  unless rows.size == instances.size * inputs.size do
    bad := bad + 1
    IO.eprintln s!"{rows.size} native rows, not {instances.size} * {inputs.size}"
  for ((t, i), n) in instances.zipIdx do
    match decode t with
    | .error e => bad := bad + 1; IO.eprintln s!"'{t}': {e}"
    | .ok j =>
      unless i == j do
        bad := bad + 1
        IO.eprintln s!"'{t}' decodes to {repr j}, not {repr i}"
      if let some k := mismatch? rows {} n j then
        bad := bad + 1
        let line := match want {} j inputs[k]! with
          | .row l => l
          | .flag f => s!"fault {f}"
        IO.eprintln s!"'{t}' on {inputs[k]!.map hex}: model {line}, \
          native {rows[n * inputs.size + k]?.getD "(no row)"}"
  if bad != 0 then
    IO.eprintln s!"{bad} differences"
    return 1
  let faults := rows.foldl (fun c r => if r.endsWith " 1" then c + 1 else c) 0
  IO.println s!"the x86_64 model agrees with the CPU: {instances.size} instances of \
    {asmIsaForms.length} forms on {inputs.size} inputs, {faults} rows with #DE"
  for (name, m) in mutants do
    match instances.zipIdx.findSome? fun ((t, i), n) => (mismatch? rows m n i).map (t, ·) with
    | some (t, k) => IO.println s!"mutant {name}: refuted by '{t}' on {inputs[k]!.map hex}"
    | none => IO.eprintln s!"mutant {name}: not refuted"; return 1
  return 0

end X86Probe

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit"] => X86Probe.emit; return 0
  | ["check", path] => return ← X86Probe.check path
  | _ => pure ()
  IO.eprintln "usage: X86Probe.lean emit | check FILE"
  return 2
