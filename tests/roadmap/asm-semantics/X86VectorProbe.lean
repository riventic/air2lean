import Air2Lean.AsmIsaBlock

/-!
# The x86_64 vector instructions of the model against the CPU (A02, `check-x86-vector.sh`)

    lean --run X86VectorProbe.lean check FILE

`FILE` is the output of `probe_x86_64_vector.zig`, one line for each native run of an instruction (its
format is in that file). For each line the translator's decoder (`asmIsaBlock`) reads the template of the
probe with the probe's operands, and the decoded block must pass the footprint check and give the native
result. So a line is evidence for the decoder, the assembler and the semantics together. A `v` form is decoded
with its second source in a register and in memory (the probe ran both). `check` fails unless every mnemonic
of the decoder (`x86VecMnemonics`) has a line.

**Mutants** (`assurance/mutation-map.json`, A02): the model with one deliberate error each. The native lines
must refute every one, else the probe could not have found that error:

- `"sources-swapped"`: every instruction takes its two sources in the other order.
- `"rounds-key-high"`: `sha256rnds2` takes the words of its rounds from the upper half of `xmm0`.
- `"rounds-key-order"`: `sha256rnds2` uses the two words in the other order.
- `"msg1-next-word"`: the fifth word of `sha256msg1` is the lowest one of the same register.
- `"msg2-old-words"`: the upper lanes of `sha256msg2` use the old words, not the two new ones.
- `"add-whole"`: `paddd` carries from lane to lane.
- `"align-bits"`: `palignr` shifts by bits.
- `"align-modulo"`: `palignr` reduces its amount modulo 32.
-/

open Air2Lean
open Zig.Isa hiding Block
open Zig.Isa.X86

namespace X86VectorProbe

/-! ## The probe's blocks -/

/-- An operand of the probe. -/
abbrev Op := String × String

def operands (ops : List Op) : Array AsmOperand :=
  (ops.map fun (name, constraint) => ({ constraint, name, ref := none } : AsmOperand)).toArray

/-- The template and the inputs of the instruction `m`, with the second source as the operand `src2`. -/
def template (m : String) (imm? : Option String) (src2 : String) : String × List Op :=
  let head := m ++ " " ++ (imm?.map (· ++ ", ")).getD ""
  if m.startsWith "v" then
    (head ++ "%[src2], %[src1], %[dst]", [("src1", "x"), ("src2", src2)])
  else (head ++ "%[src2], %[dst]", [("src1", "0"), ("src2", src2), ("xmm0", "{xmm0}")])

/-- A block with the output `dst` as the translator decodes and checks it. -/
def block (source : String) (inputs : List Op) (bits : Nat := 128) (dst : String := "=x") :
    Except String X86.Block := do
  match ← (asmIsaBlock "x86_64" source (operands [("dst", dst)]) (operands inputs) #[128]
      (inputs.map fun _ => bits).toArray #[] []).mapError (·.message) with
  | .regs .x86_64 b => return b
  | _ => throw "not a block of register instructions"

def decode (m : String) (imm? : Option String) (src2 : String) : Except String X86.Block :=
  let (source, inputs) := template m imm? src2
  block source inputs

/-! ## Rejections

Each block differs from an accepted one in one fact. -/

def rejects (b : Except String X86.Block) (reason : String) : Bool :=
  match b with
  | .ok _ => false
  | .error e => (e.splitOn reason).length > 1

def key : List Op := [("a", "0"), ("b", "x"), ("k", "{xmm0}")]

#guard (block "sha256rnds2 %[b], %[dst]" key).isOk
-- The implicit `xmm0` is not declared, or it is another register.
#guard rejects (block "sha256rnds2 %[b], %[dst]" (key.take 2)) "do not match the instructions"
#guard rejects (block "sha256rnds2 %[b], %[dst]" [("a", "0"), ("b", "x"), ("k", "{xmm1}")])
  "do not match the instructions"
-- The spelling with `xmm0` written out is not decoded.
#guard rejects (block "sha256rnds2 %%xmm0, %[b], %[dst]" key) "not the operands of the instruction"
-- An operand of a 64-bit type.
#guard rejects (block "sha256rnds2 %[b], %[dst]" key (bits := 64)) "64 bits"
-- The old destination is no input.
#guard rejects (block "paddd %[b], %[dst]" [("b", "x")]) "do not match the instructions"
-- A two-operand form with a memory operand, and the three-operand form of an instruction without one.
#guard rejects (block "paddd %[b], %[dst]" [("a", "0"), ("b", "m")]) "no multiple of 16"
#guard (block "vpaddd %[b], %[a], %[dst]" [("a", "x"), ("b", "m")]).isOk
#guard rejects (block "vsha256msg1 %[b], %[a], %[dst]" [("a", "x"), ("b", "x")]) "vsha256msg1"
-- The number of operands is the form's.
#guard rejects (block "paddd %[b], %[a], %[dst]" [("a", "x"), ("b", "x")]) "not the operands"
#guard rejects (block "vpaddd %[b], %[dst]" [("a", "0"), ("b", "x")]) "not the operands"
-- An immediate that is missing, is not the instruction's or has no encoding.
#guard (block "vpalignr $255, %[b], %[a], %[dst]" [("a", "x"), ("b", "x")]).isOk
#guard rejects (block "vpalignr %[b], %[a], %[dst]" [("a", "x"), ("b", "x")]) "an immediate"
#guard rejects (block "vpaddd $1, %[b], %[a], %[dst]" [("a", "x"), ("b", "x")]) "an immediate"
#guard rejects (block "vpalignr $256, %[b], %[a], %[dst]" [("a", "x"), ("b", "x")]) "no encoding at 8 bits"
-- A general register is no operand of a vector instruction.
#guard rejects (block "vpaddd %%rax, %[a], %[dst]" [("a", "x"), ("b", "x")]) "64 bits"

/-! ## The native lines -/

structure Line where
  mnemonic : String
  imm? : Option String
  /-- `SRC2`, `SRC1` and `XMM0` (0 where the line has none). -/
  args : List (BitVec 128)
  want : BitVec 128

def hexNat? (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.toList.foldlM (init := 0) fun n c =>
    ("0123456789abcdef".toList.findIdx? (· == c)).map (16 * n + ·)

def Line.parse? (text : String) : Option Line := do
  let [lhs, rhs] := text.splitOn " = " | none
  let mnemonic :: rest := lhs.splitOn " " | none
  let (imm?, values) := match rest with
    | w :: ws => if w.startsWith "$" then (some w, ws) else (none, rest)
    | [] => (none, [])
  let args ← values.mapM hexNat?
  guard (args.length == if mnemonic == "sha256rnds2" then 3 else 2)
  return { mnemonic, imm?, args := (args ++ [0]).take 3 |>.map (BitVec.ofNat 128)
           want := BitVec.ofNat 128 (← hexNat? rhs) }

/-! ## The comparison -/

/-- The function of a vector instruction on `SRC2`, `SRC1` and `XMM0`. -/
abbrev Eval := VecOp → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128

/-- The block's output with `eval` as the instructions' function. -/
def run (eval : Eval) (b : X86.Block) (l : Line) : BitVec 128 :=
  let step (s : State Reg) : Instr → State Reg
    | .vec op _ src2 src1 dst =>
      s.set .w128 dst (eval op (s.get .w128 src2) (s.get .w128 src1) (s.get .w128 xmm0))
    | i => i.step s
  let [src2, src1, key] := l.args | 0
  match b.outputs with
  | [(dst, w)] => ((b.instrs.foldl step (initState b.inputs [src1, src2, key])).get w dst).setWidth 128
  | _ => 0

def mutants : List (String × Eval) := [
  ("sources-swapped", fun op a b c => op.eval b a c),
  ("rounds-key-high", fun op a b c => match op with
    | .sha256rnds2 => op.eval a b (c >>> 64)
    | _ => op.eval a b c),
  ("rounds-key-order", fun op a b c => match op with
    | .sha256rnds2 => op.eval a b (ofLanes (lane c 1) (lane c 0) 0 0)
    | _ => op.eval a b c),
  ("msg1-next-word", fun op a b c => match op with
    | .sha256msg1 => op.eval b b c
    | _ => op.eval a b c),
  ("msg2-old-words", fun op a b c => match op with
    | .sha256msg2 =>
      let r := op.eval a b c
      let s := Zig.Sha2.smallSigma Zig.Sha2.sha256.sigma1
      ofLanes (lane r 0) (lane r 1) (lane b 2 + s (lane b 0)) (lane b 3 + s (lane b 1))
    | _ => op.eval a b c),
  ("add-whole", fun op a b c => match op with
    | .paddd => a + b
    | _ => op.eval a b c),
  ("align-bits", fun op a b c => match op with
    | .palignr n => ((b ++ a) >>> n.toNat).setWidth 128
    | _ => op.eval a b c),
  ("align-modulo", fun op a b c => match op with
    | .palignr n => (VecOp.palignr (n % 32)).eval a b c
    | _ => op.eval a b c)]

def check (path : System.FilePath) : IO UInt32 := do
  let mut bad := 0
  let mut lines : Array (Line × X86.Block) := #[]
  for text in ← IO.FS.lines path do
    let some l := Line.parse? text
      | IO.eprintln s!"not a line of the probe: {text}"; return 1
    for src2 in if l.mnemonic.startsWith "v" then ["x", "m"] else ["x"] do
      match decode l.mnemonic l.imm? src2 with
      | .error e => bad := bad + 1; IO.eprintln s!"{text}: {e}"
      | .ok b =>
        lines := lines.push (l, b)
        -- `run` with the model's function is the model.
        let got := run VecOp.eval b l
        let model := match l.args with
          | [src2, src1, key] => b.out [src1, src2, key] 0
          | _ => 0
        unless got == l.want && model == l.want do
          bad := bad + 1
          IO.eprintln s!"{text}: the model gives {model.toHex}"
  for m in x86VecMnemonics do
    unless lines.any (·.1.mnemonic == m) do
      bad := bad + 1
      IO.eprintln s!"no line of '{m}'"
  if bad != 0 then
    IO.eprintln s!"{bad} differences"
    return 1
  IO.println s!"the model of {x86VecMnemonics.length} vector mnemonics agrees with the CPU: \
    {lines.size} blocks"
  for (name, eval) in mutants do
    match lines.find? fun (l, b) => run eval b l != l.want with
    | some (l, _) => IO.println s!"mutant {name}: refuted by {l.mnemonic} {l.imm?.getD ""}"
    | none => IO.eprintln s!"mutant {name}: not refuted"; return 1
  return 0

end X86VectorProbe

def main (args : List String) : IO UInt32 := do
  if let ["check", path] := args then return ← X86VectorProbe.check path
  IO.eprintln "usage: X86VectorProbe.lean check FILE"
  return 2
