import Limbs.Gen

/-!
# The generated aarch64 asm blocks against the compiled ones (A02, `native.sh`)

    lean --run Runner.lean FILE

`FILE` is the output of `native.zig`: `add a0..a3 b0..b3 r0..r3 carry` and `rem n d r`. Each row's
inputs go through the generated `add256` (on a memory of three blocks) and `rem32`; the results must
be the native ones.

Mutants (`assurance/mutation-map.json`, A02): the generated block with one instruction changed. The
native rows must refute each one:

- `"carry-dropped"`: the second `adcs` is an `adds`.
- `"limb-swapped"`: the third `adcs` adds the fourth limb of `b`.
- `"flag-inverted"`: `cset` with `cc`, the x86 reading of a borrow.
- `"quotient-returned"`: `mov` in place of `msub`.
-/

open Zig Zig.Isa Zig.Isa.A64

namespace Limbs.Native

def hex? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (init := 0) fun n c => do
    let d ← if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    return 16 * n + d

def region (l : List (BitVec 64)) : Array Byte := l.foldl (fun bs v => bs ++ Enc.encode v) #[]

/-- The four limbs at `out` after `add256`, then its result. -/
def add (xs : List (BitVec 64)) : Option (List (BitVec 64)) := do
  let block (l : List (BitVec 64)) := (region l, 8, BlockKind.global)
  let m := Mem.ofGlobals .fresh [block [0, 0, 0, 0], block (xs.take 4), block (xs.drop 4)]
  let some (.ok (carry, m')) := ((add256 ⟨some 0, 0⟩ ⟨some 1, 0⟩ ⟨some 2, 0⟩).run m).run | none
  let out ← m'.blocks[0]?
  let limbs ← (List.range 4).mapM fun i =>
    match (Enc.decode (α := BitVec 64) (out.bytes.extract (8 * i) (8 * i + 8))).run with
    | some (.ok v) => some v
    | _ => none
  return limbs ++ [carry]

def rem (xs : List (BitVec 64)) : Option (List (BitVec 64)) :=
  match (rem32 ((xs[0]?.getD 0).setWidth 32) ((xs[1]?.getD 0).setWidth 32)).run with
  | some (.ok r) => some [r.setWidth 64]
  | _ => none

structure Row where
  isAdd : Bool
  inputs : List (BitVec 64)
  outputs : List (BitVec 64)

def row? (line : String) : Option Row := do
  let kind :: words := line.splitOn " " | none
  let words := (← words.mapM hex?).map (BitVec.ofNat 64)
  match kind, words.length with
  | "add", 13 => some ⟨true, words.take 8, words.drop 8⟩
  | "rem", 3 => some ⟨false, words.take 2, words.drop 2⟩
  | _, _ => none

/-- Block `b` with instruction `k` changed. -/
def change (b : A64.Block) (k : Nat) (f : Instr → Instr) : A64.Block :=
  { b with instrs := b.instrs.modify k f }

def addBlock : A64.Block := airIsa_1378607901_block
def remBlock : A64.Block := airIsa_3548619926_block

/-- The mutated blocks, each with the function it belongs to. -/
def mutants : List (String × Bool × A64.Block) := [
  ("carry-dropped", true, change addBlock 1 fun i => { i with op := .addSub false true (.shift .lsl 0) }),
  ("limb-swapped", true, change addBlock 2 fun i =>
    { i with srcs := i.srcs.take 1 ++ ((addBlock.instrs[3]?.map (·.srcs.drop 1)).getD []) }),
  ("flag-inverted", true, change addBlock 4 fun i => match i.op with
    | .sel op c => { i with op := .sel op c.invert }
    | _ => i),
  ("quotient-returned", false, change remBlock 1 fun i =>
    { i with op := .logic .orr false false .lsl 0, srcs := [.zr, .loc (.reg (.x 17))] })]

/-- The outputs of a block in the order of a row: `r0` to `r3` and the carry, or the result. -/
def outputs (isAdd : Bool) (b : A64.Block) (xs : List (BitVec 64)) : List (BitVec 64) :=
  (if isAdd then [1, 2, 3, 4, 0] else [0]).map (b.out xs)

def main (path : System.FilePath) : IO UInt32 := do
  let mut rows : Array Row := #[]
  for line in ← IO.FS.lines path do
    let some r := row? line | IO.eprintln s!"not a row: {line}"; return 1
    rows := rows.push r
  for isAdd in [true, false] do
    if (rows.filter (·.isAdd == isAdd)).size < 1000 then
      IO.eprintln "too few rows"; return 1
  for r in rows do
    let model := if r.isAdd then add r.inputs else rem r.inputs
    if model != some r.outputs then
      IO.eprintln s!"{if r.isAdd then "add256" else "rem32"} {r.inputs}: model {model}, native {r.outputs}"
      return 1
  IO.println s!"the generated blocks agree with the native ones on {rows.size} rows"
  for (isAdd, b) in [(true, addBlock), (false, remBlock)] do
    if rows.any fun r => r.isAdd == isAdd && outputs isAdd b r.inputs != r.outputs then
      IO.eprintln "the unchanged block is refuted"; return 1
  for (name, isAdd, b) in mutants do
    match rows.find? fun r => r.isAdd == isAdd && outputs isAdd b r.inputs != r.outputs with
    | some r => IO.println s!"mutant {name}: refuted by {r.inputs}"
    | none => IO.eprintln s!"mutant {name}: not refuted"; return 1
  return 0

end Limbs.Native

def main : List String → IO UInt32
  | [path] => Limbs.Native.main path
  | _ => IO.eprintln "usage: Runner.lean FILE" *> pure 2
