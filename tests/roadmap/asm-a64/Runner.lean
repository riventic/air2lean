import Limbs.Gen

/-!
# The generated aarch64 asm blocks against the compiled ones (A02, `native.sh`)

    lean --run Runner.lean FILE

`FILE` is the output of `native.zig`: a row `name inputs outputs` for each call. Each row's inputs
go through the generated function (`add256` and `mul128` on a memory with a block for each pointer);
the results must be the native ones.

Mutants (`assurance/mutation-map.json`, A02): the generated block with one instruction changed. The
native rows must refute each one:

- `"carry-dropped"`: the second `adcs` is an `adds`.
- `"limb-swapped"`: the third `adcs` adds the fourth limb of `b`.
- `"flag-inverted"`: `cset` with `cc`, the x86 reading of a borrow.
- `"quotient-returned"`: `mov` in place of `msub`.
- `"high-half-signed"`: `smulh` in place of `umulh`.
- `"channel-misplaced"`: the second `bfi` inserts one bit too low.
- `"field-cleared"`: the first `bfi` is a `ubfiz`, which clears the bits around the field.
- `"bound-ignored"`: `ccmp` sets the flags to "equal" where the first comparison fails.
-/

open Zig Zig.Isa Zig.Isa.A64

namespace Limbs.Native

def hex? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (init := 0) fun n c => do
    let d ← if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    return 16 * n + d

def region (l : List (BitVec 64)) : Array Byte := l.foldl (fun bs v => bs ++ Enc.encode v) #[]

/-- `n` words at the start of block 0. -/
def words0 (m : Mem) (n : Nat) : Option (List (BitVec 64)) := do
  let out ← m.blocks[0]?
  (List.range n).mapM fun i =>
    match (Enc.decode (α := BitVec 64) (out.bytes.extract (8 * i) (8 * i + 8))).run with
    | some (.ok v) => some v
    | _ => none

def memory (blocks : List (List (BitVec 64))) : Mem :=
  Mem.ofGlobals .fresh (blocks.map fun l => (region l, 8, BlockKind.global))

/-- The four limbs at `out` after `add256`, then its result. -/
def add (xs : List (BitVec 64)) : Option (List (BitVec 64)) := do
  let m := memory [[0, 0, 0, 0], xs.take 4, xs.drop 4]
  let some (.ok (carry, m')) := ((add256 ⟨some 0, 0⟩ ⟨some 1, 0⟩ ⟨some 2, 0⟩).run m).run | none
  return (← words0 m' 4) ++ [carry]

/-- The two words at `out` after `mul128`. -/
def mul (xs : List (BitVec 64)) : Option (List (BitVec 64)) := do
  let some (.ok (_, m')) := ((mul128 ⟨some 0, 0⟩ xs[0]! xs[1]!).run (memory [[0, 0]])).run | none
  words0 m' 2

def value {n : Nat} (r : Result (BitVec n)) : Option (List (BitVec 64)) :=
  match r.run with
  | some (.ok v) => some [v.setWidth 64]
  | _ => none

/-- Block `b` with instruction `k` changed. -/
def change (b : A64.Block) (k : Nat) (f : Instr → Instr) : A64.Block :=
  { b with instrs := b.instrs.modify k f }

/-- A function of `limbs.zig`. -/
structure Case where
  name : String
  /-- The numbers of inputs and outputs of a row. -/
  inputs : Nat
  outputs : Nat
  /-- The generated function. -/
  run : List (BitVec 64) → Option (List (BitVec 64))
  /-- Its block, and the block's outputs in the order of a row. -/
  block : A64.Block
  order : List Nat
  /-- The mutated blocks. -/
  mutants : List (String × (A64.Block → A64.Block))

def cases : List Case := [
  { name := "add", inputs := 8, outputs := 5, run := add
    block := airIsa_1378607901_block, order := [1, 2, 3, 4, 0]
    mutants := [
      ("carry-dropped", (change · 1 fun i => { i with op := .addSub false true (.shift .lsl 0) })),
      ("limb-swapped", fun b => change b 2 fun i =>
        { i with srcs := i.srcs.take 1 ++ ((b.instrs[3]?.map (·.srcs.drop 1)).getD []) }),
      ("flag-inverted", (change · 4 fun i => match i.op with
        | .sel op c => { i with op := .sel op c.invert }
        | _ => i))] },
  { name := "rem", inputs := 2, outputs := 1
    run := fun xs => value (rem32 (xs[0]!.setWidth 32) (xs[1]!.setWidth 32))
    block := airIsa_3548619926_block, order := [0]
    mutants := [("quotient-returned", (change · 1 fun i =>
      { i with op := .logic .orr false false .lsl 0, srcs := [.zr, .loc (.reg (.x 17))] }))] },
  { name := "mul", inputs := 2, outputs := 2, run := mul
    block := airIsa_3051096560_block, order := [0, 1]
    mutants := [("high-half-signed", (change · 1 fun i => { i with op := .mulHigh true }))] },
  { name := "rgb", inputs := 3, outputs := 1
    run := fun xs => value (rgb565 (xs[0]!.setWidth 8) (xs[1]!.setWidth 8) (xs[2]!.setWidth 8))
    block := airIsa_4136587590_block, order := [0]
    mutants := [
      ("channel-misplaced", (change · 4 fun i => { i with op := .bitfield .bfm 22 4 })),
      ("field-cleared", (change · 2 fun i =>
        { i with op := .bitfield .ubfm 27 5, srcs := i.srcs.drop 1 }))] },
  { name := "btw", inputs := 3, outputs := 1, run := fun xs => value (between xs[0]! xs[1]! xs[2]!)
    block := airIsa_211006738_block, order := [0]
    mutants := [("bound-ignored", (change · 1 fun i => match i.op with
      | .condCmp sub f c => { i with op := .condCmp sub { f with z := true } c }
      | _ => i))] }]

structure Row where
  name : String
  inputs : List (BitVec 64)
  outputs : List (BitVec 64)

def row? (line : String) : Option Row := do
  let name :: words := line.splitOn " " | none
  let words := (← words.mapM hex?).map (BitVec.ofNat 64)
  let c ← cases.find? (·.name == name)
  guard (words.length == c.inputs + c.outputs)
  return ⟨name, words.take c.inputs, words.drop c.inputs⟩

def main (path : System.FilePath) : IO UInt32 := do
  let mut all : Array Row := #[]
  for line in ← IO.FS.lines path do
    let some r := row? line | IO.eprintln s!"not a row: {line}"; return 1
    all := all.push r
  for c in cases do
    let rows := all.filter (·.name == c.name)
    if rows.size < 1000 then
      IO.eprintln s!"{c.name}: too few rows"; return 1
    for r in rows do
      let model := c.run r.inputs
      if model != some r.outputs then
        IO.eprintln s!"{c.name} {r.inputs}: model {model}, native {r.outputs}"
        return 1
    let refuted (b : A64.Block) (r : Row) : Bool :=
      c.order.map (fun k => (b.out (r.inputs.map (·.setWidth 128)) k).setWidth 64) != r.outputs
    if rows.any (refuted c.block) then
      IO.eprintln s!"{c.name}: the unchanged block is refuted"; return 1
    for (name, f) in c.mutants do
      match rows.find? (refuted (f c.block)) with
      | some r => IO.println s!"mutant {name}: refuted by {r.inputs}"
      | none => IO.eprintln s!"mutant {name}: not refuted"; return 1
  IO.println s!"the generated blocks agree with the native ones on {all.size} rows"
  return 0

end Limbs.Native

def main : List String → IO UInt32
  | [path] => Limbs.Native.main path
  | _ => IO.eprintln "usage: Runner.lean FILE" *> pure 2
