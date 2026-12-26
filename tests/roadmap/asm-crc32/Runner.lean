import Crc32.Gen

/-!
# The translated CRC client against the compiled one (A02, `native.sh`)

    lean --run Runner.lean FILE

`FILE` is the output of `native.zig`: a row `name .message checksum` for each call. Each message goes
through the generated function of that name, on a memory with the message as its one block; the
checksum must be the native one. A message of 1, 2, 4 or 8 bytes is one asm block of the accelerated
function, which is compared with the row by itself.

Mutants (`assurance/mutation-map.json`, A02): a generated block with its instruction changed. The
native rows must refute each one:

- `"castagnoli-dropped"`: `crc32x` in place of `crc32cx`.
- `"doubleword-narrowed"`: `crc32w` in place of `crc32x`, which ignores the upper half of the data.
- `"halfword-as-byte"`: `crc32cb` in place of `crc32ch`.
- `"operands-swapped"`: the state and the data of `crc32b` exchanged. (Of `crc32w` it would be no mutant:
  its result depends only on the `xor` of the two.)
-/

open Zig Zig.Isa Zig.Isa.A64

namespace Crc32.Native

def hex? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (init := 0) fun n c => do
    let d ← if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    return 16 * n + d

def bytes? : List Char → Option (List (BitVec 8))
  | [] => some []
  | a :: b :: rest => do return BitVec.ofNat 8 (← hex? (String.ofList [a, b])) :: (← bytes? rest)
  | _ => none

structure Row where
  name : String
  message : List (BitVec 8)
  checksum : BitVec 32

def row? (line : String) : Option Row := do
  let [name, message, checksum] := line.splitOn " " | none
  let '.' :: digits := message.toList | none
  return ⟨name, ← bytes? digits, BitVec.ofNat 32 (← hex? checksum)⟩

def functions : List (String × (Ptr → BitVec 64 → MemM (BitVec 32))) :=
  [("crc32cHard", crc32cHard), ("crc32cSoft", crc32cSoft), ("crc32Hard", crc32Hard),
    ("crc32Soft", crc32Soft)]

/-- A generated function on a message. -/
def run (f : Ptr → BitVec 64 → MemM (BitVec 32)) (message : List (BitVec 8)) : Option (BitVec 32) :=
  let bytes : Array Byte := message.foldl (fun bs v => bs ++ Enc.encode v) #[]
  let m := Mem.ofGlobals .fresh [(bytes, 1, BlockKind.global)]
  match ((f ⟨some 0, 0⟩ (BitVec.ofNat 64 message.length)).run m).run with
  | some (.ok (v, _)) => some v
  | _ => none

/-- The asm blocks: the function, the number of message bytes, the block. -/
def blocks : List (String × Nat × A64.Block) :=
  [("crc32cHard", 1, airIsa_459914653_block), ("crc32cHard", 2, airIsa_2095546920_block),
    ("crc32cHard", 4, airIsa_3761386951_block), ("crc32cHard", 8, airIsa_4075706400_block),
    ("crc32Hard", 1, airIsa_4079494032_block), ("crc32Hard", 2, airIsa_1168139059_block),
    ("crc32Hard", 4, airIsa_653199540_block), ("crc32Hard", 8, airIsa_4060038919_block)]

/-- The checksum of a message that is the data of one block, in little-endian order. -/
def single (b : A64.Block) (message : List (BitVec 8)) : BitVec 32 :=
  let word := message.foldr (fun b n => 256 * n + b.toNat) 0
  ~~~ (b.out [0xffffffff, BitVec.ofNat 128 word] 0).setWidth 32

def change (f : Instr → Instr) (b : A64.Block) : A64.Block := { b with instrs := b.instrs.map f }

/-- The mutants: the function and size of the block, and its change. -/
def mutants : List (String × String × Nat × (A64.Block → A64.Block)) := [
  ("castagnoli-dropped", "crc32cHard", 8, change fun i => { i with op := .crc32 false .w64 }),
  ("doubleword-narrowed", "crc32Hard", 8, change fun i => { i with op := .crc32 false .w32 }),
  ("halfword-as-byte", "crc32cHard", 2, change fun i => { i with op := .crc32 true .w8 }),
  ("operands-swapped", "crc32Hard", 1, change fun i => { i with srcs := i.srcs.reverse })]

/-- The check value of the message `123456789` (the CRC catalogue). -/
def published : List (String × BitVec 32) :=
  [("crc32cHard", 0xe3069283), ("crc32cSoft", 0xe3069283), ("crc32Hard", 0xcbf43926),
    ("crc32Soft", 0xcbf43926)]

def main (path : System.FilePath) : IO UInt32 := do
  let mut all : Array Row := #[]
  for line in ← IO.FS.lines path do
    let some r := row? line | IO.eprintln s!"not a row: {line}"; return 1
    all := all.push r
  for (name, f) in functions do
    let rows := all.filter (·.name == name)
    if rows.size < 150 then
      IO.eprintln s!"{name}: too few rows"; return 1
    for r in rows do
      let model := run f r.message
      if model != some r.checksum then
        IO.eprintln s!"{name} {r.message}: model {model}, native {r.checksum}"
        return 1
  for (name, value) in published do
    let digits := "123456789".toList.map fun c => BitVec.ofNat 8 c.toNat
    unless all.any (fun r => r.name == name && r.message == digits && r.checksum == value) do
      IO.eprintln s!"{name}: no row with the published check value"; return 1
  let refuted (name : String) (size : Nat) (b : A64.Block) : Option Row :=
    all.find? fun r => r.name == name && r.message.length == size && single b r.message != r.checksum
  for (name, size, b) in blocks do
    unless all.any (fun r => r.name == name && r.message.length == size) do
      IO.eprintln s!"{name}: no message of {size} bytes"; return 1
    if (refuted name size b).isSome then
      IO.eprintln s!"{name}: the unchanged block of {size} bytes is refuted"; return 1
  for (mutant, name, size, f) in mutants do
    let some (_, _, b) := blocks.find? fun (n, s, _) => n == name && s == size
      | IO.eprintln s!"mutant {mutant}: no block"; return 1
    match refuted name size (f b) with
    | some r => IO.println s!"mutant {mutant}: refuted by {r.message}"
    | none => IO.eprintln s!"mutant {mutant}: not refuted"; return 1
  IO.println s!"the generated functions agree with the native ones on {all.size} rows"
  return 0

end Crc32.Native

def main : List String → IO UInt32
  | [path] => Crc32.Native.main path
  | _ => IO.eprintln "usage: Runner.lean FILE" *> pure 2
