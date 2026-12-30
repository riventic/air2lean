import ZigLean

/-!
# Runs of generated functions with assembly blocks, as rows

A fixture's `rows.txt` has a run per line, `function arguments | memory | words | result | memory after`: an
argument is an integer or `&k`, the address of byte `k` of the memory (hexadecimal bytes, one block, 8-byte
aligned); the words are the answers of the environment (premise ASM-05). The result is an integer, `null`, or
the error's name, and then there is no memory after.

`Rows.main` runs the generated functions; `tests/roadmap/air-semantics/conformance.py --targets` runs the AIR
interpreter on the same rows (docs/air-semantics.md §Conformance).
-/

namespace Rows

open Zig

inductive Arg where
  | int (x : Int)
  | ptr (off : Nat)

/-- A generated function, run on the arguments of a row; `none`: they do not fit. -/
class Fn (F : Type) where
  run : F → List Arg → Option (MemM String)

instance {n : Nat} : Fn (Result (BitVec n)) := ⟨fun x args =>
  if args.isEmpty then some (StateT.lift do pure (toString (← x).toNat)) else none⟩
instance : Fn (Result Unit) := ⟨fun x args => if args.isEmpty then some (StateT.lift do x; pure "null") else none⟩
instance {n : Nat} : Fn (MemM (BitVec n)) := ⟨fun x args =>
  if args.isEmpty then some (do pure (toString (← x).toNat)) else none⟩
instance : Fn (MemM Unit) := ⟨fun x args => if args.isEmpty then some (do x; pure "null") else none⟩
instance {n : Nat} {F : Type} [Fn F] : Fn (BitVec n → F) := ⟨fun f args => match args with
  | .int x :: args => Fn.run (f (BitVec.ofInt n x)) args
  | _ => none⟩
instance {F : Type} [Fn F] : Fn (Ptr → F) := ⟨fun f args => match args with
  | .ptr off :: args => Fn.run (f ⟨some 0, off⟩) args
  | _ => none⟩

def digit? (c : Char) : Option Nat := "0123456789abcdef".toList.idxOf? c

def bytes? : List Char → Option (List Byte)
  | [] => some []
  | a :: b :: rest => do return .int (BitVec.ofNat 8 (16 * (← digit? a) + (← digit? b))) :: (← bytes? rest)
  | _ => none

def hex (b : Byte) : String := match b with
  | .int x => String.ofList [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)]
  | _ => "??"

def words (s : String) : List String := (s.splitOn " ").filter (· != "")

def arg? (s : String) : Option Arg := match s.toList with
  | '&' :: k => (String.ofList k).toNat?.map .ptr
  | _ => s.toInt?.map .int

/-- The row of a line with the outcome of the generated function in place of the expected one. -/
def rerun (fns : List (String × (List Arg → Option (MemM String)))) (line : String) : Option String := do
  let [call, before, answers, _, _] := (line.splitOn "|").map fun s => " ".intercalate (words s) | none
  let name :: args := words call | none
  let run ← (← fns.lookup name) (← args.mapM arg?)
  let bytes := (← bytes? before.toList).toArray
  let arbitrary := ((← (words answers).mapM String.toNat?).map (BitVec.ofNat 64)).toArray
  let (result, after) ← match (run.run { Mem.ofGlobals .fresh [(bytes, 8, .global)] with arbitrary }).run with
    | some (.ok (r, m)) => some (r, String.join (((m.blocks[0]?.map (·.bytes)).getD #[]).toList.map hex))
    | some (.error e) => some (((reprStr e).splitOn ".").getLast!, "")
    | none => none
  return " | ".intercalate [call, before, answers, result, after]

/-- Every row is what the generated functions `fns` give, and each of them has a row. -/
def main (fns : List (String × (List Arg → Option (MemM String)))) (path : System.FilePath) : IO UInt32 := do
  let lines ← IO.FS.lines path
  let mut wrong := 0
  for line in lines do
    let got := (rerun fns line).getD "no such run"
    unless words got == words line do
      IO.eprintln s!"row:       {line}\ngenerated: {got}"
      wrong := wrong + 1
  for (name, _) in fns do
    unless lines.any (·.startsWith s!"{name} ") do
      IO.eprintln s!"{name}: no row"
      wrong := wrong + 1
  IO.println s!"{path}: {lines.size} rows, {wrong} wrong"
  return if wrong == 0 then 0 else 1

end Rows
