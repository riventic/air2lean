/-! The translation of `sentinels.zig` (`check.sh` appends this file to each version's fresh
translation, namespace `Sentinels`) on the rows of `sentinels_native.zig` (`native/sentinels.txt`,
the path is the first argument): each row `name a i value` is the native result of `name a i`,
item `i` of an array with a sentinel made at runtime, `i == len` its sentinel. A float is its bits,
an enum its tag. A differing row raises `illegal-behavior case …`. -/

open Zig Sentinels

namespace SentinelCases

/-- The value of `x` from a memory without globals, or `none` when it throws. (Not the generated
`mem0`: only some versions' translations of this file define one.) -/
def run {α : Type} (x : MemM α) : Option α :=
  match ((x.run (Mem.ofGlobals .fresh [])).map Prod.fst).run with
  | some (.ok v) => some v
  | _ => none

/-- The model's row value of `name` at argument `a` and index `i`, as `native/sentinels.txt`
writes it. -/
def model (name a : String) (i : Nat) : Option String :=
  let idx : BitVec 64 := .ofNat 64 i
  -- `a` is an integer except for `boolean` (whose arm does not read `n`).
  let n := a.toInt?.getD 0
  let signed {w : Nat} (x : MemM (BitVec w)) := (run x).map (toString ·.toInt)
  let unsigned {w : Nat} (x : MemM (BitVec w)) := (run x).map (toString ·.toNat)
  match name with
  | "int32" => signed (int32 (.ofInt 32 n) idx)
  | "byte" => unsigned (byte (.ofInt 8 n) idx)
  | "signedByte" => signed (signedByte (.ofInt 8 n) idx)
  | "wide" => unsigned (wide (.ofInt 48 n) idx)
  | "float64" => (run (float64 ⟨.ofInt 64 n⟩ idx)).map (toString ·.bits.toNat)
  | "float32" => (run (float32 ⟨.ofInt 32 n⟩ idx)).map (toString ·.bits.toNat)
  | "boolean" => (run (boolean (a == "true") idx)).map toString
  | "color" => (Color.ofInt? n).bind fun c => (run (color c idx)).map (toString ·.toBits.toNat)
  | "splat" => signed (splat (.ofInt 16 n) idx)
  | _ => none

def cases (rows : String) : IO Unit := do
  let mut n := 0
  for line in rows.splitOn "\n" do
    let [name, a, i, want] := line.splitOn " " | continue
    let got := model name a i.toNat!
    unless got == some want do
      throw (IO.userError s!"illegal-behavior case sentinels {line}: the model gives {got}")
    n := n + 1
  if n == 0 then throw (IO.userError "illegal-behavior case sentinels: no rows")
  IO.println s!"illegal-behavior sentinel arrays: {n} native rows agree"

end SentinelCases

def main (args : List String) : IO Unit := do
  let [rows] := args | throw (IO.userError "usage: SentinelCases ROWS")
  SentinelCases.cases (← IO.FS.readFile rows)
