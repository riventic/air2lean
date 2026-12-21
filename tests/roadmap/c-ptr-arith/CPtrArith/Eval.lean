import CPtrArith.Gen

/-! X01: `cursor.c`'s `entry` in the model, in the format of `cursor_native.zig`: the result once
for translate-c's Zig and once for the C program compiled by `zig cc` (`expected-cursor.txt`). -/

namespace CPtrArith.Eval

open Zig

/-- `entry a b` from the translation's initial memory. -/
def out (a b : BitVec 32) : String :=
  match ((CPtrArith.entry a b).run' (mem0 .fresh)).run with
  | some (.ok v) => toString v.toNat
  | some (.error e) => s!"error {repr e}"
  | none => "none"

def entry : IO Unit := do
  let cases : List (BitVec 32 × BitVec 32) :=
    [(0, 0), (1, 2), (57, 3), (4294967295, 7), (305419896, 2863311530)]
  for (a, b) in cases do
    let r := out a b
    IO.println s!"entry {a.toNat} {b.toNat} {r} {r}"

end CPtrArith.Eval
