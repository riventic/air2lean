import AllocBudget.Gen
import ZigLean.Sep.Core.Conc

/-!
# The translated program evaluates to the native results (`expected.txt`, `native.zig`)

The environment is the closed one: the program's allocators are its own, so no call leaves it.
-/

namespace AllocBudget.Eval

open Zig AllocBudget.Gen

local instance : Ext := Ext.closed

def word (v : BitVec 8) (limit : BitVec 64) (arbitrary : Array (BitVec 64) := #[]) : String :=
  match ((Sched.soloRun 100 (budget_client v limit)).run (mem0 .fresh arbitrary)).run with
  | some (.ok (r, _)) => s!"{r.toNat}"
  | some (.error e) => s!"fail {repr e}"
  | none => "diverge"

#guard [0, 3, 4, 7, 8, 9, 32, 18446744073709551615].map (word 5) =
  ["1000", "1000", "1000", "1000", "16", "16", "16", "16"]
#guard [0, 1, 127, 254, 255].map (word · 8) = ["1", "4", "382", "763", "510"]
#guard word 5 8 #[3, 1, 4, 1, 5] = "16"

end AllocBudget.Eval
