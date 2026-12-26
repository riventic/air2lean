import AllocSlots.Gen
import ZigLean.Sep.Core.Conc

/-!
# The translated program evaluates to the native results (`expected.txt`, `native.zig`)

The environment is the closed one: the program's allocator is its own, so no call leaves it.
-/

namespace AllocSlots.Eval

open Zig AllocSlots.Gen

local instance : Ext := Ext.closed

def word (v : BitVec 8) (slots : BitVec 64) (arbitrary : Array (BitVec 64) := #[]) : String :=
  match ((Sched.soloRun 100 (slots_client v slots)).run (mem0 .fresh arbitrary)).run with
  | some (.ok (r, _)) => s!"{r.toNat}"
  | some (.error e) => s!"fail {repr e}"
  | none => "diverge"

#guard [0, 1, 2, 4, 5, 18446744073709551615].map (word 5) = ["1000", "16", "16", "16", "16", "16"]
#guard [0, 1, 127, 254, 255].map (word · 1) = ["1", "4", "382", "763", "510"]
#guard word 5 4 #[3, 1, 4, 1, 5] = "16"

end AllocSlots.Eval
