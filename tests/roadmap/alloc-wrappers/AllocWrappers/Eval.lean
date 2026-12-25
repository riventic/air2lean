import AllocWrappers.Gen
import ZigLean.Sep.Core.Conc

/-!
# The translated program evaluates to the native results (`expected.txt`, `native.zig`)

The environment is the closed one: the program's allocators are its own, so no call leaves it.
-/

namespace AllocWrappers.Eval

open Zig AllocWrappers.Gen

local instance : Ext := Ext.closed

/-- The client's result and the peak that `Peak` saw. -/
def word (v : BitVec 8) (cap : BitVec 64) (arbitrary : Array (BitVec 64) := #[]) : String :=
  match ((Sched.soloRun 100 (wrappers_client v cap)).run (mem0 .fresh arbitrary)).run with
  | some (.ok (r, _)) => s!"{r.toNat % 2 ^ 32}/{r.toNat / 2 ^ 32}"
  | some (.error e) => s!"fail {repr e}"
  | none => "diverge"

#guard [0, 3, 4, 7, 8, 12, 32, 18446744073709551615].map (word 5) =
  ["1000/0", "1000/0", "1000/4", "1000/4", "16/4", "16/12", "16/12", "16/12"]
#guard [0, 1, 127, 254, 255].map (word · 8) = ["1/4", "4/4", "382/4", "763/4", "510/4"]
#guard word 5 8 #[3, 1, 4, 1, 5] = "16/4"

end AllocWrappers.Eval
