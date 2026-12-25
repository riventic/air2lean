import AllocPools.Gen
import ZigLean.Sep.Core.Conc

/-!
# The translated program evaluates to the native results (`expected.txt`, `native.zig`)

The environment is the closed one: the program's allocators are its own, so no call leaves it.
-/

namespace AllocPools.Eval

open Zig AllocPools.Gen

local instance : Ext := Ext.closed

/-- The result of `x` from the program's start memory. -/
def run {n : Nat} (x : ConcM Tgt (BitVec n)) (arbitrary : Array (BitVec 64) := #[]) : Option Nat :=
  match ((Sched.soloRun 100 x).run (mem0 .fresh arbitrary)).run with
  | some (.ok (r, _)) => some r.toNat
  | _ => none

/-- The client's results over `Cells` and `Lines` with `n` slots each. -/
def both (n : BitVec 64) (arbitrary : Array (BitVec 64) := #[]) : Option (Nat × Nat) :=
  (run (pools_client 5 n) arbitrary).map fun r => (r % 2 ^ 32, r / 2 ^ 32)

#guard [0, 1, 2, 3].map (both ·) = [some (1000, 1000), some (1000, 1000), some (27, 27), some (27, 27)]
#guard both 2 #[3, 1, 4, 1, 5] = some (27, 27)
#guard run (pools_refused 5) = some 27

end AllocPools.Eval
