import QueueAdt.Gen
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.Queue

/-!
# The ring with operations that push a stack block meets the queue contract (P04, P06)

`Spill` of `queue.zig` is a third set of queue operations: `push` and `pop` pass the item through a
local whose address the callee gets, so the generated code pushes a stack block (`Zig.allocStack 4
4`), and they run the ring's own operations next to it. `spillQueue S` proves the contract
`Zig.Full.QueueImpl` for them from **any** implementation `S` of the ring's operations: the
representation and the step counts are those of `S`, and each stack need is the block's charge
plus the declared need of the operation it calls. So the two implementations `S` and `spillQueue
S` have different needs, and a client of either (`QueueAdt/Clients.lean`) takes its need from the
contract.

Each operation is one `fsym` walk in both stack modes: the push takes the block's charge from the
room (`FLogic.allocStack_room`), the ring's operation gets what is left, and the `free` gives the
charge back (`FTotalTriple.free_room`).
-/

namespace QueueAdt
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

variable (S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop Ring_count)
  (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat)

namespace Spill

/-- **`push`** through a stack block, over any ring: its need is the block and the ring's own. -/
theorem push_spec (q : Ptr) (C : Nat) (xs : List (BitVec 32)) (v : BitVec 32)
    (hk : stackCharge 4 4 + S.pushRoom C xs v ≤ k) :
    L.T ((S.Rep q C xs ⋆ room κ k) ⋆ credits (S.pushSteps C xs v)) (Spill_push q v)
      (fun r => (QueueImpl.Pushed S.Rep q C xs v r ⋆ room κ k) ⋆ spent (S.pushSteps C xs v)) := by
  unfold Spill_push Spill_pushFrom
  fsym [S.push_spec]

/-- **`pop`** through a stack block, over any ring: its need is the block and the ring's own. -/
theorem pop_spec (q : Ptr) (C : Nat) (xs : List (BitVec 32))
    (hk : stackCharge 4 4 + S.popRoom C xs ≤ k) :
    L.T ((S.Rep q C xs ⋆ room κ k) ⋆ credits (S.popSteps C xs)) (Spill_pop q)
      (fun r => (QueueImpl.Popped S.Rep q C xs r ⋆ room κ k) ⋆ spent (S.popSteps C xs)) := by
  unfold Spill_pop Spill_popInto
  fsym [S.pop_spec]

end Spill

/-- **`Spill` over any ring is a queue**, with the stack need of its block on top of the ring's. -/
def spillQueue : QueueImpl Ptr (BitVec 32) Spill_push Spill_pop Ring_count where
  Rep := S.Rep
  pushSteps := S.pushSteps
  popSteps := S.popSteps
  lenSteps := S.lenSteps
  pushRoom C xs v := stackCharge 4 4 + S.pushRoom C xs v
  popRoom C xs := stackCharge 4 4 + S.popRoom C xs
  lenRoom := S.lenRoom
  push_spec := Spill.push_spec S
  pop_spec := Spill.pop_spec S
  len_spec := S.len_spec

end QueueAdt
