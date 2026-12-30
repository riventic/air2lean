import ZigLean.Sep.Fsym.AutoAll
import WasmCorrespondence.V0_16_0.Wasm32.Order
import WasmCorrespondence.V0_16_0.Wasm32.Inv

/-!
# T05: one translation of `des_queue_drain` against the queue's contract

Each of its four loops has a generated invariant (`Inv.lean`): the two that repair the heap's order, and the two around
them by what the program still computes from the events that the queue holds (`Order.lean`: `filled`, `drained`); `fsym` walks
the code. `drain` is the contract that `WasmCorrespondence.Kernels.Meets` asks of every target. The file of the 0.17.1
x86_64-linux translation is written; those of the other targets and of 0.16.0 are it with their names
(`scripts/fixtures.py instance`): nothing here names a pointer width.
-/

namespace WasmCorrespondence.V0_16_0.Wasm32

open Zig FAssn WasmCorrespondence

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- The translation returns the hash of the generated events in the event order, and gives its stack
room back. -/
theorem drain (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ (stackCharge 512 8) ⋆ unmetered) (des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ (stackCharge 512 8) ⋆ unmetered)) := by
  fsym [before_eq]

end WasmCorrespondence.V0_16_0.Wasm32
