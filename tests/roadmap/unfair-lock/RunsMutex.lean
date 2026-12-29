import UnfairMutex.Gen
import ZigLean.Conc.RunResult

-- The run of the translation of unfair_mutex.zig (UnfairMutex/Gen.lean is 0.15.2's; check.sh runs this
-- file over the fresh one of 0.14.1 too): `std.Thread.Mutex` of these versions on macOS, `tryLock`
-- included, computed by the kernel. Natively the same (native.txt).

namespace UnfairMutex.Runs

open Zig Zig.Conc UnfairMutex

theorem mutexTries_run : Witness.okVal (Sched.run ⟨.any, .available⟩ (Tgt := Tgt) dispatch 200 (fun _ => 0)
    (do return .ok (← mutexTries)) (mem0 .fresh)) = some 5 := by
  iterate 10 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end UnfairMutex.Runs
