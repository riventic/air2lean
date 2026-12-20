import Proofs.Atomics.Gen.V0_15_2.H_6c696e7578.Gen
import Proofs.Atomics.Run

/-!
# The concrete runs of `examples/atomics` for each golden case with its own translation

The theorems of `Proofs/Atomics/Proofs.lean`, with the same statements, over the committed module
of each golden case whose translation is not the public one (0.15.2 on Linux, which differs in
`stackPush` only): each is the kernel's run of that case's own code (`decide +kernel`). The block
between the markers is the public module's, derived by `scripts/gen-integrity.py
write-instances`: its names are the case's own, from the translation the case namespace opens.
-/

open Zig
open Zig.Witness (okVal)

namespace Atomics.CaseContracts.V0_15_2.H_6c696e7578

open Atomics.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances
/-- Store buffering: the sequentially consistent schedule gives `2` (the second thread reads
the first thread's write). -/
theorem sb_sc :
    ∃ σ, okVal (Sched.run ⟨.any, .available⟩ dispatch 100 (sched []) sbRelaxed (mem0 σ)) = some 2 :=
  ⟨.fresh, by decide +kernel⟩

/-- Store buffering: both threads read the old value, a result of a weak memory model. -/
theorem sb_weak :
    ∃ σ, okVal (Sched.run ⟨.any, .available⟩ dispatch 100 (sched [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) sbRelaxed (mem0 σ)) = some 0 :=
  ⟨.fresh, by decide +kernel⟩

/-- 2+2W: both first writes are last in the modification order, a result of a weak memory
model (`x = 1`, `y = 1`). -/
theorem twoPlusTwoW_weak :
    ∃ σ, okVal (Sched.run ⟨.any, .available⟩ dispatch 100 (sched [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) twoPlusTwoW (mem0 σ)) = some 11 :=
  ⟨.fresh, by decide +kernel⟩

/-- Relaxed message passing completes under the sequentially consistent schedule, with 0. -/
theorem mpRelaxed_completes :
    ∃ σ, okVal (Sched.run ⟨.any, .available⟩ dispatch 100 (sched []) mpRelaxed (mem0 σ)) = some 0 :=
  ⟨.fresh, by decide +kernel⟩

/-- Message passing: the reader sees the flag and then the data. -/
theorem mp_sees_data :
    ∃ σ, okVal (Sched.run ⟨.any, .available⟩ dispatch 100 (sched [0, 1, 1]) mpRelAcq (mem0 σ)) = some 42 :=
  ⟨.fresh, by decide +kernel⟩

/-- The same schedule with relaxed atomics: the read of the data after the flag is a data race
(`.illegal`), since the relaxed load gives no happens-before edge. -/
theorem mpRelaxed_race :
    ∃ σ, (match (Sched.run ⟨.any, .available⟩ dispatch 100 (sched [0, 1, 1]) mpRelaxed (mem0 σ)).run with
      | some (.error .illegal) => true
      | _ => false) = true :=
  ⟨.fresh, by decide +kernel⟩
-- END case instances

end Atomics.CaseContracts.V0_15_2.H_6c696e7578
