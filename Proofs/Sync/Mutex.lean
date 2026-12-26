import Proofs.Shared.MutexCounter.IoCode
import Proofs.Sync.IoMutex
import ZigLean.Conc.RunResult

/-!
# `mutexCounter` over all schedules

`mutexCounter` spawns one thread; each of the two threads adds 1 two times to a counter, under
an `Io.Mutex` (translated from Zig 0.16.0's std code; the futex under it is the model). The
result is 4 under every schedule (`mutexCounter_spec`), and no schedule gives an error
(`mutexCounter_safe`): no data race on the counter, and no deadlock at the futex.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`) and uses only
the mutex contract (`MutexImpl`): this program's `Io.Mutex` is `Sync.ioMutex`. It repeats no
walk: the walks and the results are `IoMutexCounterCode`'s (`Proofs/Shared/MutexCounter/IoCode.lean`),
once for every translation and every implementation of the contract, on the protocol of every
version (`Proofs/Shared/MutexCounter/Protocol.lean`). This file gives the translation's names, generated
exit matches, the mutex's start value and the code equations (`worker`, `code`). The golden
cases' instances (`Proofs/Sync/MutexCases.lean`) are copies of the marked block, renamed and
checked by `scripts/gen-integrity.py instances`.
-/

open Zig Zig.Conc Zig.MutexCounter Sync

namespace Sync.MutexCounter

-- BEGIN case instances source counter
/-- `work`'s generated code: the counted loop between `Io.Mutex`'s `lock` and `unlock`. -/
def worker : Counted.Code Tgt ioMutex.lock ioMutex.unlock 16 20 where
  σ := workLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := workExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := work.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := work.loop4
  body_eq _ := by simp only [work.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := work
  work_eq _ := by simp only [work, Counted.workOf]; rfl

/-- `mutexCounter`'s generated code (`IoMutexCounterCode`). -/
def code : IoMutexCounterCode Tgt where
  M := ioMutex
  hM := rfl
  μ := Io_Mutex
  zM := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
  zM_bytes := by decide +kernel
  W := worker
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  dispatch := dispatch
  Mn := {
    σ := mutexCounterLocals
    init p := { (default : mutexCounterLocals) with c := p }
    cOf s := s.c
    E := mutexCounterExit
    ret := .ret
    fin
      | .ret v => pure v
    main := mutexCounter
    main_eq _ := by
      simp only [mutexCounter, Counted.mainOf, IoMutexCounterCode.tailOf, pure_bind]; rfl }

/-! ## The results -/

/-- **`mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv (gs := []) (by decide) io .emp h

/-- **No run of `mutexCounter` gives an error**: no data race on the counter, no deadlock at the
futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) io .emp

/-- **`mutexCounter` ends** under every weakly fair schedule (premise SCH-01), although its threads
wait for a lock: from some bound on, every `fuel` gives 4 or a stack overflow (premise STK-01). -/
theorem mutexCounter_returns (env : Env) (henv : env.spawn = .available) {σ : Placement} (io : Io) :
    ∀ o, Sched.WeakFair env dispatch (mutexCounter io) (mem0 σ) o →
      ∃ bound, ∀ fuel, bound ≤ fuel →
        ∃ r, (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run = some r ∧
          ((∃ m, r = .ok (.ok 4, m)) ∨ r = .error .stackOverflow) :=
  code.run_returns env henv (gs := []) (by decide) io .emp ioMutex_turns rfl
-- END case instances

/-- One schedule completes: under the oracle that always picks option 0, the mutex counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (mutexCounter ⟨⟩) (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Sync.MutexCounter
