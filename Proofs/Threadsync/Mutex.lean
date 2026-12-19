import Proofs.MutexCounter.ThreadCode
import Proofs.Threadsync.ThreadMutex
import ZigLean.Conc.RunResult
import ZigLean.Witness

/-!
# `threadsync.mutexCounter` over all schedules

`mutexCounter` spawns one thread; each of the two threads adds 1 two times to a counter, under
a `Thread.Mutex` (translated from Zig 0.15.2's std code: `FutexImpl` on Linux, `os_unfair_lock`
on macOS; the futex under it is the model). The result is 4 under every schedule
(`mutexCounter_spec`), and no schedule gives an error (`mutexCounter_safe`): no data race on the
counter, and no deadlock at the futex.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`) and uses only
the mutex's contract (`MutexImpl`). It is stated once, over the `std.Thread` `mutexCounter`'s code
structure `ThreadMutexCounterCode` (`Proofs/MutexCounter/ThreadCode.lean`: the walks of `work` and
`main` and the results, for every translation and every implementation of the contract; the
protocol and its steps are `Proofs/MutexCounter/Protocol.lean`, once for every version, as for
`Proofs/Sync/Mutex.lean`). This file has no walk: it gives the program's generated code as an
instance (`code`: this translation's names, its code equations, the `Counter`'s decoding
`cnt_decode`, and its `Thread.Mutex` as `Threadsync.threadMutex`), and the theorems are the
structure's results at it. The golden cases' instances are in `Proofs/Threadsync/MutexCases.lean`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Zig.MutexCounter Threadsync

namespace Threadsync.MutexCounter

-- BEGIN case instances source counter

/-- The bytes of the `Counter` at the end: the word `w` and the counter `4`. -/
theorem cnt_decode {bs : Array Byte} {w : BitVec 32} (_hs : bs.size = 8)
    (hw : (intOfBytes 32 (bs.extract 0 4)).run = some (.ok w))
    (hn' : (intOfBytes 32 (bs.extract 4 8)).run = some (.ok (BitVec.ofNat 32 4))) :
    Enc.decode (α := Counter) (bs.extract 0 (0 + Enc.size Counter)) =
      pure { m := mutexOf w, n := BitVec.ofNat 32 4 } := by
  have hw2 : intOfBytes 32 (bs.extract 0 4) = pure w := ExceptT.ext (by rw [hw]; rfl)
  have hn2 : intOfBytes 32 (bs.extract 4 8) = pure (BitVec.ofNat 32 4) :=
    ExceptT.ext (by rw [hn']; rfl)
  have h4 : alignUp ((32 + 7) / 8) (intAlign 32) = 4 := by decide
  simp only [Enc.decode, Enc.decodeAt, Enc.size, intSize, Array.extract_extract, Nat.zero_add,
    Nat.add_zero, Nat.min_def, h4, Nat.le_refl, ↓reduceIte, show (4 : Nat) ≤ 8 by decide,
    show (4 + 4 : Nat) ≤ 8 by decide, show (4 + 4 : Nat) = 8 by rfl, hw2, hn2, pure_bind] <;> rfl

/-! The code equations, stated before the instance (as `Proofs/Threadsync/Handoff.lean` does):
`dispatch`'s with `work` abstracted, `work`'s and `main`'s with their matches as the named
`kW`/`finW` and `finM`. -/

theorem dispatch_work (p : Ptr) : dispatch (Tgt.work p) = (fun _ => ()) <$> work p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (work p)

/-- `work`'s match after its loop: at the loop's end, the return. -/
def kW : workExit → CM Tgt workLocals workExit
  | .br3 => pure .ret
  | e => pure e

/-- `work`'s match on its exit. -/
def finW : workExit → ConcM Tgt Unit
  | .ret => pure ()
  | _ => throw .panic

/-- `mutexCounter`'s match on its exit. -/
def finM : mutexCounterExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

theorem body_eq (p : Ptr) : work.loop4 p = ThreadMutexCounterCode.bodyOf threadMutex.lock
    threadMutex.unlock (fun s => s.local1) (fun s v => { s with local1 := v }) .rep4 .br3 p := by
  simp only [work.loop4, ThreadMutexCounterCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
  rfl

theorem work_eq (p : Ptr) : work p = ThreadMutexCounterCode.workFn
    (fun s v => { s with local1 := v }) work.loop4 work.again4 kW finW p := by
  simp only [work, ThreadMutexCounterCode.workFn]
  rfl

theorem mutexCounter_eq : mutexCounter = ThreadMutexCounterCode.mainOf Tgt.work
    ({ m := mutexOf 0, n := 0 } : Counter) work (fun c => c.n) mutexCounterExit.ret finM
    (fun p => { (default : mutexCounterLocals) with c := p }) (fun s => s.c) := by
  simp only [mutexCounter, ThreadMutexCounterCode.mainOf, pure_bind]
  rfl

/-- `mutexCounter`'s generated code is the `std.Thread` `mutexCounter`'s
(`ThreadMutexCounterCode`). -/
def code : ThreadMutexCounterCode Tgt where
  M := threadMutex
  c_ok := by decide
  μC := Counter
  zC := { m := mutexOf 0, n := 0 }
  zC_bytes := by decide +kernel
  nOf c := c.n
  size_eq := rfl
  decode hs hw hn := ⟨_, cnt_decode hs hw hn, rfl⟩
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  σw := workLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  Ew := workExit
  rep := .rep4
  stop := .br3
  wret := .ret
  again := work.again4
  body := work.loop4
  body_eq := body_eq
  kw := kW
  wfin := finW
  work := work
  work_eq := work_eq
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_work _
  σ := mutexCounterLocals
  init p := { (default : mutexCounterLocals) with c := p }
  bOf s := s.c
  E := mutexCounterExit
  ret := .ret
  fin := finM
  main := mutexCounter
  main_eq := mutexCounter_eq

/-! ## The results -/

/-- **`threadsync.mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv h

/-- **No run of `threadsync.mutexCounter` gives an error**: no data race on the counter, no deadlock
at the futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

/-- One schedule completes: under the oracle that always picks option 0, the `std.Thread.Mutex` counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) mutexCounter (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

nonvacuity_witness cnt_decode :=
  ⟨Enc.encode (0 : BitVec 32) ++ Enc.encode (4 : BitVec 32), 0, by decide +kernel,
    by with_unfolding_all rfl, by with_unfolding_all rfl, trivial⟩
-- END case instances
end Threadsync.MutexCounter
