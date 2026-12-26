import FairGate.Counter
import FairGate.Taken

/-!
# The mutex counter under a schedule that is not fair

`Sync.MutexCounter.mutexCounter_returns`: `mutexCounter` of `examples/sync` ends under every weakly fair
schedule (SCH-01). The premise is needed. Under `starve` the first thread locks the mutex and is never
picked again; the second one finds the mutex taken, and each of its futex waits returns without a wake
(THR-05), so it is always ready. The first thread is ready too: this is no deadlock
(`mutexCounter_safe`), and no fuel gives a result (`counter_starves`).

Returns without a wake are not the reason: under `early` such a return happens too, and the counter
ends (`counter_early`).
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Sched Sync

/-- `main` runs until it holds the mutex; from then on the other thread is picked, and its waits return
without a wake. -/
def starve : Nat → Nat := fun i => if i = 1 then 0 else 1

theorem starve_one {i : Nat} (h : 2 ≤ i) : starve i = 1 := ite_eq_right (by omega)

/-- The mutex of the counter. -/
def mutex : Conc.Word 32 4 := { b := 0, o := 16 }

/-- `lock` from its loop on. -/
def lockRest (p : Ptr) : ConcM Tgt Unit := do
  let e ← ((do
    match ← ((do
      Zig.loop (Io_Mutex_lockUncancelable.loop23 p ⟨⟩) Io_Mutex_lockUncancelable.again23) :
        Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
    | .br22 => (do pure .ret)
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit).run'
      (default : Io_Mutex_lockUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

/-- `work` from its first call of `lock` (`L`) on. -/
def workRest (p : Ptr) (L : ConcM Tgt Unit) : ConcM Tgt Unit := do
  let e ← ((do
    match ← ((do
      let e ← ((do
        match ← ((do
          let _ ← Zig.callC L
          let i14 ← Zig.callMC (Zig.ptrProject p (·.add 20))
          let i15 ← Zig.load (BitVec 32) 4 i14
          let i16 ← Zig.add false i15 (1 : BitVec 32)
          let _ ← Zig.store (α := BitVec 32) 4 i14 i16
          let i18 ← Zig.callMC (Zig.ptrProject p (·.add 16))
          let i20 ← Zig.load (Zig.Io) 8 p
          let _ ← Zig.callC (Io_Mutex_unlock i18 i20)
          pure .br6) : Zig.CM Tgt workLocals workExit) with
        | .br6 => (do
          let i24 ← Zig.add false (0 : BitVec 64) (1 : BitVec 64) (safe := false)
          let _ ← modify (fun s => { s with local1 := i24 })
          pure .rep4)
        | e => pure e) : Zig.CM Tgt workLocals workExit)
      if work.again4 e then Zig.loopUnroll 0 (work.loop4 p) work.again4 else pure e) :
        Zig.CM Tgt workLocals workExit) with
    | .br3 => (do pure .ret)
    | e => pure e) : Zig.CM Tgt workLocals workExit).run' ({ local1 := 0 } : workLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

/-- The state at turn 4 of the run with fuel `k + 60`. -/
def at4 (k : Nat) : Option (State Tgt (Except ErrName (BitVec 32))) :=
  turnState env dispatch starve (mutexCounter ⟨⟩) m0 (k + 60) 4

/-- Turn 4, for every fuel from 60 on: `main` holds the mutex, and the other thread stops at the first
exchange of `lock`'s loop, in the rest of its program. -/
theorem at4_spec (k : Nat) : (at4 k).isSome = true ∧
    (at4 k).map (fun s => ((s.kids[0]?, some s.mem), taken mutex 1 (untick s.mem) &&
        s.kids.size == 1 && decide (2 ≤ s.step))) =
      (at4 k).map (fun s =>
        ((some (stopOf (discard (workRest ⟨some 0, 0⟩ (lockRest mutex.ptr)) (k + 58) (untick s.mem))).1,
          (stopOf (discard (workRest ⟨some 0, 0⟩ (lockRest mutex.ptr)) (k + 58) (untick s.mem))).2),
          true)) := by
  unfold at4 workRest lockRest
  simp (config := { unfoldPartialApp := true }) only [dispatch, mutexCounter, work, work.loop4,
    Io_Mutex_lockUncancelable, Io_Mutex_lockUncancelable.loop23, Io_Mutex_unlock, loop_eq_unroll 1]
  constructor <;> run_tac kernelRefl

theorem workRest_noRet {n i : Nat} (hi : 2 ≤ i) {m : Mem} (hm : Taken mutex 1 m) :
    NoRet (fun _ => False) starve 1 (Taken mutex 1) i
      (discard (workRest ⟨some 0, 0⟩ (lockRest mutex.ptr)) n m) := by
  have h := lockLoop_noRet ioMutexCode rfl ⟨⟩ (fun _ => starve_one) n default m i hi hm
  have hl : NoRet (fun _ => False) starve 1 (Taken mutex 1) i (lockRest mutex.ptr n m) := by
    unfold lockRest
    simp only [StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
    exact h.call _
  refine NoRet.bind ?_ _
  unfold workRest
  simp only [callC, StateT.run'_eq, StateT.run_bind, StateT.run_lift, map_bind, bind_assoc]
  exact hl.call _

/-- From turn 4 on `starve` favors the thread that waits. -/
theorem counter_favored (F : Nat) (hF : 60 ≤ F) :
    ∃ s, turnState env dispatch starve (mutexCounter ⟨⟩) m0 F 4 = some s ∧
      Favored (fun _ => False) starve 1 (Taken mutex 1) s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
  obtain ⟨hs, h⟩ := at4_spec k
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hs
  rw [hs] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hk, hm⟩, ⟨hJ, hsize⟩, hstep⟩ := h
  have hr := workRest_noRet (n := k + 58) hstep (taken_sound hJ)
  refine ⟨s, hs, .inr ⟨0, ?_⟩, fun s' hb _ => pick_second (hb.size.trans hsize)
    (starve_one (Nat.le_trans hstep hb.step))⟩
  generalize discard (workRest ⟨some 0, 0⟩ (lockRest mutex.ptr)) (k + 58) (untick s.mem) = x at hr hk hm
  cases hr with
  | out => cases hm
  | err he => exact he.elim
  | sync h1 h2 h3 =>
    cases hm
    exact ⟨_, rfl, hk, .sync h1 h2 h3⟩

/-- **Starvation**: under `starve` the counter gives nothing, for every large fuel. -/
theorem counter_starves (F : Nat) (hF : 60 ≤ F) :
    (run env dispatch F starve (mutexCounter ⟨⟩) m0).run = none := by
  cases h : (run env dispatch F starve (mutexCounter ⟨⟩) m0).run with
  | none => rfl
  | some r => exact (favored_noValue counter_favored F hF r h).choose_spec.1.elim

/-- **SCH-01 is needed**: without a premise on the schedule the counter need not end. -/
theorem counter_needs_fairness : ¬ ∀ o, ∃ bound, ∀ fuel, bound ≤ fuel →
    ∃ r, (run env dispatch fuel o (mutexCounter ⟨⟩) m0).run = some r := by
  intro h
  obtain ⟨b, hb⟩ := h starve
  obtain ⟨r, hr⟩ := hb (b + 60) (Nat.le_add_right _ _)
  rw [counter_starves _ (Nat.le_add_left _ _)] at hr
  cases hr

/-- `starve` is not weakly fair. -/
theorem starve_unfair : ¬ WeakFair env dispatch (mutexCounter ⟨⟩) m0 starve := by
  intro h
  obtain ⟨b, hb⟩ := MutexCounter.mutexCounter_returns env rfl ⟨⟩ starve h
  obtain ⟨r, hr, -⟩ := hb (b + 60) (Nat.le_add_right _ _)
  rw [counter_starves _ (Nat.le_add_left _ _)] at hr
  cases hr

/-! ## A return without a wake does no harm -/

/-- As `starve` for the first wait of the other thread, then `main` goes on. -/
def early : Nat → Nat := fun i => if i = 1 ∨ 10 ≤ i then 0 else 1

/-- The other thread waits at the futex. -/
def atWait (s : State Tgt (Except ErrName (BitVec 32))) : Bool :=
  match s.opOf 1 with
  | some (.wait ..) => true
  | _ => false

/-- **The first wait returns without a wake** (nobody takes a turn but the thread itself), and the run
ends with 4. -/
theorem counter_early (k : Nat) :
    (turnState env dispatch early (mutexCounter ⟨⟩) m0 (k + 60) 5).map
        (fun s => (atWait s, s.pick early)) = some (true, some 1) ∧
      (turnState env dispatch early (mutexCounter ⟨⟩) m0 (k + 60) 6).map
        (fun s => (atWait s, s.mem.waiters.size)) = some (false, 0) ∧
      turnState env dispatch early (mutexCounter ⟨⟩) m0 (k + 60) 40 = none ∧
      (run env dispatch (k + 60) early (mutexCounter ⟨⟩) m0).run.map
        (fun r => r.toOption.map (·.1)) = some (some (.ok 4)) := by
  simp (config := { unfoldPartialApp := true }) only [dispatch, mutexCounter, work, work.loop4,
    Io_Mutex_lockUncancelable, Io_Mutex_lockUncancelable.loop23, Io_Mutex_unlock, loop_eq_unroll 4]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals run_tac kernelRefl

/-- `early` is weakly fair, so SCH-01 has instances for the counter. -/
theorem early_weakFair : WeakFair env dispatch (mutexCounter ⟨⟩) m0 early :=
  Ends.weakFair (j := 40) (B := 60) fun F hF => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
    exact (counter_early k).2.2.1

end Zig.FairGate
