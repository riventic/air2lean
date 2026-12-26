import FairGate.Unroll

/-!
# A waiter that nobody wakes, and the same waiter woken

A second client of `Zig.Sched.Alone` (ZigLean/Conc/Alone.lean), in which the thread that goes on is not
`main`. `main` spawns a thread and sleeps at a futex. The thread spins (`quiet`), so the program never
returns under a weakly fair oracle (`quiet_not_returns`).

The rejected variant: the thread first wakes the futex (`woken`). Under the same oracle `main` then
returns (`woken_returns`), so no thread is ever `Alone` (`woken_not_alone`).
-/

namespace Zig.FairGate.Spin
open Zig Zig.Sched

abbrev w : Ptr := ⟨some 0, 0⟩
def m0 : Mem := Mem.ofGlobals Placement.fresh [(Enc.encode (0 : BitVec 32), 4, .global)]

/-- Spawn the thread, detach it and sleep until the word `w` is woken. -/
def main : ConcM Unit Unit := do
  let _ ← ConcM.sync (.spawn ())
  ConcM.liftMem (Thread.detach 1)
  ConcM.sync (.wait w 0 false)

/-- The thread spins forever. -/
def quiet : ConcM Unit Unit := spin

/-- The thread wakes `main`, then spins forever. -/
def woken : ConcM Unit Unit := do
  ConcM.sync (.wake w 1)
  spin

/-- `main` sleeps before the thread starts, and goes on as soon as it can. -/
def zero : Nat → Nat := fun _ => 0

/-- Only `main` is in the futex queue. -/
def Queue (m : Mem) : Prop := m.waiters.map (·.1) = #[0]

theorem spin_noRet : ∀ (n i : Nat) (m : Mem), Queue m → NoRet (fun _ => True) zero 1 Queue i (spin n m)
  | 0, _, _, _ => .out
  | n + 1, _, _, h => .sync h rfl (spin_noRet n _ _ h)

/-- Turn 2: `main` sleeps, and the thread has not started. -/
theorem quiet_at (k : Nat) :
    (turnState env (fun _ => quiet) zero main m0 (k + 3) 2).map (fun s =>
      (s.kids[0]?, asleep #[0] 1 s, s.mem.waiters.map (·.1))) =
    some (some (.paused ⟨k + 2, .yield, fun _ m => quiet (k + 2) m⟩), true, #[0]) := by
  run_tac kernelRefl

theorem quiet_alone (F : Nat) (hF : 3 ≤ F) :
    ∃ s, turnState env (fun _ => quiet) zero main m0 F 2 = some s ∧ Alone zero 1 Queue s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
  obtain ⟨s, hs, h⟩ := Option.map_eq_some_iff.mp (quiet_at k)
  simp only [Prod.mk.injEq] at h
  obtain ⟨hk, ha, hq⟩ := h
  exact ⟨s, hs, .inr ⟨0, _, rfl, hk, .sync hq rfl (spin_noRet _ _ _ hq)⟩,
    others_of_asleep ha fun _ h => h⟩

/-- **A waiter that nobody wakes**: the program does not complete under a weakly fair oracle. -/
theorem quiet_not_returns (Q : Unit → Mem → Prop) :
    ¬ Conc.Total.EventuallyReturnsUnder (WeakFair env (fun _ => quiet) main m0) env (fun _ => quiet)
      main m0 Q :=
  alone_not_returns quiet_alone Q

/-- The same waiter, woken: under the same oracle the program returns. -/
theorem woken_returns (k : Nat) :
    (run env (fun _ => woken) (k + 6) zero main m0).run.map (fun r => r.toOption.isSome) =
      some true := by
  run_tac kernelRefl

/-- **The lemmas do not apply to the woken program**: no thread is alone from some turn on. -/
theorem woken_not_alone {t : ThreadId} {J : Mem → Prop} {j B : Nat} :
    ¬ ∀ F, B ≤ F → ∃ s, turnState env (fun _ => woken) zero main m0 F j = some s ∧
      Alone zero t J s := by
  intro h
  obtain ⟨r, hr, hs⟩ := Option.map_eq_some_iff.mp (woken_returns B)
  cases r with
  | error e => cases hs
  | ok v => exact alone_never h (B + 6) (Nat.le_add_right _ _) v hr

end Zig.FairGate.Spin
