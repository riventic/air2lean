import Proofs.Threadsync.DeadlineInit
import Proofs.Threadsync.Futex
import Proofs.Threadsync.EventCode

/-!
# `Thread.ResetEvent` of `examples/threadsync` as an event (`EventImpl`)

The per-item obligation of `Thread.ResetEvent` (`FutexImpl`) in this program's generated code:
its names and the equations of its functions (`eventCode`, a `ThreadEventCode`,
`ZigLean/Sep/Full/ThreadEvent.lean`) with the program's futex code (`futexCode`), and the target's
wake of the setter. The event contract is proved once over the code (`ThreadEventCode.impl`,
`Proofs/Threadsync/EventCode.lean`): `wait` (`isSet`, then `waitUntilSet` with no timeout, whose
`Deadline` block is on the waiter's stack) and `set`, for every protocol that has the event next to
a lock. `waitUntilSet` reaches the translated `std.time.Timer` (OSK-01), so it takes the OS
environment: the results hold for every `[Zig.Os.HasEnv]`.

The instance's text is the same for 0.14.1 and 0.15.2: 0.14.1's payload unwrap after a successful
`FutexImpl.wait` is in the continuation `wait_eq`'s `kok`, so CI's 0.14.1 check trees build this
module and its client `Proofs/Threadsync/WaitGroup.lean` too. The golden cases' instances are in
`Proofs/Threadsync/EventCases.lean`.
-/

open Zig Zig.Conc Zig.Full Zig.Full.FAssn Zig.Conc.Proto

namespace Threadsync

-- Unification must not unfold `WP` into the generated program.
attribute [local irreducible] Proto.WP

/-- `Thread.ResetEvent`'s code in this program's translation (`ThreadEventCode`,
`ZigLean/Sep/Full/ThreadEvent.lean`): its names and the equations of its functions. -/
def eventCode [Zig.Os.HasEnv] : ThreadEventCode Tgt where
  toThreadFutexCode := futexCode
  σi := Thread_ResetEvent_FutexImpl_isSetLocals
  Ei := Thread_ResetEvent_FutexImpl_isSetExit
  iret := .ret
  isSet := Thread_ResetEvent_FutexImpl_isSet
  isSet_eq := ⟨_, fun _ => by
    simp only [Thread_ResetEvent_FutexImpl_isSet, ThreadEventCode.isSetOf, bind_assoc,
      pure_bind] <;> rfl, fun _ => by rfl⟩
  σs := Thread_ResetEvent_FutexImpl_setLocals
  Es := Thread_ResetEvent_FutexImpl_setExit
  sret := .ret
  fset := Thread_ResetEvent_FutexImpl_set
  fset_eq := ⟨_, fun _ => by
    simp only [Thread_ResetEvent_FutexImpl_set, ThreadEventCode.fsetOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩
  FS := { σ := Thread_ResetEvent_setLocals, E := Thread_ResetEvent_setExit, ret := .ret,
          fin := fun | .ret => pure () }
  set := Thread_ResetEvent_set
  set_eq _ := by
    simp only [Thread_ResetEvent_set, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σ := Thread_ResetEvent_FutexImpl_waitUntilSetLocals
  E := Thread_ResetEvent_FutexImpl_waitUntilSetExit
  st := Thread_ResetEvent_FutexImpl_waitUntilSetLocals.state
  fd := Thread_ResetEvent_FutexImpl_waitUntilSetLocals.futex_deadline
  setSt s v := { s with state := v }
  setFd s v := { s with futex_deadline := v }
  ret := .ret
  stop := .br36
  rep := .rep37
  again := Thread_ResetEvent_FutexImpl_waitUntilSet.again37
  body := Thread_ResetEvent_FutexImpl_waitUntilSet.loop37
  body_eq := ⟨_, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet.loop37, ThreadEventCode.wusBodyOf,
      bind_assoc, pure_bind, Norm.ite_bind] <;> rfl, by rfl⟩
  wus := Thread_ResetEvent_FutexImpl_waitUntilSet
  wus_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet, ThreadEventCode.wusOf,
      ThreadEventCode.wusTailOf, ThreadEventCode.wusFinOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl⟩
  σf := Thread_ResetEvent_FutexImpl_waitLocals
  Ef := Thread_ResetEvent_FutexImpl_waitExit
  fret := .ret
  fwait := Thread_ResetEvent_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_wait, ThreadEventCode.fwaitOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ => by rfl⟩
  σw := Thread_ResetEvent_waitLocals
  Ew := Thread_ResetEvent_waitExit
  wret := .ret
  wait := Thread_ResetEvent_wait
  wait_eq := ⟨_, _, _, fun _ => by
    simp only [Thread_ResetEvent_wait, ThreadEventCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, by rfl⟩

when_defined Thread_Futex_LinuxImpl_wake

/-- **`Thread.ResetEvent` is an event** (`EventImpl`) in this program; Linux: the setter's wake
is the library's (`LinuxWakeCode.swWake_wp` at the program's `Futex.linuxWake`). -/
def resetEvent [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => Futex.linuxWake.swWake_wp hE hcost

end_when

when_defined Thread_Futex_DarwinImpl_wake

namespace ResetEvent

variable {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

open FEvent (GoneUnjoined)

/-- The tick of std's macOS wake loop by the setter at `sw`, paid from its positive unmetered
fragment: out of the lock's code by the lock's invariant, `gone` by its existence (`Inv.swex`)
and THR-12 (`FLock.Fits.wp_tick_unmetered_exactUnjoined`). -/
theorem tickSw (hE : L.Fits (E.prim L) P U ok) {t : ThreadId} {g : γ}
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hu : 0 < (L.part g).gh.ac.frag .unmetered)
    (hjoin : GoneUnjoined L E P t g) {G : ThreadId → γ} {m : Mem} {d : Nat}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hc : m.current = t) (hi : P.inv (upd G t (E.set g .sw)) m)
    (h : ∀ m', m'.current = t → P.inv (upd G t (E.set g .sw)) m' → Q () G m' d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G m d := by
  have hu' : 0 < (L.part (E.set g .sw)).gh.ac.frag .unmetered := by rw [hE.lpart]; exact hu
  rcases hgo with hgo | hgo
  · exact hE.wp_tick_unmetered_exact hi hc (by rw [hE.lph, hgo]; decide) hu'
      fun hc' hi' => h _ hc' hi'
  · obtain ⟨rX, -, hU⟩ := (hE.inv _ _).mp hi
    exact hE.wp_tick_unmetered_exactUnjoined hi hc
      ((hE.wInv _ _ _ hU).swex t (by rw [upd_self, E.ph_set]))
      (hjoin hgo _ m .sw (by rw [upd_self]) hi) hu' fun hc' hi' => h _ hc' hi'

/-- macOS: the setter's `wake(maxInt(u32))` at `sw` is std's loop of `__ulock_wake` with
`WAKE_ALL`, repeated on a spurious `EINTR` (`Futex.wake_wp`); each tick is paid by `tickSw`; it
is done (`sd`). -/
theorem wakeSw_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId}
    {g : γ} (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hjoin : GoneUnjoined L E P t g)
    {G : ThreadId → γ} {m : Mem} {k : Nat} (hc : m.current = t)
    (hi : P.inv (upd G t (E.set g .sw)) m) :
    P.WP t (Thread_Futex_wake E.W.ptr (4294967295 : BitVec 32)) (fun _ G' m' d' => d' < k ∧
      m'.current = t ∧ E.IsSet m' ∧ P.inv (upd G' t (E.set g .sd)) m') G m k :=
  Futex.wake_wp hcost (by decide)
    (I := fun G m => m.current = t ∧ P.inv (upd G t (E.set g .sw)) m)
    (D := fun G m => m.current = t ∧ E.IsSet m ∧ P.inv (upd G t (E.set g .sd)) m)
    (fun _ _ hI => hE.wordWordAt (hE.wRest rfl) hI.2)
    (fun hI hq => tickSw hE hgo hu hjoin hI.1 hI.2 fun m' hc' hi' => hq m' ⟨hc', hi'⟩)
    (fun hI hq => FLock.wp_pick hE hI.2
      (fun k hk a G₁ m' hc hi' => hq k hk a G₁ m' ⟨hc, hi'⟩) hcost)
    (fun hI hq => FEvent.wp_osWake hE (spurious := true)
      (fun k hk => by
        rw [show (if Zig.gt false (4294967295 : BitVec 32) (1 : BitVec 32) then
          (none : Option Nat) else some 1) = none by decide] at hk
        cases hk)
      (E.ph_set _ _) (by rw [hE.lph]; exact hgo) hI.2 fun k hk r G₁ m' hc hr =>
        hq k hk r G₁ m' (by
          rcases hr with ⟨⟨j, rfl, -⟩, hs, hi'⟩ | ⟨-, rfl, hi'⟩
          · rw [E.set_set] at hi'
            exact .inl ⟨⟨j, rfl⟩, hc, hs, hi'⟩
          · exact .inr ⟨rfl, hc, hi'⟩))
    ⟨hc, hi⟩ fun _ _ _ hd hD => ⟨hd, hD⟩

end ResetEvent

/-- **`Thread.ResetEvent` is an event** (`EventImpl`) in this program; macOS: the setter's wake
is the `DarwinImpl.wake` loop (`ResetEvent.wakeSw_wp`). -/
def resetEvent [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => ResetEvent.wakeSw_wp hE hcost

end_when

end Threadsync
