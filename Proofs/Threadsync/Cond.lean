import Proofs.Threadsync.DeadlineInit
import Proofs.Threadsync.ThreadMutex
import Proofs.Threadsync.CondCode

/-!
# `Thread.Condition` of `examples/threadsync` as a condition (`CondImpl`, 0.15.2)

The per-item obligation of `Thread.Condition` (0.15.2's `FutexImpl`) in this program's generated
code: its names and the equations of its functions (`condCode`, a `ThreadCondCode`,
`ZigLean/Sep/Full/ThreadCond.lean`) with the program's `Thread.Mutex` (`threadMutex`), and the
target's wake at the epoch. The condition contract is proved once over the code
(`ThreadCondCode.impl`, `Proofs/Threadsync/CondCode.lean`): `wait` (with no timeout; its
`Deadline` block is on the waiter's stack), `signal` (`wake(1)`) and `broadcast` (`wake(.all)`),
for every protocol that has the condition next to its mutex. `wait` reaches the translated
`std.time.Timer` (OSK-01), so it takes the OS environment: the results hold for every
`[Zig.Os.HasEnv]`. The golden cases' instances are in `Proofs/Threadsync/CondCases.lean`.
-/

open Zig Zig.Conc Zig.Full Zig.Full.FAssn Zig.Conc.Proto

namespace Threadsync

-- Unification must not unfold `WP` into the program (as in `Proofs/Sync/RwLock.lean`).
attribute [local irreducible] Proto.WP

/-- `Thread.Condition`'s code in this program's translation (`ThreadCondCode`,
`ZigLean/Sep/Full/ThreadCond.lean`): its names and the equations of its functions. -/
def condCode [Zig.Os.HasEnv] : ThreadCondCode Tgt where
  M := threadMutex
  wake := Thread_Futex_wake
  dassert := debug_assert
  dinit := Thread_Futex_Deadline_init
  dinit_eq := dinit_eq
  σd := Thread_Futex_Deadline_waitLocals
  Ed := Thread_Futex_Deadline_waitExit
  dret := .ret
  dwait := Thread_Futex_Deadline_wait
  dwait_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Futex_Deadline_wait, ThreadCondCode.dwaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩
  σs := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals
  Es := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit
  sst := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals.state
  ssetSt s v := { s with state := v }
  sret := .ret
  srep := .rep9
  sagain := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.again9
  sbody := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9
  sbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9,
      ThreadCondCode.w1bodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeOne := Thread_Condition_FutexImpl_wake__anon_b3c587c57789
  wakeOne_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FS := { σ := Thread_Condition_signalLocals, E := Thread_Condition_signalExit, ret := .ret,
          fin := fun | .ret => pure () }
  signal := Thread_Condition_signal
  signal_eq _ := by
    simp only [Thread_Condition_signal, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals
  Eb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit
  bst := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals.state
  bsetSt s v := { s with state := v }
  bret := .ret
  brep := .rep9
  bagain := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.again9
  bbody := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9
  bbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9,
      ThreadCondCode.wAbodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeAll := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6
  wakeAll_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FB := { σ := Thread_Condition_broadcastLocals, E := Thread_Condition_broadcastExit,
          ret := .ret, fin := fun | .ret => pure () }
  broadcast := Thread_Condition_broadcast
  broadcast_eq _ := by
    simp only [Thread_Condition_broadcast, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σ := Thread_Condition_FutexImpl_waitLocals
  E := Thread_Condition_FutexImpl_waitExit
  ep := Thread_Condition_FutexImpl_waitLocals.epoch
  st := Thread_Condition_FutexImpl_waitLocals.state
  fd := Thread_Condition_FutexImpl_waitLocals.futex_deadline
  setEp s v := { s with epoch := v }
  setSt s v := { s with state := v }
  setFd s v := { s with futex_deadline := v }
  done := .ret (.ok ())
  istop := .br106
  irep := .rep107
  orep := .rep29
  iagain := Thread_Condition_FutexImpl_wait.again107
  oagain := Thread_Condition_FutexImpl_wait.again29
  inner := Thread_Condition_FutexImpl_wait.loop107
  inner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop107, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  pay _ := pure ()
  pay_ok := rfl
  outer := Thread_Condition_FutexImpl_wait.loop29
  outer_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop29, ThreadCondCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, by rfl, by rfl⟩
  fwait := Thread_Condition_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait, ThreadCondCode.fwaitOf, bind_assoc,
      pure_bind] <;> rfl, by rfl⟩
  σw := Thread_Condition_waitLocals
  Ew := Thread_Condition_waitExit
  wret := .ret
  payW _ := pure ()
  payW_ok := rfl
  wait := Thread_Condition_wait
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Condition_wait, ThreadCondCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩

when_defined Thread_Futex_LinuxImpl_wake

/-- **`Thread.Condition` is a condition** (`CondImpl`) in this program, with its `Thread.Mutex`
(`threadMutex`); Linux: the wake at the epoch is the library's (`LinuxWakeCode.epWake_wp` at the
program's `Futex.linuxWake`). -/
def threadCond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => Futex.linuxWake.epWake_wp hC hcost

end_when

when_defined Thread_Futex_DarwinImpl_wake

section
variable {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- macOS: std's wake repeats after a spurious `EINTR`; the signaller's positive unmetered
fragment pays each tick of that loop (`hu`), at the same place (`wk`). -/
theorem epWake_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} {q nw : Nat} {sh : Array Word.Entry}
    {w : BitVec 32} (hw : 0 < w.toNat) (hnw : nw ≤ w.toNat) (_hnb : nw < 2 ^ 31)
    (hg : C.ph g = .wk nw q sh) (hgo : L.ph g ≠ .gone)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hcur : m.current = t)
    (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d', d' < n → ∀ G₁ m', m'.current = t → C.S.Prefix sh m' →
      P.inv (upd G₁ t (C.set g .out)) m' → Q () G₁ m' d') :
    P.WP t (Thread_Futex_wake C.Ep.ptr w) Q G m n :=
  Futex.wake_wp hcost (by rintro rfl; exact absurd hw (by decide))
    (I := fun G m => m.current = t ∧ P.inv (upd G t g) m)
    (D := fun G m => m.current = t ∧ C.S.Prefix sh m ∧ P.inv (upd G t (C.set g .out)) m)
    (fun _ _ hI => hC.wordWordAt (hC.wRest (.inr rfl)) hI.2)
    (fun hI hq => hC.wp_tick_unmetered_exact hI.2 hI.1 hgo hu fun hc hi' => hq _ ⟨hc, hi'⟩)
    (fun hI hq => FLock.wp_pick hC hI.2
      (fun k hk a G₁ m' hc hi' => hq k hk a G₁ m' ⟨hc, hi'⟩) hcost)
    (fun hI hq => FCond.wp_osWakeEp hC (spurious := true)
      (fun k hk => by
        -- one waiter (`w = 1`), or all of them (`WAKE_ALL`, `w > 1`)
        rw [Zig.gt_unsigned] at hk
        split at hk
        · cases hk
        · rename_i hle
          cases hk
          have h1 : (1 : BitVec 32).toNat = 1 := rfl
          simp only [decide_eq_true_eq] at hle
          omega)
      hg hI.2 fun k hk r G₁ m' hc hr => hq k hk r G₁ m' (by
        rcases hr with ⟨⟨j, rfl, -⟩, hp, hi'⟩ | ⟨-, rfl, hi'⟩
        · exact .inl ⟨⟨j, rfl⟩, hc, hp, hi'⟩
        · exact .inr ⟨rfl, hc, hi'⟩))
    ⟨hcur, hi⟩ fun G' m' d' hd hD => h d' hd G' m' hD.1 hD.2.1 hD.2.2

end

/-- **`Thread.Condition` is a condition** (`CondImpl`) in this program, with its `Thread.Mutex`
(`threadMutex`); macOS: the wake at the epoch is the `DarwinImpl.wake` loop (`epWake_wp`). -/
def threadCond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => epWake_wp hC hcost

end_when

end Threadsync
