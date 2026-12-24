import IoThreaded.Slots
import ZigLean.Sep.Sync.IoFutexHand

/-!
# `Io.Threaded`'s cancelable wait has no `IoFutexImpl`

The translated `futexWait` first reads the `threadlocal` `Thread.current` (`Syscall.start`).
`IoFutexImpl.waitCancelableSched_wp` promises the wait for every protocol, and says nothing of
that variable: neither a premise nor a part of the client's invariant. `Admin` does not help, it
names the implementation's steps, not the states it runs from. So a protocol whose invariant
admits every memory refutes the rule: in a memory where the variable is undefined the read is
`.unspecified`, which no judgment allows. The file holds over all four translations (0.16.0 and
0.17.1, Linux and macOS).
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace IoThreaded.Cancel

open IoThreaded.Slots

/-- The protocol that asks for nothing. -/
def anyP : Proto Tgt Unit where
  inv _ _ := True
  init _ _ := True
  fin _ := True

/-- A memory whose main thread has an undefined `Thread.current` (global `0`). -/
def undefCurrent : Mem :=
  ((do let b ← Zig.alloc .global 8 8
       modify fun m => m.setTls 0 #[(0, b.block.getD 0)]) : MemM Unit).run {}
    |>.run.elim {} fun r => r.toOption.elim {} (·.2)

/-- The run stops with `.unspecified`. -/
def isUnspecified {α : Type} {n : Nat} : CoN Tgt α n → Bool
  | .leaf (some (.error .unspecified)) => true
  | _ => false

/-- The translated wait reads the undefined variable. -/
theorem wait_unspecified :
    isUnspecified (Io_Threaded_Thread_futexWait ⟨none, 0⟩ 0 none 0 undefCurrent) = true := by
  decide +kernel

/-- **No instance of `IoFutexImpl` has the translated `futexWait` as its cancelable wait**, for
any `Pending`, `Admin` and `waitPre`. -/
theorem no_impl (F : IoFutexImpl Tgt)
    (hF : ∀ io p e, F.waitCancelable io p e = Io_Threaded_Thread_futexWait p e none) : False := by
  have h := F.waitCancelableSched_wp (P := anyP) (p := ⟨none, 0⟩) (e := 0) (t := 0)
    (G := fun _ => ()) (m := undefCurrent) (n := 0) (g := ()) (Q := fun _ _ _ _ => True) ⟨⟩
    rfl rfl rfl trivial (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨0, fun _ hb => nomatch hb⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
  rw [hF] at h
  unfold Proto.WP at h
  have hu := wait_unspecified
  revert h hu
  generalize Io_Threaded_Thread_futexWait ⟨none, 0⟩ 0 none 0 undefCurrent = x
  intro h hu
  unfold isUnspecified at hu
  split at hu
  · simp [Proto.Safe, Error.nativeStops] at h
  · cases hu

/-- **A wait that ignores cancelation requests is an instance**: the cancelable wait is the
uncancelable one and always returns `ok`. -/
def deaf : IoFutexImpl Tgt := { (IoFutexImpl.hand : IoFutexImpl Tgt) with
  waitCancelable io p e := (fun _ => .ok ()) <$> IoFutexImpl.hand.wait io p e
  waitCancelableSched_wp io hcost hns hc hi hkeep hadm hbytes hread h :=
    WP.map (IoFutexImpl.hand.waitSched_wp io hcost hns hc hi hkeep hadm hbytes hread
      fun d hd G₁ m' hc' hi' => h d hd _ G₁ m' hc' hi' (.inl rfl)) }

end IoThreaded.Cancel
