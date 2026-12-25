import IoThreaded.Futex
import ZigLean.Sep.Sync.IoFutexHand

/-!
# When `Io.Threaded`'s cancelable wait is ready (`IoFutexImpl.Ready`)

The translated `futexWait` first reads the `threadlocal` `Thread.current` (`Syscall.start`). In a
memory where that variable is undefined the read is `.unspecified`, which no judgment allows, so the
wait is safe for no protocol there (`wait_not_safe`): the contract asks the caller for `Ready`.

`Io.Threaded` is ready for a thread that it did not start, whose `Thread.current` is `null`. The start
of the program establishes that for the main thread (`main_ready`), and std's start code for a thread
of `std.Thread` (`thread_ready`).

`deaf` is a wait that no request reaches: an instance of the contract, whose cancelable wait says when
`error.Canceled` may come and not that it must.

The file holds over all four translations (0.16.0 and 0.17.1, Linux and macOS).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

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

/-- **The translated cancelable wait is not safe there**, for a protocol that asks for nothing. -/
theorem wait_not_safe (Q : Except ErrName Unit → (ThreadId → Unit) → Mem → Nat → Prop) :
    ¬ anyP.WP 0 (Io_Threaded_Thread_futexWait ⟨none, 0⟩ 0 none) Q (fun _ => ()) undefCurrent 0 := by
  unfold Proto.WP
  have hu := wait_unspecified
  revert hu
  generalize Io_Threaded_Thread_futexWait ⟨none, 0⟩ 0 none 0 undefCurrent = x
  intro hu h
  unfold isUnspecified at hu
  split at hu
  · simp [Proto.Safe, Error.nativeStops] at h
  · cases hu

/-- **The main thread starts ready**: the program's start memory has its `Thread.current` for its
part, and a part that has it is ready. -/
theorem main_ready (σ : Placement) : (Mem.ofGlobals σ globals0).Has (idleCell 0) ∧
    ∀ r, idleCell 0 r → Futex.futex.Ready 0 r (mem0 σ) :=
  Syscall.code.ready_main (by decide +kernel) rfl (Array.mem_singleton.mpr rfl)

/-- **A thread that std starts is ready**: `ConcM.tlsThread` makes its instances (`tlsEnter`), and the
part that has them is ready. -/
theorem thread_ready {ids : Array (BlockId × BlockId)} {R : FAssn} {r : Res} {t : ThreadId} {m : Mem}
    (ht : t < m.threads.size) (h : (R ⋆ tlsOwn tlsInit ids.toList) r) :
    Futex.futex.Ready t r (m.setTls t ids) :=
  Syscall.code.ready_of_tlsEnter rfl (by decide) ht h

/-- **A wait that ignores cancelation requests is an instance**: the cancelable wait is the
uncancelable one and always returns `ok`. -/
def deaf : IoFutexImpl Tgt := { (IoFutexImpl.hand : IoFutexImpl Tgt) with
  waitCancelable io p e := (fun _ => .ok ()) <$> IoFutexImpl.hand.wait io p e
  waitCancelableSched_wp io hcost hns hc hpre _ hi hpart hkeep hbytes hread hcmp h :=
    WP.map (IoFutexImpl.hand.waitSched_wp io hcost hns hc hpre hi hpart hkeep hbytes hread hcmp
      fun d hd G₁ m' hc' hi' => h d hd _ G₁ m' hc' hi' (.inl rfl)) }

end IoThreaded.Cancel
