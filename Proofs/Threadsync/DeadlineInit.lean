import Proofs.Threadsync.Gen
import Proofs.Threadsync.Deadline

/-!
# `Thread.Futex.Deadline.init(null)` in this program's translation

The facts of `Proofs/Threadsync/Deadline.lean` that read this translation's `Thread.Futex.Deadline`
type and its `init`: `Deadline.init(null)` returns `dl0` (`dinit_eq`, the public instance's
`ThreadCondCode.dinit_eq`, and `Proofs/Threadsync/Event.lean`'s walk).
-/

open Zig Zig.Conc

namespace Threadsync

/-- `Deadline.init(null)`'s bytes after its store of `timeout`. -/
theorem dinit_bytes : Bytes.set (Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0) 0
    (none : Option (BitVec 64)) = dl0 := by
  decide +kernel

/-- `started` stays undefined: a read of it throws `.unspecified`. -/
theorem dinit_started : (Bytes.get time_Timer (dl0 : Bytes Thread_Futex_Deadline) 16 : Result time_Timer).run = some (.error .unspecified) := by
  have h : (match (Bytes.get time_Timer (dl0 : Bytes Thread_Futex_Deadline) 16 : Result time_Timer).run with
    | some (.error .unspecified) => true
    | _ => false) = true := by decide +kernel
  revert h
  generalize (Bytes.get time_Timer (dl0 : Bytes Thread_Futex_Deadline) 16 : Result time_Timer).run = r
  intro h
  split at h
  · rfl
  · cases h

theorem dinit_eq [Zig.Os.HasEnv] : Thread_Futex_Deadline_init none = (pure dl0 : ConcM Tgt _) := by
  unfold Thread_Futex_Deadline_init
  simp only [StateT.run'_eq, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_get,
    map_pure, bind_pure_comp, dinit_bytes, dinit_timeout, liftM, monadLift, MonadLift.monadLift]
  rfl

end Threadsync
