import CondTimed.Base
import ZigLean.Sep.Std.ThreadCondTimed

/-!
# std's `Thread.Condition` with `timedWait`

`cond_timed.zig` in the translations of 0.15.2 and 0.14.1: the program's `Thread.Condition` with
`timedWait` is a `CondTimedImpl`, under the hypothesis `Os.ElapsedFits` on its clock (`timedCond`). The
file supplies the generated names only. `Base` is written by `check.sh`: the futex, timer, deadline,
mutex, condition and event instances of `Proofs/Threadsync` (their `case instances` sections) over this
translation.
-/

namespace CondTimed.Spec

open Zig Zig.Conc Zig.Os CondTimed

/-- `Thread.Condition`'s code with the program's `timedWait`. -/
def condTimedCode [HasEnv] : ThreadCondTimedCode Tgt HasEnv.env :=
  { condCode, deadlineCode with
    twait := Thread_Condition_timedWait
    twait_eq := ⟨Thread_Condition_timedWaitLocals, Thread_Condition_timedWaitExit, inferInstance,
      .ret, _, fun _ _ _ => by
        simp only [Thread_Condition_timedWait, ThreadCondCode.twaitOf, pure_bind]
        rfl, fun _ => by rfl⟩ }

/-- **std's `Thread.Condition` is a condition with a wait that can time out**, in a valid environment,
for a range `V` of the clock in which the elapsed time fits (`ElapsedFits`, a hypothesis that no premise
gives). -/
def timedCond [HasEnv] {V : Clock → Int → Prop} (hv : HasEnv.env.Valid)
    (elapsedFits : ElapsedFits V .boot) :
    CondTimedImpl Tgt Io (T := BitVec 64) (fun _ => True) (fun _ => True) :=
  condTimedCode.implOf cond rfl hv elapsedFits

/-- The program calls the contract's operations. -/
theorem ops_eq [HasEnv] {V : Clock → Int → Prop} (hv : HasEnv.env.Valid)
    (elapsedFits : ElapsedFits V .boot) :
    (fun p q ns => Thread_Condition_timedWait p q ns) =
      (fun p q ns => (timedCond hv elapsedFits).waitTimeout p ⟨⟩ q ns) ∧
    (fun p q => Thread_Condition_wait p q) = (fun p q => cond.wait p ⟨⟩ q) ∧
    (fun p => Thread_Condition_signal p) = (fun p => cond.signal p ⟨⟩) ∧
    (fun p => Thread_Condition_broadcast p) = (fun p => cond.broadcast p ⟨⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩

end CondTimed.Spec
