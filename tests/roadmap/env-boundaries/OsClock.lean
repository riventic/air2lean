import ZigLean.Env.OsClock

/-!
# E03: OSK-01's clock reads as ENV-02's, on a clock that ticks

`ZigLean/Env/OsClock.lean` shows that OSK-01's clocks are an instance of ENV-02 (`withOsClock`,
`withOsClock_contract`). Here the instance is not vacuous (`ticking_contract`), and two adjacent
reads differ (`osk01_adjacent_reads_differ`), which the former statement of ENV-02 (a clock as an
observation that only `read`, `write` and `close` change) excluded.

`Env.Valid` as a whole is not used: it is unsatisfiable (`Zig.Os.EnvCX.not_valid`,
`docs/architecture-audit/seen-floor-frame-obstruction.md`); only its clock conjunct is.
-/

namespace EnvOsClock
open Zig Zig.Env

/-- An OS environment whose monotone clocks advance by one per read (stated here, not taken
from `Os.Env.example`, so the witness does not depend on that example's choice). -/
def ticking : Os.Env := { Os.Env.example with clock := fun _ i => i }

/-- Its clocks meet OSK-01's monotonicity (`Os.Env.ClockMono`). -/
theorem ticking_clock_mono : ticking.ClockMono := fun _ _ _ _ h => h

/-- OSK-01: two adjacent reads of the monotone `awake` clock differ, as ENV-02 allows. -/
theorem osk01_adjacent_reads_differ (m : Mem) :
    ∃ v₁ m₁ v₂ m₂, (Os.readClock ticking .awake).run m = pure (v₁, m₁) ∧
      (Os.readClock ticking .awake).run m₁ = pure (v₂, m₂) ∧ v₁ ≠ v₂ :=
  ⟨_, _, _, _, readClock_withOsClock Ops.closedAll ticking .awake m [],
    readClock_withOsClock Ops.closedAll ticking .awake _ [], by simp [ticking, Ops.withOsClock]⟩

/-- Non-vacuity: the closed host's I/O with `ticking`'s clocks meets the contract. -/
theorem ticking_contract : Contract (Ops.closedAll.withOsClock ticking) [.inputOutput] :=
  withOsClock_contract ticking (closedAll_contract _) ticking_clock_mono

end EnvOsClock
