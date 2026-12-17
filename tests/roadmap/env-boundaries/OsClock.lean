import ZigLean.Env
import ZigLean.Os.Clock

/-!
# E03: OSK-01's clock reads are an instance of ENV-02

ENV-02 (`Zig.Env.Ops.clock`) reads a clock as an environment operation: it returns the next
state, so two adjacent reads may differ, and no request makes a monotone clock read less later
(`Contract.clockMonotone`). OSK-01 (`Zig.Os.readClock`, the model of `os.linux.clock_gettime`
that the translator binds) gives the `i`-th clock read of the run `Env.clock k i` and counts the
read. So OSK-01 is ENV-02's clock with the run's read count as the state (`Ops.withOsClock`):
`readClock_withOsClock` is the read, and `withOsClock_contract` gives the contract from the clock
conjunct of `Os.Env.Valid` (`clock_mono`) and the contract of the I/O operations. There is one
clock model in E03 (decision of 2026-12-17 on PR #1138).

Two adjacent reads may differ (`osk01_adjacent_reads_differ`), which the former statement of
ENV-02 (a clock as an observation that only `read`, `write` and `close` change) excluded.

`Env.Valid` as a whole is not used: it is unsatisfiable (`Zig.Os.EnvCX.not_valid`,
`docs/architecture-audit/seen-floor-frame-obstruction.md`); only its clock conjunct is.
-/

namespace EnvOsClock
open Zig Zig.Env

/-- The I/O operations `ops` with OSK-01's clocks of `env`: the state carries the run's clock
read count, a read of `k` returns `env.clock k i` at count `i` and counts the read, and the
other operations act on `ops`'s state. -/
def withOsClock {σ : Type} (ops : Ops σ) (env : Os.Env) : Ops (σ × Nat) where
  clock s k := (env.clock k s.2, (s.1, s.2 + 1))
  isOpen s h := ops.isOpen s.1 h
  read s h max := ((ops.read s.1 h max).1, ((ops.read s.1 h max).2, s.2))
  write s h buf := ((ops.write s.1 h buf).1, ((ops.write s.1 h buf).2, s.2))
  close s h := (ops.close s.1 h, s.2)

/-- OSK-01: a clock read from `m` gives `Env.clock k m.os.clockReads` and counts the read. -/
theorem readClock_run (env : Os.Env) (k : Os.Clock) (m : Mem) :
    (Os.readClock env k).run m =
      pure (env.clock k m.os.clockReads,
        { m with os := { m.os with clockReads := m.os.clockReads + 1 } }) := rfl

/-- **OSK-01's read is ENV-02's clock read** of `withOsClock` at the memory's read count: the
same value, and the count the read leaves is the next state's. -/
theorem readClock_withOsClock {σ : Type} (ops : Ops σ) (env : Os.Env) (k : Os.Clock) (m : Mem)
    (s : σ) :
    (Os.readClock env k).run m =
      pure (((withOsClock ops env).clock (s, m.os.clockReads) k).1,
        { m with os := { m.os with
          clockReads := ((withOsClock ops env).clock (s, m.os.clockReads) k).2.2 } }) := rfl

/-- **The contract holds for OSK-01's clocks**: the I/O operations' contract and OSK-01's
monotone clocks (`Os.Env.Valid.clock_mono`) give `Contract (withOsClock ops env)`. -/
theorem withOsClock_contract {σ : Type} {ops : Ops σ} {errs : List IoError} (env : Os.Env)
    (hc : Contract ops errs)
    (hmono : ∀ k, k.monotone = true → ∀ i j, i ≤ j → env.clock k i ≤ env.clock k j) :
    Contract (withOsClock ops env) errs where
  readBound s h max bytes s' ho hr :=
    hc.readBound s.1 h max bytes _ ho (Prod.ext (congrArg Prod.fst hr) rfl)
  readError s h max e s' ho hr :=
    hc.readError s.1 h max e _ ho (Prod.ext (congrArg Prod.fst hr) rfl)
  readFrame s h max h' ho := hc.readFrame s.1 h max h' ho
  writeProgress s h buf n s' ho hne hw :=
    hc.writeProgress s.1 h buf n _ ho hne (Prod.ext (congrArg Prod.fst hw) rfl)
  writeError s h buf e s' ho hw :=
    hc.writeError s.1 h buf e _ ho (Prod.ext (congrArg Prod.fst hw) rfl)
  writeFrame s h buf h' ho := hc.writeFrame s.1 h buf h' ho
  closeReleases s h ho := hc.closeReleases s.1 h ho
  closeFrame s h h' hne := hc.closeFrame s.1 h h' hne
  clockMonotone s r k hk := by
    cases r <;> simp only [Ops.next, withOsClock] <;> exact hmono k hk _ _ (by omega)

/-- An OS environment whose monotone clocks advance by one per read. -/
def ticking : Os.Env := { Os.Env.example with clock := fun _ i => i }

/-- Its clocks meet OSK-01's monotonicity (`Os.Env.Valid.clock_mono`). -/
theorem ticking_clock_mono : ∀ k, k.monotone = true → ∀ i j, i ≤ j →
    ticking.clock k i ≤ ticking.clock k j := fun _ _ _ _ h => h

/-- OSK-01: two adjacent reads of the monotone `awake` clock differ, as ENV-02 allows. -/
theorem osk01_adjacent_reads_differ (m : Mem) :
    ∃ v₁ m₁ v₂ m₂, (Os.readClock ticking .awake).run m = pure (v₁, m₁) ∧
      (Os.readClock ticking .awake).run m₁ = pure (v₂, m₂) ∧ v₁ ≠ v₂ :=
  ⟨_, _, _, _, readClock_run _ _ m, readClock_run _ _ _, by simp [ticking]⟩

/-- Non-vacuity: the closed host's I/O with `ticking`'s clocks meets the contract. -/
theorem ticking_contract : Contract (withOsClock Ops.closedAll ticking) [.inputOutput] :=
  withOsClock_contract ticking
    { readBound := by intro s h max bytes s' ho; simp [Ops.closedAll] at ho
      readError := by intro s h max e s' ho; simp [Ops.closedAll] at ho
      readFrame := by intro s h max h' ho; simp [Ops.closedAll] at ho
      writeProgress := by intro s h buf n s' ho; simp [Ops.closedAll] at ho
      writeError := by intro s h buf e s' ho; simp [Ops.closedAll] at ho
      writeFrame := by intro s h buf h' ho; simp [Ops.closedAll] at ho
      closeReleases := by intro s h ho; simp [Ops.closedAll] at ho
      closeFrame := by intro s h h' _; rfl
      clockMonotone := by intro s r k _; cases r <;> simp [Ops.next, Ops.closedAll] }
    ticking_clock_mono

end EnvOsClock
