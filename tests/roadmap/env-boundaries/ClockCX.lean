import ZigLean.Env
import ZigLean.Os.Clock

/-!
# E03: OSK-01's clock reads are not an instance of ENV-02's clock observations

ENV-02 (`Zig.Env.Ops.monotonicNow`) reads the monotonic clock as an observation of the
environment state: only `read`, `write` and `close` change that state, so two reads with no
operation between them agree. OSK-01 (`Zig.Os.readClock`, the
model of `os.linux.clock_gettime` that the translator binds) gives the `i`-th read of the run
`Env.clock k i`: a monotone clock may advance between two adjacent reads
(`osk01_adjacent_reads_differ`, with a clock that is monotone as OSK-01 requires). So no
abstraction of the memory into an `Ops` state that a clock read leaves unchanged matches OSK-01
(`osk01_not_env02_instance`): the two clock models of E03 disagree, and one of them must be
restated (engine-ledger row `env-host-resource`, the ENV-02 draft).

`Env.Valid` as a whole is not used: it is unsatisfiable (`Zig.Os.EnvCX.not_valid`,
`docs/architecture-audit/seen-floor-frame-obstruction.md`); only its clock conjunct is.
-/

namespace EnvClockCX
open Zig

/-- An OS environment whose monotone clocks advance by one per read. -/
def ticking : Os.Env := { Os.Env.example with clock := fun _ i => i }

/-- Its clocks meet OSK-01's monotonicity (`Os.Env.Valid.clock_mono`). -/
theorem ticking_clock_mono : ∀ k, k.monotone = true → ∀ i j, i ≤ j →
    ticking.clock k i ≤ ticking.clock k j := fun _ _ _ _ h => h

/-- OSK-01: a clock read from `m` gives `Env.clock k m.os.clockReads` and counts the read. -/
theorem readClock_run (env : Os.Env) (k : Os.Clock) (m : Mem) :
    (Os.readClock env k).run m =
      pure (env.clock k m.os.clockReads,
        { m with os := { m.os with clockReads := m.os.clockReads + 1 } }) := rfl

/-- OSK-01: two adjacent reads of the monotone `awake` clock differ. -/
theorem osk01_adjacent_reads_differ (m : Mem) :
    ∃ v₁ m₁ v₂ m₂, (Os.readClock ticking .awake).run m = pure (v₁, m₁) ∧
      (Os.readClock ticking .awake).run m₁ = pure (v₂, m₂) ∧ v₁ ≠ v₂ :=
  ⟨_, _, _, _, readClock_run _ _ m, readClock_run _ _ _, by simp [ticking]⟩

/-- **No ENV-02 reading of OSK-01.** There is no `Ops` and no abstraction `f` of the memory into
its state such that every OSK-01 read of `awake` returns `ops.monotonicNow` of the abstract state
and leaves that state unchanged (a clock read is no `Ops` operation). -/
theorem osk01_not_env02_instance :
    ¬ ∃ (σ : Type) (ops : Env.Ops σ) (f : Mem → σ), ∀ m v m',
      (Os.readClock ticking .awake).run m = pure (v, m') →
        v = ops.monotonicNow (f m) ∧ f m' = f m := by
  rintro ⟨σ, ops, f, h⟩
  obtain ⟨v₁, m₁, v₂, m₂, h₁, h₂, hne⟩ := osk01_adjacent_reads_differ default
  obtain ⟨e₁, f₁⟩ := h _ _ _ h₁
  obtain ⟨e₂, -⟩ := h _ _ _ h₂
  exact hne (by rw [e₁, e₂, f₁])

end EnvClockCX
