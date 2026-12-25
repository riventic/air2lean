import ZigLean.Env
import ZigLean.Os.Clock

/-!
# OSK-01's clocks as ENV-02's clock operation (E03)

ENV-02 (`Zig.Env.Ops.clock`) reads a clock as an environment operation: it returns the next
state, so two adjacent reads may differ, and no request makes a monotone clock read less later
(`Contract.clockMonotone`). OSK-01 (`Zig.Os.readClock`, the model of `clock_gettime` that the
translator binds) gives the `i`-th clock read of the run `Env.clock k i` and counts the read.
So OSK-01 is ENV-02's clock with the run's read count as the state (`Ops.withOsClock`, for any
I/O operations): `readClock_withOsClock` is the read, and `withOsClock_contract` gives the
contract from the clock conjunct of `Os.Env.Valid` (`Os.Env.ClockMono`) and the contract of the
I/O operations (decision of 2026-12-17, PR #1138).

The host installed in `Zig.Mem` (`Mem.host`) and the run's read count (`Mem.os.clockReads`) are two
places, and no invariant ties them: a client proved against `Contract` for the installed host says
nothing about translated `clock_gettime`. The full-state logic owns the two apart, as the
environment fragments `hostOwn H` and `clockOwn n` (docs/sep-full-state.md §Environment fragments).
Translated clock code is proved over `clockOwn` with the rules of `ZigLean/Sep/Os/EnvClock.lean`,
down to OSK-01 (`now_slot`, tests/roadmap/io-clock). `clockOwn` is exclusive, so these proofs are
about one thread that reads the clocks at a time (engine-ledger row `env-host-resource`).
-/

namespace Zig.Env

/-- The I/O operations `ops` with OSK-01's clocks of `env`: the state carries the run's clock
read count, a read of `k` returns `env.clock k i` at count `i` and counts the read, and the
other operations act on `ops`'s state. -/
def Ops.withOsClock {σ : Type} (ops : Ops σ) (env : Os.Env) : Ops (σ × Nat) where
  clock s k := (env.clock k s.2, (s.1, s.2 + 1))
  isOpen s h := ops.isOpen s.1 h
  read s h max := ((ops.read s.1 h max).1, ((ops.read s.1 h max).2, s.2))
  write s h buf := ((ops.write s.1 h buf).1, ((ops.write s.1 h buf).2, s.2))
  close s h := (ops.close s.1 h, s.2)
  call s c := ((ops.call s.1 c).1, ((ops.call s.1 c).2, s.2))

/-- **OSK-01's read is ENV-02's clock read** of `withOsClock` at the memory's read count: the
same value, and the count the read leaves is the next state's. -/
theorem readClock_withOsClock {σ : Type} (ops : Ops σ) (env : Os.Env) (k : Os.Clock) (m : Mem)
    (s : σ) :
    (Os.readClock env k).run m =
      pure (((ops.withOsClock env).clock (s, m.os.clockReads) k).1,
        { m with
          scOff := m.scOffIf true
          os := { m.os with
            clockReads := ((ops.withOsClock env).clock (s, m.os.clockReads) k).2.2 } }) := rfl

/-- **The contract holds for OSK-01's clocks**: the I/O operations' contract and OSK-01's
monotone clocks (`Os.Env.ClockMono`, `Valid`'s `clock_mono`) give
`Contract (ops.withOsClock env)`. -/
theorem withOsClock_contract {σ : Type} {ops : Ops σ} {errs : List IoError} (env : Os.Env)
    (hc : Contract ops errs) (hmono : env.ClockMono) :
    Contract (ops.withOsClock env) errs where
  readBound s h max bytes s' ho hr := by
    simp only [Ops.withOsClock, Prod.mk.injEq] at hr
    exact hc.readBound s.1 h max bytes _ ho (Prod.ext hr.1 rfl)
  readError s h max e s' ho hr := by
    simp only [Ops.withOsClock, Prod.mk.injEq] at hr
    exact hc.readError s.1 h max e _ ho (Prod.ext hr.1 rfl)
  readFrame s h max h' ho := hc.readFrame s.1 h max h' ho
  writeProgress s h buf n s' ho hne hw := by
    simp only [Ops.withOsClock, Prod.mk.injEq] at hw
    exact hc.writeProgress s.1 h buf n _ ho hne (Prod.ext hw.1 rfl)
  writeError s h buf e s' ho hw := by
    simp only [Ops.withOsClock, Prod.mk.injEq] at hw
    exact hc.writeError s.1 h buf e _ ho (Prod.ext hw.1 rfl)
  writeFrame s h buf h' ho := hc.writeFrame s.1 h buf h' ho
  closeReleases s h ho := hc.closeReleases s.1 h ho
  closeFrame s h h' hne := hc.closeFrame s.1 h h' hne
  clockMonotone s r k hk := by
    cases r <;> simp only [Ops.next, Ops.withOsClock] <;> exact hmono k hk _ _ (by omega)

end Zig.Env
