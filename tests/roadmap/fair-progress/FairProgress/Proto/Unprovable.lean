import FairProgress.Futex
import FairProgress.Spin
import FairProgress.Proto.Adequacy

/-! # Programs that wait forever have no proof, whatever the protocol. -/

namespace Zig.FutexCx
open Zig Zig.Conc Zig.Conc.Proto Zig.Sched

/-- **A futex wait that returns without a wake does not fake progress**: no protocol proves that
this program returns. Every wait returns and the schedule is weakly fair (`lone_weakFair`), but
there is no result (`lone_never`). -/
theorem lone_unprovable {γ : Type} (P : Proto Unit γ) {cr : Nat → (ThreadId → γ) → Nat}
    (hcost : P.cost = some cr) (hstr : P.strict = true)
    {QM : Unit → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → joinedAll 0 m) :
    ¬ ∀ n, P.WP 0 lone QM G0 { m0 with current := 0 } n := by
  intro h
  obtain ⟨B, hB⟩ := returnsFair env (of_available rfl) dispatch G0 hcost hstr hdisp hQM
    (by decide +kernel) h ones lone_weakFair
  obtain ⟨r, hr, -⟩ := hB B (Nat.le_refl _)
  rw [lone_never] at hr; cases hr

/-- **No cyclic waiting**: no protocol proves that two threads that wait for each other return. -/
theorem spin_unprovable {γ : Type} (P : Proto Unit γ) {cr : Nat → (ThreadId → γ) → Nat}
    (hcost : P.cost = some cr) (hstr : P.strict = true)
    {QM : Unit → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (spinDispatch tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → joinedAll 0 m) :
    ¬ ∀ n, P.WP 0 (spinMain : ConcM Unit Unit) QM G0 { ({} : Mem) with current := 0 } n := by
  intro h
  obtain ⟨B, hB⟩ := returnsFair spinEnv (of_available rfl) spinDispatch G0 hcost hstr hdisp hQM
    rfl h roundRobin roundRobin_weakFair
  obtain ⟨r, hr, -⟩ := hB B (Nat.le_refl _)
  rw [SpinCx.spin_never] at hr; cases hr


end Zig.FutexCx
