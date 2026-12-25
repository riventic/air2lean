import DeadlineBudget.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Iface.ClockIface

/-!
# A solver under a time budget (C04), for every `std.Io` and every solver

`solveUntil` of `deadline_budget.zig` reads a monotone clock before every step of a solver, and stops at
the first read at or past the deadline, at an answer, or after `cap` steps. `solveUntil_spec` and
`solveWithin_spec` hold for **every `Io`** whose slot `now` meets the clock contract with order
(`clockOrdPre`/`clockOrdPost`) and **every solver** whose `step` meets `StepSpec`: a relation `Step` on
ghost states, so a step may be nondeterministic.

What the verdicts say (`Post`), over the solver's states and the clock's reads (`Run`):
* `solved`: a step from a reached state gave the answer, after a read **below** the deadline;
* `expired`: a read was **at or past** the deadline, and no step was done after it;
* `capped`: `cap` steps without an answer, each after a read below the deadline. So a run in which one of
  the first `cap` reads is at or past the deadline is never `capped` (`Run.below`).

The reads of a run never decrease, and none is below the clock's bound at the start. `Toy.lean` has an
implementation of each contract, and the program over them.
-/

namespace DeadlineBudget.Client

open Zig Zig.FAssn

/-- The nanoseconds of a timestamp. -/
abbrev nanos (t : Io_Timestamp) : Int := t.nanoseconds.toInt

/-! ## The solver's contract -/

section Contract

variable {σ : Type}

/-- **What a solver's step promises** (`Solver.step` at the context `ctx`): from a state `s` it goes to a
state `s'` with `Step s b s'`, where `b` says that it has the answer. `S s` is what the solver owns. -/
def StepSpec (S : σ → FAssn) (Step : σ → Bool → σ → Prop) (ctx : Option Ptr)
    (step : Option Ptr → ConcM Tgt Bool) : Prop :=
  ∀ s, FnSpec (fun a => ⟪a = ctx⟫ ⋆ S s) (fun _ b => FAssn.ex fun s' => ⟪Step s b s'⟫ ⋆ S s') step

/-- The step of the contract (an `fsym` rule). -/
theorem StepSpec.step {S : σ → FAssn} {Step : σ → Bool → σ → Prop} {ctx : Option Ptr}
    {step : Option Ptr → ConcM Tgt Bool} (h : StepSpec S Step ctx step) (s : σ) :
    CTriple (S s) (step ctx) (fun b => FAssn.ex fun s' => ⟪Step s b s'⟫ ⋆ S s') :=
  ((h s).call ctx).pre fun _ hr => sep_lift.2 ⟨rfl, hr⟩

/-! ## The runs of a solver under a deadline -/

/-- `n` steps without an answer from `s` to `s'`, each after a read of the clock below `deadline`. No read
is below `lo` or below an earlier one, and the last one is `v` (`lo` if there is none). -/
inductive Run (Step : σ → Bool → σ → Prop) (deadline lo : Int) (s : σ) : Nat → Int → σ → Prop
  | start : Run Step deadline lo s 0 lo s
  | step {n v w s' s''} : Run Step deadline lo s n v s' → v ≤ w → w < deadline → Step s' false s'' →
      Run Step deadline lo s (n + 1) w s''

/-- What a verdict says (module doc), from the clock's bound `lo` and the solver's state `s`. -/
def Post (Step : σ → Bool → σ → Prop) (deadline lo : Int) (s : σ) (cap : Nat) (r : Verdict) (s' : σ) : Prop :=
  match r with
  | .solved => ∃ n v w s₁, n < cap ∧ Run Step deadline lo s n v s₁ ∧ v ≤ w ∧ w < deadline ∧ Step s₁ true s'
  | .expired => ∃ n v w, n < cap ∧ Run Step deadline lo s n v s' ∧ v ≤ w ∧ deadline ≤ w
  | .capped => ∃ v, Run Step deadline lo s cap v s'

theorem Run.le {Step : σ → Bool → σ → Prop} {deadline lo v : Int} {s s' : σ} {n : Nat}
    (h : Run Step deadline lo s n v s') : lo ≤ v := by
  induction h with
  | start => exact Int.le_refl _
  | step _ h₁ _ _ ih => exact Int.le_trans ih h₁

/-- The last read before a step is below the deadline. -/
theorem Run.below {Step : σ → Bool → σ → Prop} {deadline lo v : Int} {s s' : σ} {n : Nat}
    (h : Run Step deadline lo s n v s') (hn : n ≠ 0) : v < deadline := by
  cases h with
  | start => exact absurd rfl hn
  | step _ _ h _ => exact h

end Contract

/-! ## The client -/

variable [Ext]

/-- The environment's `now` functions: `Ext.call0`. -/
def nowEnv : EnvFn Tgt (Option Ptr × Io_Clock) Io_Timestamp := fun f a => Ext.call0 f a.1 a.2

/-- The program's `now` functions, at their addresses in `mem0`. -/
def nowTbl : Table Tgt (Option Ptr × Io_Clock) Io_Timestamp :=
  [(⟨some 90, 0⟩, fun a => ConcM.liftMem (tickNow a.1 a.2))]

/-- The environment's solvers: `Ext.call1`. -/
def stepEnv : EnvFn Tgt (Option Ptr) Bool := fun f a => Ext.call1 f a

/-- The program's solvers, at their addresses in `mem0`. -/
def stepTbl : Table Tgt (Option Ptr) Bool := [(⟨some 1, 0⟩, fun a => ConcM.liftMem (countStep a))]

/-- The invariant of the loop: `s.i` steps without an answer, and the clock's bound is at or past its last
read. Written by hand: the loop is in no family of `air2lean-invgen`. -/
@[fsym_inv] def _root_.DeadlineBudget.solveUntil.loop7.inv {σ : Type} (io : Io) (sv : Solver) (dl : Io_Timestamp)
    (cap : BitVec 32) (f : Ptr) (R : (Io_Clock → Int) → FAssn) (S : σ → FAssn)
    (Step : σ → Bool → σ → Prop) (lo : Io_Clock → Int) (x : σ) (s₀ s : solveUntilLocals) : FAssn :=
  FAssn.ex fun lo' : Io_Clock → Int => FAssn.ex fun v : Int => FAssn.ex fun x' : σ =>
    ⟪s.i.toNat ≤ cap.toNat ∧ Run Step (nanos dl) (lo .awake) x s.i.toNat v x' ∧ v ≤ lo' .awake⟫ ⋆
      vtR (io.vtable.add 704) [f] ⋆ R lo' ⋆ S x' ⋆ plain

variable {σ : Type} {D mono : Io_Clock → Prop} {V : Io_Clock → Int → Prop} {R : (Io_Clock → Int) → FAssn}
  {S : σ → FAssn} {Step : σ → Bool → σ → Prop}

set_option maxHeartbeats 4000000 in
/-- **`solveUntil`**, for every `Io` with a monotone `awake` clock and every solver (module doc). -/
theorem solveUntil_spec (io : Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (sv : Solver)
    (h : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo) (clockOrdPost mono nanos V R lo) (nowTbl.callOr nowEnv f))
    (hD : D .awake) (hm : mono .awake) (hS : StepSpec S Step sv.ctx (stepTbl.callOr stepEnv sv.step))
    (dl : Io_Timestamp) (cap : BitVec 32) (lo : Io_Clock → Int) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ R lo ⋆ S x ⋆ plain) (solveUntil io sv dl cap)
      (fun r => FAssn.ex fun x' : σ => ⟪Post Step (nanos dl) (lo .awake) x cap.toNat r x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ FAssn.ex R ⋆ S x' ⋆ plain) := by
  fsym [FnSpec.clockOrd h .awake hD hm, hS.step]

end DeadlineBudget.Client
