import DeadlineBudget.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Iface.ClockIface

/-!
# A solver under a time budget (C04), for every `std.Io` and every solver

`solveUntil` of `deadline_budget.zig` reads a monotone clock before every step of a solver, and stops at
the first read at or past the deadline, at an answer, or after `cap` steps. `solveUntil_spec` holds for
**every `Io`** whose slot `now` meets the clock contract with order (`clockOrdPre`/`clockOrdPost`) and
**every solver** whose `step` meets `stepPre`/`stepPost`: its steps are a relation on ghost states, so a step may be
nondeterministic.

What the verdicts say (`Post`), over the solver's states and the clock's reads (`Run`):
* `solved`: a step from a reached state gave the answer, after a read **below** the deadline;
* `expired`: a read was **at or past** the deadline, and no step was done after it;
* `capped`: `cap` steps without an answer, each after a read below the deadline.

The reads of a run never decrease, and none is below the clock's bound at the start. So no step is done
once the clock's bound is at the deadline (`Run.lt_deadline`).
-/

namespace DeadlineBudget.Client

open Zig Zig.FAssn

/-- The nanoseconds of a timestamp. -/
abbrev nanos (t : Io_Timestamp) : Int := t.nanoseconds.toInt

/-- A clock of an `Io`, as the contract with order sees it (`clockOrdPre`): the clocks it answers, those of
them that never decrease, the range of each, and what it owns when the monotone ones are at `lo` or later. -/
structure ClockModel where
  D : Io_Clock → Prop
  mono : Io_Clock → Prop
  V : Io_Clock → Int → Prop
  own : (Io_Clock → Int) → FAssn

/-! ## The solver's contract -/

section Contract

variable {σ : Type}

/-- A solver over the ghost states `σ`: what it owns in a state, and its steps. `Step s b s'` is a step
from `s` to `s'`, where `b` says that it has the answer. -/
structure Model (σ : Type) where
  own : σ → FAssn
  Step : σ → Bool → σ → Prop

/-- The precondition of a solver's step (`Solver.step`) at the argument `a`: the context, in the state `s`. -/
def stepPre (M : Model σ) (ctx : Option Ptr) (s : σ) (a : Option Ptr) : FAssn := ⟪a = ctx⟫ ⋆ M.own s

/-- **What a solver's step promises**: a step of `M` from the state `s`. -/
def stepPost (M : Model σ) (s : σ) (_ : Option Ptr) (b : Bool) : FAssn :=
  FAssn.ex fun s' => ⟪M.Step s b s'⟫ ⋆ M.own s'

/-- The step of the contract (an `fsym` rule: `fsym [solverStep hS]`). -/
theorem solverStep {M : Model σ} {ctx : Option Ptr} {step : Option Ptr → ConcM Tgt Bool}
    (h : ∀ s, FnSpec (stepPre M ctx s) (stepPost M s) step) (s : σ) :
    CTriple (M.own s) (step ctx) (fun b => FAssn.ex fun s' => ⟪M.Step s b s'⟫ ⋆ M.own s') :=
  ((h s).call ctx).pre fun _ hr => sep_lift.2 ⟨rfl, hr⟩

/-! ## The runs of a solver under a deadline -/

/-- `Run Step deadline lo s n b s'`: `n` steps without an answer from `s` to `s'`, each after a read of the
clock below `deadline`. The clock's bound goes from `lo` to `b`: a read is not below the bound before it,
nor above the bound after it, so the reads never decrease. -/
inductive Run (Step : σ → Bool → σ → Prop) (deadline lo : Int) (s : σ) : Nat → Int → σ → Prop
  | start : Run Step deadline lo s 0 lo s
  | step {n b w b' s₁ s₂} : Run Step deadline lo s n b s₁ → Step s₁ false s₂ → b ≤ w → w < deadline →
      w ≤ b' → Run Step deadline lo s (n + 1) b' s₂

/-- What a verdict says (module doc), from the clock's bound `lo` and the solver's state `s`. In `solved`
and `expired`, `w` is the last read. -/
inductive Post (Step : σ → Bool → σ → Prop) (deadline lo : Int) (s : σ) (cap : Nat) : Verdict → σ → Prop
  | solved {n b w s₁ s₂} : Run Step deadline lo s n b s₁ → Step s₁ true s₂ → n < cap → b ≤ w → w < deadline →
      Post Step deadline lo s cap .solved s₂
  | expired {n b w s₁} : Run Step deadline lo s n b s₁ → n < cap → b ≤ w → deadline ≤ w →
      Post Step deadline lo s cap .expired s₁
  | capped {b s₁} : Run Step deadline lo s cap b s₁ → Post Step deadline lo s cap .capped s₁

section Lemmas

variable {Step : σ → Bool → σ → Prop} {deadline lo b w b' : Int} {s s₁ s₂ : σ} {n m cap : Nat}

/-- The clock's bound never decreases. -/
theorem Run.le (h : Run Step deadline lo s n b s₁) : lo ≤ b := by
  induction h with
  | start => exact Int.le_refl _
  | step _ _ hw _ hb ih => exact Int.le_trans ih (Int.le_trans hw hb)

/-- A step is done only when the clock's bound at the start is below the deadline. -/
theorem Run.lt_deadline (h : Run Step deadline lo s n b s₁) (hn : n ≠ 0) : lo < deadline := by
  cases h with
  | start => exact absurd rfl hn
  | step h _ hw hd _ => exact Int.lt_of_le_of_lt (Int.le_trans h.le hw) hd

/-! The introduction rules, for `fsym` (counts up to arithmetic, a step's answer as the branch on it
states it). -/

@[fsym] theorem Run.zero (hn : n = 0) : Run Step deadline lo s n lo s := hn ▸ .start

@[fsym] theorem Run.succ {a : Bool} (h : Run Step deadline lo s n b s₁) (hs : Step s₁ a s₂)
    (ha : ¬a = true) (hw : b ≤ w) (hd : w < deadline) (hb : w ≤ b') (hm : m = n + 1) :
    Run Step deadline lo s m b' s₂ :=
  hm ▸ .step h (Bool.eq_false_iff.2 ha ▸ hs) hw hd hb

@[fsym] theorem Post.of_solved (h : Run Step deadline lo s n b s₁) (hs : Step s₁ true s₂) (hn : n < cap)
    (hw : b ≤ w) (hd : w < deadline) : Post Step deadline lo s cap .solved s₂ := .solved h hs hn hw hd

@[fsym] theorem Post.of_expired (h : Run Step deadline lo s n b s₁) (hn : n < cap) (hw : b ≤ w)
    (hd : deadline ≤ w) : Post Step deadline lo s cap .expired s₁ := .expired h hn hw hd

@[fsym] theorem Post.of_capped (h : Run Step deadline lo s n b s₁) (hn : n = cap) :
    Post Step deadline lo s cap .capped s₁ := .capped (hn ▸ h)

end Lemmas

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

/-- The invariant of the loop: a run of `s.i` steps from the state `x` and the clock's bound `start`. Written
by hand: the loop is in no family of `air2lean-invgen`. -/
@[fsym_inv] def _root_.DeadlineBudget.solveUntil.loop7.inv (_ext : Ext) (io : Io) (_sv : Solver)
    (dl : Io_Timestamp) (cap : BitVec 32) (σ : Type) (f : Ptr) (C : ClockModel) (M : Model σ)
    (start : Int) (x : σ) (s0 s : solveUntilLocals) : FAssn :=
  FAssn.ex fun lo' : Io_Clock → Int => FAssn.ex fun x' : σ =>
    ⟪s.i.toNat ≤ cap.toNat⟫ ⋆ ⟪Run M.Step (nanos dl) start x s.i.toNat (lo' .awake) x'⟫ ⋆
      vtR (io.vtable.add 704) [f] ⋆ C.own lo' ⋆ M.own x' ⋆ plain

/-- The exit post of the loop: the verdict's meaning; leaving the loop at its condition is `capped`. -/
@[fsym_inv] def _root_.DeadlineBudget.solveUntil.loop7.post (io : Io) (dl : Io_Timestamp) (cap : BitVec 32)
    (σ : Type) (f : Ptr) (C : ClockModel) (M : Model σ) (start : Int) (x : σ)
    (r : solveUntilExit × solveUntilLocals) : FAssn :=
  FAssn.ex fun lo' : Io_Clock → Int => FAssn.ex fun x' : σ =>
    ⟪(match r.1 with
      | .ret v => Post M.Step (nanos dl) start x cap.toNat v x'
      | .br6 => Post M.Step (nanos dl) start x cap.toNat .capped x'
      | _ => False)⟫ ⋆
      vtR (io.vtable.add 704) [f] ⋆ C.own lo' ⋆ M.own x' ⋆ plain

variable {σ : Type} {C : ClockModel} {M : Model σ}

set_option maxHeartbeats 4000000 in
/-- **`solveUntil`**, for every `Io` with a monotone `awake` clock and every solver (module doc). -/
theorem solveUntil_spec (io : Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (sv : Solver)
    (h : ∀ lo, FnSpec (clockOrdPre C.D io.userdata C.own lo) (clockOrdPost C.mono nanos C.V C.own lo)
      (nowTbl.callOr nowEnv f)) (hD : C.D .awake) (hm : C.mono .awake)
    (hS : ∀ s, FnSpec (stepPre M sv.ctx s) (stepPost M s) (stepTbl.callOr stepEnv sv.step))
    (dl : Io_Timestamp) (cap : BitVec 32) (lo : Io_Clock → Int) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own lo ⋆ M.own x ⋆ plain) (solveUntil io sv dl cap)
      (fun r => FAssn.ex fun x' : σ => ⟪Post M.Step (nanos dl) (lo .awake) x cap.toNat r x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ FAssn.ex C.own ⋆ M.own x' ⋆ plain) := by
  fsym [FnSpec.clockOrd h .awake hD hm, solverStep hS]

omit [Ext] in
/-- A sum in the range of an `i96` does not wrap. -/
theorem add_i96 (a b : BitVec 96) (h : -2 ^ 95 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 95) :
    a.saddOverflow b = false ∧ (a + b).toInt = a.toInt + b.toInt := by
  have ho : a.saddOverflow b = false := by
    simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  exact ⟨ho, BitVec.toInt_add_of_not_saddOverflow (by simp [ho])⟩

set_option maxHeartbeats 4000000 in
/-- **`solveWithin`**: the verdict of `solveUntil` for a deadline `dl` that is the budget after a first read
`t`, itself not below the clock's bound; the run starts at the bound `b` that this read leaves. `hB`: the
budget after any time of the clock is in the range of a timestamp (`addDuration` is checked). -/
theorem solveWithin_spec (io : Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (sv : Solver)
    (h : ∀ lo, FnSpec (clockOrdPre C.D io.userdata C.own lo) (clockOrdPost C.mono nanos C.V C.own lo)
      (nowTbl.callOr nowEnv f)) (hD : C.D .awake) (hm : C.mono .awake)
    (hS : ∀ s, FnSpec (stepPre M sv.ctx s) (stepPost M s) (stepTbl.callOr stepEnv sv.step)) (budget : Io_Duration)
    (hB : ∀ v, C.V .awake v → -2 ^ 95 ≤ v + budget.nanoseconds.toInt ∧ v + budget.nanoseconds.toInt < 2 ^ 95)
    (cap : BitVec 32) (lo : Io_Clock → Int) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own lo ⋆ M.own x ⋆ plain) (solveWithin io sv budget cap)
      (fun r => FAssn.ex fun t : Int => FAssn.ex fun b : Int => FAssn.ex fun dl : Io_Timestamp =>
        FAssn.ex fun x' : σ =>
        ⟪lo .awake ≤ t ∧ t ≤ b ∧ nanos dl = t + budget.nanoseconds.toInt⟫ ⋆
        ⟪Post M.Step (nanos dl) b x cap.toNat r x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ FAssn.ex C.own ⋆ M.own x' ⋆ plain) := by
  fsym [FnSpec.clockOrd h .awake hD hm, solveUntil_spec io f hv sv h hD hm hS]
  · exact (add_i96 _ _ (hB _ ‹_›)).1
  · exact (add_i96 _ _ (hB _ ‹_›)).2

end DeadlineBudget.Client
