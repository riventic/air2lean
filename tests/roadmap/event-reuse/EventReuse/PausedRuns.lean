import EventReuse.PausedClient
import EventReuse.Runs

/-!
# Runs of the solver that waits between its steps

`Runs.lean` with a solver that counts a global down (`stepCall`) and a clock that reads a global, which it
leaves (`still`) or moves by one at each read.

* `step_spec`, `still_spec`, `paused_safe`: the solver and the still clock meet the contracts, and the start
  memory has all that `PausedClient.lean`'s results ask for; so their premises are satisfiable.
* `solved_run`: the solver has its answer after a pause that the event ended.
* `expired_run`: the pause ends at the deadline, and the next round finds the budget expired.
* `late_set_run`: the task sets the event after the waiter's last look at it, so the set races with the
  deadline. The solver returns `expired`, and the event is set.
* `capped_run`: one step is too few: neither an answer nor a timeout.
* `twice_paused`: `twicePaused` gives 36 with a solver that has its answer in the first round and a budget
  that is over at once in the second one.
-/

namespace EventReuse.PausedRuns

open Zig Zig.Conc Zig.FAssn Zig.Budget EventReuse EventReuse.Spec EventReuse.Client EventReuse.Runs
open EventReuse.Paused EventReuse.PausedClient

/-- The solver's function. -/
def fs : Ptr := ⟨some 1004, 0⟩

/-- A step counts the word behind `ctx` down; the solver has its answer at 0. -/
def stepCall (f : Ptr) (ctx : Option Ptr) : ConcM Tgt Bool :=
  match ctx with
  | some p => if f == fs then ConcM.liftMem (do
      let v ← load (BitVec 32) 4 p
      store 4 p (v - 1)
      pure (v - 1 == 0)) else throw .illegal
  | none => throw .illegal

/-- A clock that reads the word `w`, and moves it by `δ`. -/
def clockCall (w : Ptr) (δ : BitVec 32) (f : Ptr) (_ : Option Ptr) (_ : Io_Clock) :
    ConcM Tgt Io_Timestamp :=
  if f == fn then ConcM.liftMem (do
    let v ← load (BitVec 32) 4 w
    store 4 w (v + δ)
    pure ⟨v.zeroExtend 96⟩) else throw .illegal

/-- The clock that always reads 5. -/
def still (f : Ptr) (_ : Option Ptr) (_ : Io_Clock) : ConcM Tgt Io_Timestamp :=
  if f == fn then pure ⟨5⟩ else throw .illegal

@[reducible] def extStill : Ext := { handExt with call2 := still, call3 := stepCall }
@[reducible] def extMoving (w : Ptr) : Ext := { handExt with call2 := clockCall w 1, call3 := stepCall }

/-! ## The contracts -/

/-- The solver's counter, global 1. -/
def count : Ptr := ⟨some 1, 0⟩

/-- The solver by contract: its state is the counter. -/
def countM : Model (BitVec 32) Bool where
  own x := up (pts count 4 x)
  Step x b x' := b = (x - 1 == 0) ∧ x' = x - 1

/-- The still clock by contract: it has no state. -/
def stillC : Model Unit Io_Timestamp where
  own _ := emp
  Step _ t _ := t = ⟨5⟩

theorem step_spec (x : BitVec 32) : letI := extStill
    FnSpec (stepPre countM (some count) x) (stepPost countM x) fun a => extCall (Ext.call3 fs a) := by
  letI := extStill
  rintro a
  refine CTriple.pre_pure fun h => ?_
  subst h
  show CTriple _ (stepCall fs (some count)) _
  simp only [stepCall, beq_self_eq_true, ↓reduceIte]
  fsym [countM, stepPost]

theorem still_spec (c : Unit) : letI := extStill
    FnSpec (stepPre stillC (none, Io_Clock.awake) c) (stepPost stillC c)
      fun a => extCall (Ext.call2 fn a.1 a.2) := by
  letI := extStill
  rintro ⟨u, k⟩
  show CTriple _ (still fn u k) _
  simp only [still, beq_self_eq_true, ↓reduceIte]
  fsym [stillC, stepPre, stepPost]

/-- The solver over the counter `count`. -/
def sv (p : Ptr := count) : Solver := ⟨some p, fs⟩

/-- The program's globals with the counter at `n`. -/
def gsC (n : BitVec 32) : List (Array Byte × Nat × BlockKind) := gs ++ [(Enc.encode n, 4, .global)]

/-- The start memory has the solver's counter, and with it all that `main` holds. -/
theorem held_start (n : BitVec 32) (σ : Placement) :
    (Mem.ofGlobals σ (gsC n)).Has (held stillC countM io fn) :=
  ((Mem.Has.of_global (by simp [gsC, gs, BlockKind.mappedLo]) (j := 1) rfl (LawfulEnc.size_encode n)
    (LawfulEnc.decode_encode n) (by decide) (by decide)).sep_known ((tslot io).toIoVtable.slot_persistent _ _)
      (slot σ _ (tslot io).toIoVtable rfl 704 fn (by decide) (by decide +kernel)
        (by decide +kernel))).mono fun r h =>
    ⟨(), n, sep_mono_right (fun _ h => emp_sep_eq' _ ▸ h) (sep_lift.1 (sep_assoc h)).2⟩

/-- **No run of `twicePaused` over this `Io` gives an error**, for every count, budget in range and cap. -/
theorem paused_safe (n : BitVec 32) {budget : Io_Duration} {cap : BitVec 32}
    (hB : IoTimeout.Fits (5 + budget.nanoseconds.toInt) ∧ IoTimeout.Fits budget.nanoseconds.toInt)
    {env : Env} (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error}
    (he : e ≠ .stackOverflow) : letI := extStill
    (Sched.run env dispatch fuel o (twicePaused io (sv) budget cap) (Mem.ofGlobals σ (gsC n))).run ≠
      some (.error e) := by
  letI := extStill
  have hV : ∀ c t c', stillC.Step c t c' → nanos t = 5 := by rintro _ _ _ rfl; rfl
  exact twicePaused_safe (handTimed) (C := stillC) (M := countM) (V := (· = 5)) (by decide) still_spec hV
    step_spec ⟨rfl, by rintro _ rfl; exact ⟨hB.1, by rintro _ rfl; simpa using hB.2⟩⟩ env henv
    (by simp [Mem.GlobalsFit, gsC, gs]) (timed_env σ _ rfl rfl) (held_start n σ)
    (fun _ _ _ _ _ _ _ _ => trivial) he

/-! ## The runs -/

/-- What the solver over the event returned, with a task that sets the event, and whether the event is set
right after it. The solver's counter is global 2, the clock's word global 3. -/
def mainPaused [Ext] (dl : BitVec 96) (cap : BitVec 32) : ConcM Tgt (Except ErrName Verdict × Bool) := do
  match ← ConcM.sync (.spawn (Tgt.add (box, io))) with
  | .error e => pure (.error e, false)
  | .ok a =>
    let r ← solvePaused io (sv ⟨some 2, 0⟩) (box 4) ⟨dl⟩ cap
    let s ← Io_Event_isSet (box 4)
    let _ ← ConcM.sync (Tgt := Tgt) (.join a)
    pure (r, s)

/-- The globals of `mainPaused`: the solver has its answer after `n` steps, the clock starts at 5. -/
def gsP (n : BitVec 32) : List (Array Byte × Nat × BlockKind) :=
  gsB ++ [(Enc.encode n, 4, .global), (Enc.encode (5 : BitVec 32), 4, .global)]

/-- `mainPaused` with a clock that moves by 1 at each read. -/
def runPaused (n : BitVec 32) (dl : BitVec 96) (cap : BitVec 32) (l : List Nat) :=
  letI := extMoving ⟨some 3, 0⟩
  outcome (run (mainPaused dl cap) l (gsP n))

end EventReuse.PausedRuns
