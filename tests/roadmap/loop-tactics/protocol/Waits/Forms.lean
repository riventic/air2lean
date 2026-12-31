import Proofs.Shared.Handoff.CancelForms
import ZigLean.Sep.Fsym.AutoWP

/-!
# Loops over the hand-off's protocol (P09, docs/invariant-synthesis.md)

A code structure (`Waits`) whose programs wait for the hand-off's `ready` (`Proofs/Shared/Handoff/`), in place of a
translation: `Proof.lean` walks `recv`, whose loop `yield` repeats by two paths that end with different steps. The other
loops are outside the family (`Air2Lean/InvGenProtocol.lean`); the record of `Waits/Inv.lean` says why each one is.

The wait of `Asks` and `Twins` is a parameter, with the hand-off's `WaitStep` for its step: `Proof.lean` walks `runAsk` for
every such wait. `Asks.lose` and the loops of `Twins` are outside the family.
-/

namespace Waits

open Zig Zig.Conc Zig.Conc.Proto Zig.Handoff

section Forms

variable {Tgt σ E : Type}

/-- The load of `ready`. -/
def readyOf (eb : BoolEnc) (p : Ptr) : CM Tgt σ Bool := do
  let q ← callMC (ptrProject p (·.add 20))
  (letI := eb.enc; Zig.load Bool 1 q)

/-- The condition's wait. -/
def waitOf {ω : Type} (wait : Ptr → Io → Ptr → ConcM Tgt ω) (p : Ptr) : CM Tgt σ ω := do
  let q ← callMC (ptrProject p (·.add 4))
  callC (wait q ⟨⟩ p)

/-- `recv`'s loop: at `false` the wait; if `ready` is `false` again, the mutex's `unlock` and `lock`. -/
def yieldOf (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt Unit) (unlock lock : Ptr → Io → ConcM Tgt Unit)
    (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let r ← readyOf eb p
  if !r then do
    waitOf wait p
    let r ← readyOf eb p
    if !r then do
      callC (unlock p ⟨⟩)
      callC (lock p ⟨⟩)
      pure rep
    else pure rep
  else pure stop

/-- A loop that repeats without a call. -/
def spinOf (eb : BoolEnc) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let r ← readyOf eb p
  if !r then pure rep else pure stop

/-- A loop whose wait is out of the mutex from its second iteration on. -/
def dropOf {ω : Type} (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt ω) (unlock : Ptr → Io → ConcM Tgt Unit)
    (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let r ← readyOf eb p
  if !r then do
    let _ ← waitOf wait p
    callC (unlock p ⟨⟩)
    pure rep
  else pure stop

/-- A loop that waits as long as `ready` is `false`. -/
def waitsOf {ω : Type} (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt ω) (rep stop : E) (p : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let r ← readyOf eb p
  if !r then do
    let _ ← waitOf wait p
    pure rep
  else pure stop

/-- A loop that calls the event's `set` under the mutex. -/
def swapOf (eb : BoolEnc) (set : Ptr → Io → ConcM Tgt Unit) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let r ← readyOf eb p
  if !r then do
    callC (set p ⟨⟩)
    pure rep
  else pure stop

/-- A loop that runs the loop `inner` in its body. -/
def outerOf (inner : Ptr → CM Tgt σ E) (again : E → Bool) (rep : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let _ ← loop (inner p) again
  pure rep

/-- The mutex's `lock`, a loop, and `unlock`. -/
def lockedOf [Inhabited σ] (lock unlock : Ptr → Io → ConcM Tgt Unit) (body : Ptr → CM Tgt σ E) (again : E → Bool)
    (p : Ptr) : ConcM Tgt Unit :=
  StateT.run' (do
    callC (lock p ⟨⟩)
    let _ ← loop (body p) again
    callC (unlock p ⟨⟩)) default

/-- A loop out of the mutex: after `lock` and `unlock`. -/
def afterOf [Inhabited σ] (lock unlock : Ptr → Io → ConcM Tgt Unit) (body : Ptr → CM Tgt σ E) (again : E → Bool)
    (p : Ptr) : ConcM Tgt Unit :=
  StateT.run' (do
    callC (lock p ⟨⟩)
    callC (unlock p ⟨⟩)
    let _ ← loop (body p) again) default

/-- A loop with no step before it. -/
def bareOf [Inhabited σ] (body : Ptr → CM Tgt σ E) (again : E → Bool) (p : Ptr) : ConcM Tgt Unit :=
  StateT.run' (do let _ ← loop (body p) again) default

end Forms

/-- The programs. -/
structure Waits (Tgt : Type) where
  M : MutexImpl Tgt
  C : CondImpl Tgt
  Ev : EventImpl Tgt
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  hC : M.c = C.c
  eb : BoolEnc
  σ : Type
  [inh : Inhabited σ]
  E : Type
  rep : E
  stop : E
  again : E → Bool
  again_rep : again rep = true
  again_stop : again stop = false
  yield : Ptr → CM Tgt σ E
  yield_eq : ∀ p, yield p = yieldOf eb C.wait M.unlock M.lock rep stop p
  recv : Ptr → ConcM Tgt Unit
  recv_eq : ∀ p, recv p = lockedOf M.lock M.unlock yield again p
  -- no step on the path that repeats it
  spin : Ptr → CM Tgt σ E
  spin_eq : ∀ p, spin p = spinOf eb rep stop p
  runSpin : Ptr → ConcM Tgt Unit
  runSpin_eq : ∀ p, runSpin p = lockedOf M.lock M.unlock spin again p
  -- a step from another place than the one that the iteration before it ends at
  drop : Ptr → CM Tgt σ E
  drop_eq : ∀ p, drop p = dropOf eb C.wait M.unlock rep stop p
  runDrop : Ptr → ConcM Tgt Unit
  runDrop_eq : ∀ p, runDrop p = lockedOf M.lock M.unlock drop again p
  -- each iteration ends at another place than it starts from
  swap : Ptr → CM Tgt σ E
  swap_eq : ∀ p, swap p = swapOf eb Ev.set rep stop p
  runSwap : Ptr → ConcM Tgt Unit
  runSwap_eq : ∀ p, runSwap p = lockedOf M.lock M.unlock swap again p
  -- entered at another place
  late : Ptr → CM Tgt σ E
  late_eq : ∀ p, late p = waitsOf eb C.wait rep stop p
  runLate : Ptr → ConcM Tgt Unit
  runLate_eq : ∀ p, runLate p = afterOf M.lock M.unlock late again p
  -- entered at a place that no step gives
  bare : Ptr → CM Tgt σ E
  bare_eq : ∀ p, bare p = waitsOf eb C.wait rep stop p
  runBare : Ptr → ConcM Tgt Unit
  runBare_eq : ∀ p, runBare p = bareOf bare again p
  -- a loop in the body
  outer : Ptr → CM Tgt σ E
  outer_eq : ∀ p, outer p = outerOf yield again rep p
  runOuter : Ptr → ConcM Tgt Unit
  runOuter_eq : ∀ p, runOuter p = lockedOf M.lock M.unlock outer again p

attribute [instance] Waits.inh

/-- A statement for the refusal of `Waits.swap` alone, which nothing proves: a step that exchanges the two parts of the
thread, so it leads from no place to itself. -/
def SwapStep (Lo : Layout) {Tgt : Type} (prodOf : Tgt → Option Ptr) (ei : EventImpl Tgt) : Prop :=
  ∀ {p : Ptr} (io : Io) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res},
    (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m →
    (proto Lo prodOf).WP 0 (ei.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto Lo prodOf).inv (upd G' 0 (gH rL rM { ph := .run })) m') G m d

/-- Programs whose wait is a parameter. -/
structure Asks {Tgt ω : Type} (M : MutexImpl Tgt) (wait : Ptr → Io → Ptr → ConcM Tgt ω) where
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  eb : BoolEnc
  σ : Type
  [inh : Inhabited σ]
  E : Type
  rep : E
  stop : E
  again : E → Bool
  again_rep : again rep = true
  again_stop : again stop = false
  ask : Ptr → CM Tgt σ E
  ask_eq : ∀ p, ask p = waitsOf eb wait rep stop p
  runAsk : Ptr → ConcM Tgt Unit
  runAsk_eq : ∀ p, runAsk p = lockedOf M.lock M.unlock ask again p
  -- the wait from another place than the one before it ends at
  lose : Ptr → CM Tgt σ E
  lose_eq : ∀ p, lose p = dropOf eb wait M.unlock rep stop p
  runLose : Ptr → ConcM Tgt Unit
  runLose_eq : ∀ p, runLose p = lockedOf M.lock M.unlock lose again p

attribute [instance] Asks.inh

/-- Programs with two waits of the same type: nothing says which of them a `WaitStep` is about. -/
structure Twins {Tgt : Type} (M : MutexImpl Tgt) (wait hold : Ptr → Io → Ptr → ConcM Tgt Unit) where
  eb : BoolEnc
  σ : Type
  [inh : Inhabited σ]
  E : Type
  rep : E
  stop : E
  again : E → Bool
  again_rep : again rep = true
  again_stop : again stop = false
  twin : Ptr → CM Tgt σ E
  twin_eq : ∀ p, twin p = waitsOf eb hold rep stop p
  runTwin : Ptr → ConcM Tgt Unit
  runTwin_eq : ∀ p, runTwin p = lockedOf M.lock M.unlock twin again p

attribute [instance] Twins.inh

end Waits
