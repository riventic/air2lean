import Callbacks.Observers
import Callbacks.Proofs

/-!
# Loops that call through a function pointer (P09, ledger row `p09-callback-loop`)

`Callbacks/Observers.lean` is the translator's output for `air-observers/0.17.1`. Its loops call a function
pointer at each item. Every theorem here speaks of every returning run from every memory, for every function
pointer, and no proof states a loop invariant: it is the library's `Zig.replayMM.inv`.

The contract is `askCallback`: `visitCallback` whose callback may ask to stop by the answer `false`. Every
target of the type meets it, because `visitCallback` is stronger.

* `firstRefused_spec`: the exit carries a value of the loop (the place of the item that was refused).
* `both_spec`: two calls in an iteration, each with its own exit.
* `reloaded_spec`: the function pointer is loaded again at every item.
* `ignores` discards the answer. It is proved for a callback that never asks to stop, and refused for one that
  may: the invariant says that no answer so far asked to stop.
* `counts` writes a block of its own. It is refused: the step of its store has no rule, as the relation that the
  contract gives allows no write of the caller.
-/

namespace CallbacksProofs

open Zig Zig.FAssn Zig.External Callbacks CallbackModel

/-- `visitCallback` whose callback may ask to stop: the answer `false`. -/
def askCallback : CallbackContract (BitVec 32) Bool :=
  { visitCallback with
    contract := { visitCallback.contract with post := fun _ _ _ _ => True }
    cancellation := .byResult }

theorem ask_wellFormed : askCallback.WellFormed :=
  ⟨wellFormed.reentrancy, (nomatch ·), wellFormed.borrowed, wellFormed.respects⟩

theorem ask_of_visit {f : Visit} (h : visitCallback.Holds f) : askCallback.Holds f :=
  ⟨ask_wellFormed, h.2.weaken (fun _ _ _ => trivial) (fun _ h => h) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)⟩

/-- This translation's own copy of the callback. -/
theorem sumVisit_same (p : Ptr) (x : BitVec 32) : Observers.sumVisit p x = Callbacks.sumVisit p x := by
  rw [sumVisit_eq]
  simp [Observers.sumVisit, StateT.run'_eq, StateT.run_bind, StateT.run_monadLift]

theorem observer_holds : visitCallback.Holds (fun a => Observers.sumVisit a.1 a.2) := by
  simpa only [sumVisit_same] using sumVisit_holds

section Walks

variable {m₀ m : Mem} {ctx : Ptr} {x : BitVec 32}

/-- The state after an answer: one that asks to stop ends the calls. -/
abbrev Asked (ctx : Ptr) (m₀ : Mem) (r : Bool × Mem) : FAssn :=
  ⟪True⟫ ⋆ if (!r.1) = true then stopped askCallback ctx m₀ r.2 else calls askCallback ctx m₀ r.2

theorem model_ask : FTriple (calls askCallback ctx m₀ m)
    ((replay (Observers.air2lean_model_0 ctx x)).run m) (Asked ctx m₀) :=
  FTriple.replay_call (ask_of_visit (contract_weaker Observers.air2lean_model_0_evidence.1)) trivial

theorem sumVisit_ask : FTriple (calls askCallback ctx m₀ m)
    ((replay (Observers.sumVisit ctx x)).run m) (Asked ctx m₀) :=
  FTriple.replay_call (ask_of_visit observer_holds) trivial

theorem firstRefused_calls {xs : Slice} {cb : Ptr} :
    FTriple (calls askCallback ctx m₀ m) ((replay (Observers.firstRefused xs ctx cb)).run m) fun r =>
      if r.1 = xs.len then calls askCallback ctx m₀ r.2 else stopped askCallback ctx m₀ r.2 := by
  fsym [Observers.firstRefused, Observers.firstRefused.loop7, model_ask, sumVisit_ask]

theorem both_calls {xs ys : Slice} {cb : Ptr} :
    FTriple (calls askCallback ctx m₀ m) ((replay (Observers.both xs ys ctx cb)).run m) fun r =>
      if r.1 = true then calls askCallback ctx m₀ r.2 else stopped askCallback ctx m₀ r.2 := by
  fsym [Observers.both, Observers.both.loop7, model_ask, sumVisit_ask]

theorem reloaded_calls {ops : Ptr} {xs : Slice} :
    FTriple (calls askCallback ctx m₀ m) ((replay (Observers.reloaded ops xs ctx)).run m) fun r =>
      if r.1 = true then calls askCallback ctx m₀ r.2 else stopped askCallback ctx m₀ r.2 := by
  fsym [Observers.reloaded, Observers.reloaded.loop7, model_ask, sumVisit_ask]

/-- The calls' rules for a callback that never asks to stop. -/
theorem model_visit : FTriple (calls visitCallback ctx m₀ m)
    ((replay (Observers.air2lean_model_0 ctx x)).run m)
    (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx m₀ r.2) :=
  FTriple.replay_call_never (contract_weaker Observers.air2lean_model_0_evidence.1) rfl trivial

theorem sumVisit_visit : FTriple (calls visitCallback ctx m₀ m)
    ((replay (Observers.sumVisit ctx x)).run m)
    (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx m₀ r.2) :=
  FTriple.replay_call_never observer_holds rfl trivial

theorem ignores_calls {xs : Slice} {cb : Ptr} :
    FTriple (calls visitCallback ctx m₀ m) ((replay (Observers.ignores xs ctx cb)).run m)
      (fun r => calls visitCallback ctx m₀ r.2) := by
  fsym [Observers.ignores, Observers.ignores.loop7, model_visit, sumVisit_visit]

/-- The answer is ignored: refused for a callback that may ask to stop. -/
example : True := by
  fail_if_success
    have (xs : Slice) (ctx cb : Ptr) (m₀ m : Mem) :
        FTriple (calls askCallback ctx m₀ m) ((replay (Observers.ignores xs ctx cb)).run m)
          (fun r => calls askCallback ctx m₀ r.2) := by
      fsym [Observers.ignores, Observers.ignores.loop7, model_ask, sumVisit_ask]
      done
  trivial

/-- A write of the loop's own: refused also for a callback that never asks to stop. -/
example : True := by
  fail_if_success
    have (xs : Slice) (ctx cb seen : Ptr) (m₀ m : Mem) :
        FTriple (calls visitCallback ctx m₀ m) ((replay (Observers.counts xs ctx cb seen)).run m)
          (fun r => calls visitCallback ctx m₀ r.2) := by
      fsym [Observers.counts, Observers.counts.loop8, model_visit, sumVisit_visit]
      done
  trivial

end Walks

/-- Either way out of a loop that stops at the answer keeps the frame. -/
theorem kept_of_ask {ctx : Ptr} {before after : Mem} {φ : Prop} [Decidable φ]
    (h : if φ then Calls askCallback ctx before after else Stopped askCallback ctx before after) :
    Kept ctx before after := by
  have k : CallsFrame askCallback ctx before after := by
    split at h <;> exact h.frame ask_wellFormed
  exact ⟨k.1, fun b hb => k.2 b hb (by simp [askCallback, visitCallback])⟩

/-- What such a walk says of a returning run, from every memory. -/
theorem spec_of_ask {α : Type} {c : MemM α} {ctx : Ptr} {before after : Mem} {r : α} {φ : α → Prop}
    [DecidablePred φ]
    (ht : FTriple (calls askCallback ctx before before) ((replay c).run before) fun r =>
      if φ r.1 then calls askCallback ctx before r.2 else stopped askCallback ctx before r.2)
    (run : c before = some (.ok (r, after))) :
    if φ r then Calls askCallback ctx before after else Stopped askCallback ctx before after :=
  FTriple.replay_calls (post := fun r =>
      if φ r.1 then Calls askCallback ctx before r.2 else Stopped askCallback ctx before r.2)
    (ht.post fun v _ h => by
      by_cases hv : φ v.1
      · rw [ite_eq_left hv] at h; exact ⟨(ite_eq_left hv).symm ▸ h.1, h.2⟩
      · rw [ite_eq_right hv] at h; exact ⟨(ite_eq_right hv).symm ▸ h.1, h.2⟩) run

/-- Every item was accepted exactly when the result is the length, and the frame is kept either way. -/
theorem firstRefused_spec {xs : Slice} {ctx cb : Ptr} {before after : Mem} {r : BitVec 64}
    (run : Observers.firstRefused xs ctx cb before = some (.ok (r, after))) :
    (if r = xs.len then Calls askCallback ctx before after else Stopped askCallback ctx before after) ∧
      Kept ctx before after :=
  have h := spec_of_ask (φ := (· = xs.len)) firstRefused_calls run
  ⟨h, kept_of_ask h⟩

theorem both_spec {xs ys : Slice} {ctx cb : Ptr} {before after : Mem} {r : Bool}
    (run : Observers.both xs ys ctx cb before = some (.ok (r, after))) :
    (if r = true then Calls askCallback ctx before after else Stopped askCallback ctx before after) ∧
      Kept ctx before after :=
  have h := spec_of_ask (φ := (· = true)) both_calls run
  ⟨h, kept_of_ask h⟩

theorem reloaded_spec {ops : Ptr} {xs : Slice} {ctx : Ptr} {before after : Mem} {r : Bool}
    (run : Observers.reloaded ops xs ctx before = some (.ok (r, after))) :
    (if r = true then Calls askCallback ctx before after else Stopped askCallback ctx before after) ∧
      Kept ctx before after :=
  have h := spec_of_ask (φ := (· = true)) reloaded_calls run
  ⟨h, kept_of_ask h⟩

end CallbacksProofs
