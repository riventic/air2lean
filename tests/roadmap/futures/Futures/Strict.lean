import Futures.Proofs
import ZigLean.Sep.Full.Future
import ZigLean.Sep.Full.ThreadFacts
import ZigLean.Sep.Full.AutoAll

/-!
# C08 strict mode: the future clients' tasks over the threads' parts

Instances of the strict future protocol (`ZigLean/Sep/Full/Future.lean`, `FutureS.proto`) for the
generated code `tests/roadmap/futures/futures.zig` (`Futures/Gen.lean`). Each instance picks the
protocol's parameters (the spawn target's record `slotOf`, the task's capture `Cap`, its end
state `Done`, the result's property `R`) and discharges the per-item obligations; the protocol's
lemmas (`task_start`, `task_wp`, `wp_async`, `wp_await`, `wp_cancel`) are stated once for every
client and every task body.

- **`square`** (`awaitValue`, `awaitTwice`): a by-value capture, the result `x *% x`
  (`square_task`: every spawned `square` task ends completed under the protocol, `run_safe`'s
  dispatch obligation).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn

namespace Futures.Strict

open FutureS
open Futures.Proofs (squareSlot square_run square_dispatch undef_u32 checkedSlot checkedSpec
  checked_dispatch checked_run checkedSpec_lawful zeroEnc undef_zero)

/-- The pending `Future(void)` that `awaitOwned` stores decodes with a result already
present. Its task still selects the pending branch of both await and cancel. -/
theorem pending_unit_decode (slot : Ptr) :
    (Enc.decode (Enc.encode ({ task := some slot, result := none } : Future Unit)) :
      Result (Future Unit)) = pure { task := some slot, result := some () } :=
  Future.decode_pending_zero slot rfl rfl

/-- The load obligation for `wp_await_task` and `wp_cancel_task` on this storage. -/
theorem pending_unit_load (p slot : Ptr) (A S : Nat) (K : BlockKind)
    (ha : (A + p.off.toNat) % Future.align Unit = 0) :
    FTTriple (up (bytesAt p A S K (Enc.encode ({ task := some slot, result := none } : Future Unit))))
      (load (Future Unit) (Future.align Unit) p)
      (fun g => ⟪g.task = some slot⟫ ⋆
        up (bytesAt p A S K (Enc.encode ({ task := some slot, result := none } : Future Unit)))) :=
  loadPending_tt ha (fun _ => ⟨(), rfl⟩)

/- The dispatch and pure-result equations are shared with the partial proofs. -/

/-- The strict protocol of `square x`: a by-value capture (`emp`), no end state beyond the
result, which is `x *% x`. -/
abbrev squareProto (x : BitVec 32) :=
  FutureS.proto (α := BitVec 32) (squareSlot x) (fun _ => emp) (fun _ _ => emp)
    (fun r => r = x * x)

/-- **Every `square` task completes under the protocol** (`run_safe`'s dispatch obligation):
from its start (`task_start`) the body computes `x *% x` with no memory access, and
`Future.complete` writes it into the record (`task_wp`). -/
theorem square_task (x : BitVec 32) (tgt : Tgt) (g : Gh Tgt) (hg : (squareProto x).init tgt g)
    (u : ThreadId) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : (squareProto x).inv G m) :
    (squareProto x).WP u (Futures.dispatch tgt) ((squareProto x).QKid u) G
      { m with current := u } n := by
  obtain ⟨r, A, slot, rfl, hsl, hi', hp⟩ := task_start hg hgu hi
  cases tgt with
  | square_future slot' y =>
    simp only [squareSlot] at hsl
    split at hsl
    · rename_i hy
      cases hsl; subst y
      rw [square_dispatch]
      exact task_wp_value hi' hp (by simp [squareSlot]) (square_run x)
        (LawfulEnc.size_encode _) (by decide)
    · cases hsl
  | _ => cases hsl

/-- The postcondition includes the scheduler's requirement that no child remains unjoined. -/
def squarePost (x v : BitVec 32) (_ : ThreadId → Gh Tgt) (m : Mem) (_ : Nat) : Prop :=
  v = x * x ∧ joinedAll 0 m

set_option maxHeartbeats 1000000 in
theorem awaitValue_main (σ : Placement) (io : Io) (x : BitVec 32) (n : Nat) :
    (squareProto x).WP 0 (Futures.awaitValue io x) (squarePost x)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.awaitValue
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  refine WP.bind (WP.liftMem_fowned (by fsym [FTriple.allocStackDrop] : FTTriple plain _ _)
    ho rfl (by simp [Futures.mem0, Mem.ofGlobals]) hp fun p m r _ _ ho₁ hq₁ hc₁ ht₁ _ _ _ _ _ => ?_)
  obtain ⟨A, b, hr⟩ := hq₁
  obtain ⟨⟨hb, h0, ha⟩, hr⟩ := sep_lift.mp hr
  have hal : (A + p.off.toNat) % Future.align (BitVec 32) = 0 := by
    rw [h0]; exact ha
  rw [upd_upd] at ho₁
  have hi : FutureS.Inv (squareSlot x) (fun _ _ => emp) (fun v => v = x * x)
      (upd (fun _ => .none) 0 (.main r [])) m := Inv.init ho₁ (by rw [ht₁]; exact ht)
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine wp_async_await_value hi (sep_comm hr) (Unshared.bext _ _ _)
    (fun slot => by simp [squareSlot]) (square_run x) hal (by decide) (by decide)
    (by decide) (by decide) LawfulEnc.size_encode (LawfulEnc.decode_encode _) undef_u32
    (by decide) fun _ _ _ _ hi' hc hpart => WP.pure' ?_
  exact wp_free_last hi' hc hpart hb h0 (FutureProto.consumed_size
    (LawfulEnc.size_encode _)) (by decide) fun _ hj => ⟨rfl, hj⟩

/-- Every schedule of the generated client avoids errors other than stack overflow. -/
theorem awaitValue_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitValue io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (squareProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (square_task x) (fun _ _ _ _ hq => hq.2) rfl (awaitValue_main σ io x)

section Checked

local instance : Enc (Except ErrName (BitVec 32)) := zeroEnc

abbrev checkedProto (x : BitVec 32) :=
  FutureS.proto (α := Except ErrName (BitVec 32)) (checkedSlot x) (fun _ => emp)
    (fun _ _ => emp) (fun r => r = checkedSpec x)

theorem checked_task (x : BitVec 32) (tgt : Tgt) (g : Gh Tgt) (hg : (checkedProto x).init tgt g)
    (u : ThreadId) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : (checkedProto x).inv G m) :
    (checkedProto x).WP u (Futures.dispatch tgt) ((checkedProto x).QKid u) G
      { m with current := u } n := by
  obtain ⟨r, A, slot, rfl, hsl, hi', hp⟩ := task_start hg hgu hi
  cases tgt with
  | checked_future slot' y =>
    simp only [checkedSlot] at hsl
    split at hsl
    · cases hsl; subst y
      rw [checked_dispatch]
      exact task_wp_value hi' hp (by simp [checkedSlot]) (checked_run x)
        (checkedSpec_lawful x).1 (by decide)
    · cases hsl
  | _ => cases hsl

set_option maxHeartbeats 1000000 in
theorem awaitError_main (σ : Placement) (io : Io) (x : BitVec 32) (n : Nat) :
    (checkedProto x).WP 0 (Futures.awaitError io x)
      (fun v _ m _ => v = checkedSpec x ∧ joinedAll 0 m)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.awaitError
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  refine WP.bind (WP.liftMem_fowned (by fsym [FTriple.allocStackDrop] : FTTriple plain _ _)
    ho rfl (by simp [Futures.mem0, Mem.ofGlobals]) hp fun p m r _ _ ho₁ hq₁ hc₁ ht₁ _ _ _ _ _ => ?_)
  obtain ⟨A, b, hr⟩ := hq₁
  obtain ⟨⟨hb, h0, ha⟩, hr⟩ := sep_lift.mp hr
  have hal : (A + p.off.toNat) % Future.align (Except ErrName (BitVec 32)) = 0 := by
    rw [h0]; exact ha
  rw [upd_upd] at ho₁
  have hi : FutureS.Inv (checkedSlot x) (fun _ _ => emp) (fun v => v = checkedSpec x)
      (upd (fun _ => .none) 0 (.main r [])) m := Inv.init ho₁ (by rw [ht₁]; exact ht)
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine wp_async_await_value hi (sep_comm hr) (Unshared.bext _ _ _)
    (fun slot => by simp [checkedSlot]) (checked_run x) hal (by decide) (by decide)
    (by decide) (by decide) (fun w => errorUnionEnc_size_encode
      (d := ⟨#["Zero"], by decide, by decide⟩) w) (checkedSpec_lawful x).2 undef_zero
    (by decide) fun _ _ _ _ hi' hc hpart => WP.pure' ?_
  exact wp_free_last hi' hc hpart hb h0 (FutureProto.consumed_size
    (checkedSpec_lawful x).1) (by decide) fun _ hj => ⟨rfl, hj⟩

/-- A Zig error such as `error.Zero` is a valid result of the task. -/
theorem awaitError_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitError io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (checkedProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (checked_task x) (fun _ _ _ _ hq => hq.2) rfl (awaitError_main σ io x)

end Checked

end Futures.Strict
