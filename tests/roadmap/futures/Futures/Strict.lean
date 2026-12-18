import Futures.Gen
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

theorem square_dispatch (slot : Ptr) (x : BitVec 32) :
    Futures.dispatch (.square_future slot x) =
      (ConcM.liftMem (StateT.lift (Futures.square x)) >>= fun r =>
        ConcM.liftMem (Future.complete slot r)) := rfl

theorem square_run (x : BitVec 32) : (Futures.square x).run = some (.ok (x * x)) := rfl

/-- The record of the `square` task of `x` only. -/
def squareSlot (x : BitVec 32) : Tgt → Option Ptr
  | .square_future slot y => if y = x then slot else none
  | _ => none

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
      refine task_wp (tgt := .square_future slot x) (A := A)
        (fun v _ => LawfulEnc.size_encode v) (by decide) ?_
      refine WP.liftMem' (fun _ he => by
        have := MemM.lift_err he; rw [square_run] at this; cases this) fun v m' hr => ?_
      obtain ⟨hsq, rfl⟩ := MemM.lift_ok hr
      rw [square_run] at hsq
      cases hsq
      exact ⟨rfl, rfl, rfl, r, hi'.current u, sep_lift.mpr ⟨by simp [squareSlot], hp⟩⟩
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
  refine WP.bind (wp_async_from hi (sep_emp.mpr (sep_comm hr)) (by decide)
    (fun slot => by simp [squareSlot]) (fun _ _ h => h) ?_ ?_)
  · intro slot B c G₁ m₁ k r₁ hi₁ hc hpart
    obtain ⟨_, ho'⟩ := hi₁.own
    have hs := storeFutureBytes_tt (p := p) (A := A) (K := .stack) (S := 16)
      (bs := Array.replicate 16 .undef) hal (by decide) (pending_size slot)
      (by decide)
    refine WP.bind (WP.liftM_fowned ((hs.frameL (R := bext b 16 .stack)).frame
      (R := headCells (BitVec 32) slot B c)) ho' hc (Array.getElem?_eq_some_iff.mp hi₁.t0).1
      (by rw [ownOf_main]; exact hpart) fun _ m₂ r₂ _ ho₂ hq₂ hc₂ ht₂ => ?_)
    refine WP.bind (wp_await_task_from (tgt := .square_future slot x) (Inv.mainStep hi₁ ho₂ ht₂) hc₂ hq₂
      (((Unshared.bext _ _ _).sep (Unshared.up _)).sep
        ((Unshared.lift _).sep (Unshared.up _))) (by simp) (by simp [squareSlot])
      (by decide) (by decide) (fun v _ => ⟨LawfulEnc.size_encode v, LawfulEnc.decode_encode v⟩)
      (loadPending_tt hal (fun h => absurd h (by decide)))
      (fun v => storeFuture_tt hal (pending_size slot)
        (FutureProto.consumed_size (LawfulEnc.size_encode v)) (by decide))
      fun v G₃ m₃ k₃ r₃ hv hi₃ hc₃ h₃ => WP.pure' ?_)
    have h₃' := Full.sep_mono_left (fun _ h => Full.sep_emp.mp h) h₃
    simp at hi₃
    exact wp_free_last hi₃ hc₃ h₃' hb h0 (FutureProto.consumed_size
      (LawfulEnc.size_encode v)) (by decide) fun _ hj => ⟨hv, hj⟩
  · intro G₁ m₁ k hi₁ hc
    refine WP.liftMem' (fun _ he => by
      have := MemM.lift_err he; rw [square_run] at this; cases this) fun v m' hv => ?_
    obtain ⟨hsq, rfl⟩ := MemM.lift_ok hv
    rw [square_run] at hsq
    cases hsq
    refine ⟨rfl, ?_⟩
    obtain ⟨_, ho'⟩ := hi₁.own
    have hsize := FutureProto.consumed_size (LawfulEnc.size_encode (x * x))
    have hs := storeFutureBytes_tt (p := p) (A := A) (K := .stack) (S := 16)
      (bs := Array.replicate 16 .undef) hal (by decide) hsize (by decide)
    refine WP.bind (WP.liftM_fowned (hs.frameL (R := bext b 16 .stack)) ho' hc
      (Array.getElem?_eq_some_iff.mp hi₁.t0).1 (by rw [ownOf_main]; exact sep_comm hr)
      fun _ m₂ r₂ _ ho₂ hq₂ hc₂ ht₂ => ?_)
    refine WP.bind (wp_await_consumed_from (v := x * x)
      (by rw [upd_upd]; exact Inv.mainStep hi₁ ho₂ ht₂) hc₂ hq₂
      (loadFuture_tt hal hsize (FutureProto.decode_consumed_def (LawfulEnc.size_encode _)
        (LawfulEnc.decode_encode _) (fun v he => by
          have : (Enc.decode (Array.replicate (Enc.size (BitVec 32)) Byte.undef) :
              Result (BitVec 32)).run = some (.error .unspecified) := by decide
          rw [he] at this; cases this)))
      fun m₃ r₃ hi₃ hc₃ h₃ => WP.pure' ?_)
    exact wp_free_last hi₃ hc₃ h₃ hb h0 hsize (by decide) fun _ hj => ⟨rfl, hj⟩

/-- Every schedule of the generated client avoids errors other than stack overflow. -/
theorem awaitValue_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitValue io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (squareProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (square_task x) (fun _ _ _ _ hq => hq.2) rfl (awaitValue_main σ io x)

end Futures.Strict
