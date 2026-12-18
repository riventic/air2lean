import Futures.Gen
import ZigLean.Sep.Full.Future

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

end Futures.Strict
