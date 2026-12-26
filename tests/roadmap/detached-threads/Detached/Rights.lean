import Detached.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Sync.ForkJoin

/-!
# Detach as a use of the join right, on the translated code (C07)

`detachGlobal` by the general rules of `ZigLean/Sep/Sync/ForkJoin.lean`: the spawn gives `main` the right
to join the worker (`joinRight`), and the detach spends it for the receipt (`joinDone`). The worker keeps
`slot` for ever: its promise goes to nobody.

- `detachGlobal_every`: for every placement, schedule and fuel, in an environment where a spawn succeeds, a
  run that returns gives 7, and no run gives an error, although `main` may end before the worker;
- `joinAfterDetach_rejected`: the translated `joinAfterDetach` has no walk, since the join needs the right
  that the detach spent; `Witness.lean` shows that it is `.illegal`.

`Global.lean` proves `detachGlobal` with a protocol of its own, and there the end also tells the worker's
record.
-/

open Zig Zig.Conc Zig.FAssn

namespace Detached.Rights

/-- The global `slot`. -/
abbrev slot : Ptr := ⟨some 1, 0⟩

/-- The worker owns `slot`. -/
theorem writeSlot_ok (v w : BitVec 32) :
    FTTriple (up (pts slot 4 w)) (writeSlot v) (fun _ => up (pts slot 4 v)) := by
  fsym

/-- What the worker starts with and keeps. -/
inductive Contract (v : BitVec 32) : Tgt → FAssn → FAssn → Prop
  | writeSlot (w : BitVec 32) : Contract v (.writeSlot v) (up (pts slot 4 w)) (up (pts slot 4 v))

/-- The one name stands for the worker's promise. The worker spawns no thread, so it may be detached. -/
abbrev rights (γ : Nat) (v : BitVec 32) : ForkJoin.Rights Tgt where
  γ := some γ
  prom _ := (up (pts slot 4 v), { lvl := 1, leaf := true })
  place _ a := a = { lvl := 1, leaf := true }

/-- The worker keeps its contract. -/
theorem contract_wp (γ : Nat) (v : BitVec 32) (tgt : Tgt) (B K : FAssn) (a : JoinAt)
    (hC : Contract v tgt B K) (_ : (rights γ v).place tgt a) (t : ThreadId)
    (G : ThreadId → Res × FJ) (m : Mem) (r : Res) (n : Nat) (hc : m.current = t) (hb : B r)
    (hi : (ForkJoin.proto (Contract v) (rights γ v)).inv (upd G t (r, .run K [] none a)) m) :
    (ForkJoin.proto (Contract v) (rights γ v)).WP t (dispatch tgt)
      (ForkJoin.KidPost (Contract v) (rights γ v) t K a) G m n := by
  cases hC with
  | writeSlot w => exact Proto.WP.mono ForkJoin.kidPost_of (ForkJoin.kid_of_triple (writeSlot_ok v w) hc hb hi)

/-- `main` starts with `slot`. -/
theorem start {r : Res} (h : (globals globals0 ⋆ plain) r) :
    ∃ F, (up (pts slot 4 (0 : BitVec 32)) ⋆ F) r :=
  ⟨_, sep_assoc (sep_mono_left (fun _ h => globals_pts (T := BitVec 32) (j := 1) (gs := globals0) (v := 0)
    rfl (LawfulEnc.size_encode _) (LawfulEnc.decode_encode _) (by decide) (by decide) h) h)⟩

set_option maxHeartbeats 1000000 in
/-- **A detached worker, on every schedule**: `main` returns 7 without a join, and no run gives an
error. -/
theorem detachGlobal_every (env : Env) (henv : env.spawn = .available) (σ : Placement) (fuel : Nat)
    (o : Nat → Nat) (v : BitVec 32) :
    (∀ r m, (Sched.run env dispatch fuel o (detachGlobal v) (mem0 σ)).run = some (.ok (r, m)) → r = 7) ∧
      ∀ e, e ≠ .stackOverflow →
        (Sched.run env dispatch fuel o (detachGlobal v) (mem0 σ)).run ≠ some (.error e) :=
  ForkJoin.results_start_rights (φ := (· = 7)) (C := fun _ => Contract v) (J := fun γ => rights γ v)
    (a := {}) (fun _ => rfl) (by simp [Mem.GlobalsFit, globals0, LawfulEnc.size_encode_u32])
    (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> rfl) henv
    (fun γ tgt B K a => contract_wp γ v tgt B K a) fun γ m r n hc hg hi => by
      obtain ⟨F, hp⟩ := start hg
      unfold detachGlobal ForkJoin.MainPost
      fsym [ForkJoin.wp_spawn_right (C := Contract v) (J := rights γ v) 0 (.writeSlot _),
        ForkJoin.wp_detach (C := Contract v) (J := rights γ v), ForkJoin.dones]

section Rejected
variable (γ : Nat) (v : BitVec 32) (m : Mem) (r : Res) (F : FAssn) (n : Nat) (_hc : m.current = 0)
  (_hp : (up (pts slot 4 (0 : BitVec 32)) ⋆ F) r)
  (_hi : (ForkJoin.proto (Contract v) (rights γ v)).inv
    (upd ForkJoin.G0 0 (r, .run emp [] none {})) m)
include n _hc _hp _hi

set_option maxHeartbeats 1000000 in
/-- **No join after a detach**: the walk of `detachGlobal` with the join's rule stops at the join. -/
theorem joinAfterDetach_rejected : True := by
  fail_if_success
    have : (ForkJoin.proto (Contract v) (rights γ v)).WP 0 (joinAfterDetach v)
        (ForkJoin.MainPost (Contract v) (rights γ v) (· = 7)) ForkJoin.G0 m n := by
      unfold joinAfterDetach ForkJoin.MainPost
      fsym [ForkJoin.wp_spawn_right (C := Contract v) (J := rights γ v) 0 (.writeSlot _),
        ForkJoin.wp_detach (C := Contract v) (J := rights γ v),
        ForkJoin.wp_join_right (C := Contract v) (J := rights γ v), ForkJoin.dones]
  trivial

end Rejected

end Detached.Rights
