import Handles.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Sync.ForkJoin

/-!
# Moved join handles on the translated code, on every schedule (C07)

`handles.zig` moves the handle of the worker `writeSlot(v)` in the three ways Zig allows. In the logic
the right to join is a resource (`joinRight`, `ZigLean/Sep/Thread/JoinRight.lean`) and moves as the
handle does, by the rules of `ZigLean/Sep/Sync/ForkJoin.lean`:

- `joinByArg_every`: `main` gives the right to a joiner with the spawn argument, and gets the slot and
  the receipt back from the joiner's promise;
- `joinByShared_every`: `main` stores the handle in the global `shared` and gives the joiner the global's
  bytes and the right beside them; the joiner reads there which thread it joins;
- `joinReturned_every`: a helper on the same thread returns the handle, and the right stays in the part.

For every placement, schedule and fuel, in an environment where a spawn succeeds: a run that returns
gives `v`, and no run gives an error. The proofs name the contract of each spawn target and nothing about
the schedule. What the rules reject: a second join, by the one that used the right
(`double_join_rejected`) or by a thread that has the handle in memory without the right
(`second_join_rejected`), and a read of the slot before the join (`early_read_rejected`).
-/

open Zig Zig.Conc Zig.FAssn

namespace Handles.Moved

/-- The global `slot`. -/
abbrev slot : Ptr := ⟨some 0, 0⟩

/-- The global `shared`. -/
abbrev shared : Ptr := ⟨some 1, 0⟩

/-! ## The threads -/

/-- The worker owns `slot`. -/
theorem writeSlot_ok (v w : BitVec 32) :
    FTTriple (up (pts slot 4 w)) (writeSlot v) (fun _ => up (pts slot 4 v)) := by
  fsym

/-- **What each thread starts with and gives back**, with the ledger `γ` and the worker's value `v`: a
joiner starts with the right to join the worker `h`, and gives back what the worker left and the
receipt. -/
inductive Contract (γ : Nat) (v : BitVec 32) : Tgt → FAssn → FAssn → Prop
  | writeSlot (w : BitVec 32) :
      Contract γ v (.writeSlot v) (up (pts slot 4 w)) (up (pts slot 4 v))
  | joinArg (h : ThreadId) :
      Contract γ v (.joinArg h) (joinRight γ h 0) (up (pts slot 4 v) ⋆ joinDone γ h)
  | joinShared (h : ThreadId) (a : BitVec 32) :
      Contract γ v (.joinShared a) (up (pts shared 8 h) ⋆ joinRight γ h 0)
        (up (pts slot 4 v) ⋆ (up (pts shared 8 h) ⋆ joinDone γ h))

/-- The rights of the program: the one name stands for the worker's promise. The worker is above the
joiners, which wait for it. -/
abbrev rights (γ : Nat) (v : BitVec 32) : ForkJoin.Rights Tgt where
  γ := some γ
  prom _ := (up (pts slot 4 v), { lvl := 1 })
  place tgt a := match tgt with
    | .writeSlot _ => a = { lvl := 1 }
    | _ => a = {}

/-- The threads keep their contracts. -/
theorem contract_wp (γ : Nat) (v : BitVec 32) (tgt : Tgt) (B K : FAssn) (a : JoinAt)
    (hC : Contract γ v tgt B K) (hpl : (rights γ v).place tgt a) (t : ThreadId)
    (G : ThreadId → Res × FJ) (m : Mem) (r : Res) (n : Nat) (hc : m.current = t) (hb : B r)
    (hi : (ForkJoin.proto (Contract γ v) (rights γ v)).inv (upd G t (r, .run K [] none a)) m) :
    (ForkJoin.proto (Contract γ v) (rights γ v)).WP t (dispatch tgt)
      (ForkJoin.KidPost (Contract γ v) (rights γ v) t K a) G m n := by
  cases hC with
  | writeSlot w => exact Proto.WP.mono ForkJoin.kidPost_of (ForkJoin.kid_of_triple (writeSlot_ok v w) hc hb hi)
  | joinArg h =>
    obtain rfl : a = {} := hpl
    unfold dispatch joinArg ForkJoin.KidPost
    fsym [ForkJoin.wp_join_right (C := Contract γ v) (J := rights γ v), ForkJoin.dones]
  | joinShared h x =>
    obtain rfl : a = {} := hpl
    unfold dispatch joinShared ForkJoin.KidPost
    fsym [ForkJoin.wp_step (C := Contract γ v) (J := rights γ v),
      ForkJoin.wp_join_right (C := Contract γ v) (J := rights γ v), ForkJoin.dones]

/-! ## The start -/

/-- `shared` before its first store: undefined bytes at an aligned address. -/
def Raw (A : Nat) : FAssn :=
  up (bytesAt shared A 8 .global (Array.replicate 8 .undef)) ⋆ bext 1 8 .global

/-- `main` starts with both globals. -/
theorem start {r : Res} (h : (globals globals0 ⋆ plain) r) :
    ∃ A F, A % 8 = 0 ∧ ((up (pts slot 4 (0 : BitVec 32)) ⋆ Raw A) ⋆ F) r := by
  have h : ((gblock 1 (Array.replicate 8 .undef) 8 .global ⋆
      (gblock 0 (Enc.encode (0 : BitVec 32)) 4 .global ⋆ emp)) ⋆ plain) r := h
  obtain ⟨_, _, hd, rfl, ⟨r₁, r₂, hd', rfl, ⟨A, h1⟩, h0⟩, hp⟩ := h
  obtain ⟨hA, h1⟩ := sep_lift.mp h1
  have h0 := sep_mono_left (fun _ => gblock_pts (T := BitVec 32) (v := 0)
    (LawfulEnc.size_encode _) (LawfulEnc.decode_encode _) (by decide) (by decide)) h0
  have h := show (((_ ⋆ (_ ⋆ _)) ⋆ ((_ ⋆ _) ⋆ _)) ⋆ _) _ from ⟨_, _, hd, rfl, ⟨r₁, r₂, hd', rfl, h1, h0⟩, hp⟩
  have e : ∀ a b c d e f g : FAssn, (((a ⋆ (b ⋆ c)) ⋆ ((d ⋆ e) ⋆ f)) ⋆ g) =
      ((d ⋆ (a ⋆ c)) ⋆ (b ⋆ (e ⋆ (f ⋆ g)))) := by intros; ac_rfl
  rw [e] at h
  exact ⟨A, _, hA.2 (by decide), h⟩

/-- The first store of a handle into `shared`. -/
theorem store_shared {A : Nat} (hA : A % 8 = 0) (h : ThreadId) :
    FTTriple (Raw A) (store (α := ThreadId) 8 shared h)
      (fun _ => up (pts shared 8 h) ⋆ bext 1 8 .global) := by
  have hs : FTTriple (up (bytesAt shared A 8 .global (Array.replicate 8 .undef)))
      (store (α := ThreadId) 8 shared h) (fun _ => up (bytesAt shared A 8 .global
        (writeBytes (Array.replicate 8 .undef) 0 (Enc.encode h)))) := by fsym
  refine (hs.post fun _ r hb => ?_).frame
  rw [writeBytes_all (by rw [LawfulEnc.size_encode]; rfl)] at hb
  exact ⟨⟨A, 8, .global, _, by simpa using hA, LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hb.1,
    by decide⟩, hb.2⟩

/-! ## `main` -/

section Main
variable (env : Env) (henv : env.spawn = .available) (σ : Placement) (fuel : Nat) (o : Nat → Nat)
include henv

/-- **From `main`'s walk to every schedule**: `main` starts with `slot`, `shared` and a new ledger. -/
theorem every (v : BitVec 32) (main : ConcM Tgt (BitVec 32))
    (hmain : ∀ γ m r n A F, m.current = 0 → A % 8 = 0 →
      ((up (pts slot 4 (0 : BitVec 32)) ⋆ Raw A) ⋆ F) r →
      (ForkJoin.proto (Contract γ v) (rights γ v)).inv (upd ForkJoin.G0 0 (r, .run emp [] none {})) m →
      (ForkJoin.proto (Contract γ v) (rights γ v)).WP 0 main
        (ForkJoin.MainPost (Contract γ v) (rights γ v) (· = v)) ForkJoin.G0 m n) :
    (∀ r m, (Sched.run env dispatch fuel o main (mem0 σ)).run = some (.ok (r, m)) → r = v) ∧
      ∀ e, e ≠ .stackOverflow →
        (Sched.run env dispatch fuel o main (mem0 σ)).run ≠ some (.error e) :=
  ForkJoin.results_start_rights (C := fun γ => Contract γ v) (J := fun γ => rights γ v) (a := {})
    (fun _ => rfl) (by decide +kernel)
    (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> rfl) henv
    (fun γ tgt B K a => contract_wp γ v tgt B K a) fun γ m r n hc hg hi =>
      let ⟨A, F, hA, h⟩ := start hg
      hmain γ m r n A F hc hA h hi

set_option maxHeartbeats 1000000 in
/-- **The handle as a spawn argument**: a thread that did not spawn the worker joins it. -/
theorem joinByArg_every (v : BitVec 32) :
    (∀ r m, (Sched.run env dispatch fuel o (joinByArg v) (mem0 σ)).run = some (.ok (r, m)) → r = v) ∧
      ∀ e, e ≠ .stackOverflow →
        (Sched.run env dispatch fuel o (joinByArg v) (mem0 σ)).run ≠ some (.error e) :=
  every env henv σ fuel o v _ fun γ m r n A F hc hA hp hi => by
    unfold joinByArg ForkJoin.MainPost
    fsym [ForkJoin.wp_step (C := Contract γ v) (J := rights γ v),
      ForkJoin.wp_spawn_right (C := Contract γ v) (J := rights γ v) 0 (.writeSlot _),
      ForkJoin.wp_spawn (C := Contract γ v) (J := rights γ v) (.joinArg _),
      ForkJoin.wp_join (C := Contract γ v) (J := rights γ v) (hk := .refl _), ForkJoin.dones]

set_option maxHeartbeats 1000000 in
/-- **The handle in shared memory**: the joiner reads which thread it joins. -/
theorem joinByShared_every (v : BitVec 32) :
    (∀ r m, (Sched.run env dispatch fuel o (joinByShared v) (mem0 σ)).run = some (.ok (r, m)) → r = v) ∧
      ∀ e, e ≠ .stackOverflow →
        (Sched.run env dispatch fuel o (joinByShared v) (mem0 σ)).run ≠ some (.error e) :=
  every env henv σ fuel o v _ fun γ m r n A F hc hA hp hi => by
    unfold joinByShared ForkJoin.MainPost
    fsym [store_shared hA, ForkJoin.wp_step (C := Contract γ v) (J := rights γ v),
      ForkJoin.wp_spawn_right (C := Contract γ v) (J := rights γ v) 0 (.writeSlot _),
      ForkJoin.wp_spawn (C := Contract γ v) (J := rights γ v) (.joinShared _ _),
      ForkJoin.wp_join (C := Contract γ v) (J := rights γ v) (hk := .refl _), ForkJoin.dones]

set_option maxHeartbeats 1000000 in
/-- **The handle as a result**: the caller joins the thread that a helper spawned. -/
theorem joinReturned_every (v : BitVec 32) :
    (∀ r m, (Sched.run env dispatch fuel o (joinReturned v) (mem0 σ)).run = some (.ok (r, m)) → r = v) ∧
      ∀ e, e ≠ .stackOverflow →
        (Sched.run env dispatch fuel o (joinReturned v) (mem0 σ)).run ≠ some (.error e) :=
  every env henv σ fuel o v _ fun γ m r n A F hc hA hp hi => by
    unfold joinReturned spawnWriter ForkJoin.MainPost
    fsym [ForkJoin.wp_step (C := Contract γ v) (J := rights γ v),
      ForkJoin.wp_spawn_right (C := Contract γ v) (J := rights γ v) 0 (.writeSlot _),
      ForkJoin.wp_join_right (C := Contract γ v) (J := rights γ v), ForkJoin.dones]

end Main

/-! ## What the rules reject

Each program is a holder's walk with one thing wrong; `holder_joins` is the same walk without it. -/

section Rejected
variable (γ : Nat) (v : BitVec 32) (h : ThreadId) (G : ThreadId → Res × FJ) (m : Mem) (r : Res) (n : Nat)
  (hc : m.current = 0)
  (hi : (ForkJoin.proto (Contract γ v) (rights γ v)).inv (upd G 0 (r, .run emp [] none {} [h])) m)

/-- A join of `h`, and the load of `slot`. -/
def joinLoad (h : ThreadId) : CM Tgt Unit (BitVec 32) := do
  joinC h
  Zig.load (BitVec 32) 4 slot

include hc hi

/-- The holder of the right joins, and reads what the worker left. -/
theorem holder_joins (hp : (emp ⋆ joinRight γ h 0) r) :
    (ForkJoin.proto (Contract γ v) (rights γ v)).WP 0 ((joinLoad h).run ())
      (fun q _ _ _ => q.1 = v) G m n := by
  unfold joinLoad
  fsym [ForkJoin.wp_step (C := Contract γ v) (J := rights γ v),
    ForkJoin.wp_join_right (C := Contract γ v) (J := rights γ v)]

/-- **A second join**: the first one spent the right. -/
theorem double_join_rejected (_hp : (emp ⋆ joinRight γ h 0) r) : True := by
  fail_if_success
    have : (ForkJoin.proto (Contract γ v) (rights γ v)).WP 0
        ((joinC h >>= fun _ => joinLoad h : CM Tgt Unit (BitVec 32)).run ())
        (fun q _ _ _ => q.1 = v) G m n := by
      unfold joinLoad
      fsym [ForkJoin.wp_step (C := Contract γ v) (J := rights γ v),
        ForkJoin.wp_join_right (C := Contract γ v) (J := rights γ v)]
  trivial

/-- **A join by the thread that gave the right away**: it has the handle's bytes and the receipt that
another thread's join left, and no right. -/
theorem second_join_rejected (_hp : (up (pts shared 8 h) ⋆ joinDone γ h) r) : True := by
  fail_if_success
    have : (ForkJoin.proto (Contract γ v) (rights γ v)).WP 0
        ((do let h ← Zig.load ThreadId 8 shared; joinLoad h : CM Tgt Unit (BitVec 32)).run ())
        (fun q _ _ _ => q.1 = v) G m n := by
      unfold joinLoad
      fsym [ForkJoin.wp_step (C := Contract γ v) (J := rights γ v),
        ForkJoin.wp_join_right (C := Contract γ v) (J := rights γ v)]
  trivial

/-- **A read before the join**: `slot` is the worker's. -/
theorem early_read_rejected (_hp : (emp ⋆ joinRight γ h 0) r) : True := by
  fail_if_success
    have : (ForkJoin.proto (Contract γ v) (rights γ v)).WP 0
        ((Zig.load (BitVec 32) 4 slot : CM Tgt Unit (BitVec 32)).run ())
        (fun _ _ _ _ => True) G m n := by
      fsym [ForkJoin.wp_step (C := Contract γ v) (J := rights γ v)]
  trivial

end Rejected

end Handles.Moved
