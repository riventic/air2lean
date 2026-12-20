import Proofs.Threads.Gen
import Proofs.Threads.DisjointCode

/-!
# `disjoint` over all schedules: concurrent separation logic

`disjoint a b` makes two flags `x`, `y` and two contexts `c1 = {&x, a}`, `c2 = {&y, b}`, spawns
`writeFlag(&c1)` and `writeFlag(&c2)`, joins both and returns `x +% y`. It is `race` with two
flags in place of one. The result is `a + b` (wrapping) under every schedule (`disjoint_spec`), and no
schedule gives an error (`disjoint_safe`): the two threads write disjoint bytes, so no race.

The proof is stated once, for every translation, in `Proofs/Threads/DisjointCode.lean` (its
protocol, invariant and rules). The block between the `case instances` markers is this
translation's part: its spawn targets' protocol entry (`kidInit`), the equation of its `writeFlag`
(`writeFlag_eq`), its dispatch and the `fsym` walk of its `disjoint` (`main_spec`), and the two
results. `Proofs/Threads/DisjointCases.lean` has the same block for each other golden case, over
that case's translation (`scripts/gen-integrity.py instances` checks the copies).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Threads

namespace Threads.Disjoint

-- BEGIN case instances
/-- The protocol's start of a spawned thread: a `writeFlag` kid, not done. -/
def kidInit : Tgt → Gh → Prop
  | .writeFlag c, g => ∃ r ac x ax v, g = .kid r c ac x ax v false
  | _, _ => False

/-- `writeFlag` is its normal form (`writeFlagOf`). -/
theorem writeFlag_eq (c : Ptr) : writeFlag c = writeFlagOf c := by
  unfold writeFlag writeFlagOf
  simp [StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, callM, StateT.run_lift]

variable {a b : BitVec 32}

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : (protoOf a b kidInit).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : Inv a b G m) :
    (protoOf a b kidInit).WP u (dispatch tgt) ((protoOf a b kidInit).QKid u) G
      { m with current := u } d := by
  cases tgt with
  | writeFlag c =>
    obtain ⟨r, ac, x, ax, v, rfl⟩ := hg
    show (protoOf a b kidInit).WP u ((fun _ => ()) <$> ConcM.liftMem (writeFlag c)) _ G _ d
    rw [writeFlag_eq]
    exact dispatch_writeFlag kidInit u G m d hu hgu hi
  | _ => exact hg.elim

set_option maxHeartbeats 1000000 in
theorem main_spec (σ : Placement) (d : Nat) :
    (protoOf a b kidInit).WP 0 (disjoint a b) (QM a b) (fun _ => .none)
      { mem0 σ with current := 0 } d := by
  have := FOwned.start0_facts (σ := σ) (m := mem0 σ) rfl
  letI : Inhabited Res := ⟨rnil⟩
  unfold disjoint
  fsym [inv_start (a := a) (b := b), inv_spawn_pre, inv_spawn_one, inv_join_j1, inv_join_j2,
    blk_load, FTTriple.storeAt, FTTriple.ptrProjectAt, WP.liftMem_fownedT (x := Zig.free _),
    protoOf, kidInit, Disjoint.Shape, KidRec,
    ready_j1, ready_j2, joinedAll_of_threads]

/-- **`disjoint a b` gives `a + b` (wrapping) under every schedule** (every oracle `o`, every
`fuel`). -/
theorem disjoint_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (disjoint a b) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok (a + b) := by
  obtain ⟨_, _, hv, -⟩ := (protoOf a b kidInit).run_sound env (Proto.of_available henv) dispatch
    (fun _ => .none) dispatch_spec (fun _ _ _ _ _ hq => hq.2) rfl (main_spec σ) h
  exact hv

/-- **No run of `disjoint a b` gives an error**, under any schedule: no data race (the two threads
write disjoint bytes), no other illegal behaviour. -/
theorem disjoint_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (disjoint a b) (mem0 σ)).run ≠ some (.error e) :=
  (protoOf a b kidInit).run_safe env (Proto.of_available henv) dispatch (fun _ => .none) rfl
    dispatch_spec (fun _ _ _ _ hq => hq.2) rfl (main_spec σ)
-- END case instances

/-- One schedule completes: under the oracle that always picks option 0, `disjoint 1 2` returns
3 within fuel 1000. The kernel computes the run. -/
theorem disjoint_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (disjoint 1 2) (mem0 σ)) = some 3 :=
  ⟨.fresh, by decide +kernel⟩

/-! ## Strength (`docs/sep-threads.md`): the legacy proof's statements, verbatim -/

example (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (disjoint a b) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok (a + b) :=
  disjoint_spec env henv h

example (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (disjoint a b) (mem0 σ)).run ≠ some (.error e) :=
  disjoint_safe env henv

end Threads.Disjoint
