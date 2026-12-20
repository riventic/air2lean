import Proofs.Threads.Gen.V0_15_2.H_6c696e7578.Gen
import Proofs.Threads.DisjointCode

/-!
# `disjoint` for each golden case with its own translation

The theorems of `Proofs/Threads/Disjoint.lean`, with the same statements, over the committed
module of each golden case whose translation is not the public one (0.15.2 on Linux). The proof
is the one of `Proofs/Threads/DisjointCode.lean`, stated once for every translation; each case's
block is the public module's `case instances` block over the case's own names
(`scripts/gen-integrity.py instances` checks the copy).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn

namespace Threads.CaseContracts.V0_15_2.H_6c696e7578.Disjoint

open Threads.Gen.V0_15_2.H_6c696e7578
open Threads.Disjoint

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

end Threads.CaseContracts.V0_15_2.H_6c696e7578.Disjoint
