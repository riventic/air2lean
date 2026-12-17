import Proofs.MutexCounter.Protocol
import Proofs.Sync.IoMutex
import ZigLean.Sep.Full.AutoWP
import ZigLean.Conc.RunResult

/-!
# `mutexCounter` over all schedules

`mutexCounter` spawns one thread; each of the two threads adds 1 two times to a counter, under
an `Io.Mutex` (translated from Zig 0.16.0's std code; the 0.17.1 translation of this program is
the same code; the futex under it is the model). The result is 4 under every schedule
(`mutexCounter_spec`), and no schedule gives an error (`mutexCounter_safe`): no data race on the
counter, and no deadlock at the futex.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`) and uses only
the mutex contract (`MutexImpl`): this program's `Io.Mutex` is `Sync.ioMutex`. The protocol and
its steps are once for every version (`Proofs/MutexCounter/Protocol.lean`); this file gives the
`Counter`'s layout (`lo`: `io` at 0, the mutex at 16, the counter at 20) and walks `work` (by
`fsym`, with the protocol's steps and the mutex contract as rules) and `main`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Zig.MutexCounter Sync

namespace Sync.MutexCounter

-- Unification must not unfold `WP` into the program (as in `Proofs/Sync/RwLock.lean`).
attribute [local irreducible] Proto.WP

/-- The `Counter`'s layout (module doc). -/
def lo : Layout where
  size := 24
  align := 8
  io := 16
  mo := 16
  c := 2
  c_ok := by decide
  ok := by decide

/-- The kid's argument. -/
def workOf : Tgt → Option Ptr
  | .work p => some p
  | _ => none

/-- This program's protocol. -/
abbrev P : Proto Tgt Gh := proto lo workOf

/-! ## `work` -/

/-- `work`'s loop invariant: thread `t` did `local1` increments and is out of the lock's code. -/
def workInv (rp : Res) (t : ThreadId) (s : workLocals) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = t ∧ ∃ k, s.local1.toNat = k ∧ k ≤ 2 ∧ P.inv (upd G t (gOut rp k)) m

/-- `work`'s loop ends after 2 increments. -/
def workPost (rp : Res) (t : ThreadId) (r : workExit × workLocals) (G : ThreadId → Gh) (m : Mem) (_ : Nat) :
    Prop :=
  r.1 = .br3 ∧ m.current = t ∧ ∃ k, P.inv (upd G t (gOut rp k)) m ∧ k = 2

/-- One run of `work`'s loop: `io`, `lock`, the increment of the counter, `io`, `unlock`. Walked
by `fsym` in its `WP` mode, with the protocol's steps and the mutex contract as rules. -/
theorem loop4_body (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : workLocals)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (h : workInv rp t s G m d) :
    P.WP t ((work.loop4 sPtr).run s) (fun r G' m' d' =>
      if work.again4 r.1 then workInv rp t r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : workLocals) => 0) s)
      else workPost rp t r G' m' d') G m d := by
  obtain ⟨hc, k, hk, hle, hi⟩ := h
  unfold work.loop4
  fsym [(fits (Lo := lo) (workOf := workOf)).wp_tick_plain,
    WP.liftMem_pure (projI (Lo := lo) (workOf := workOf) _ _) rfl,
    (fits (Lo := lo) (workOf := workOf)).wp_readIo lo.st (a := 8) rfl (by decide)
      (fun _ _ _ hu => ⟨_, hu.rest, fun _ _ => id⟩) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht _ => U_rec _ hu ht),
    ioMutex.lock_wp (fits (Lo := lo) (workOf := workOf)) rfl rfl rfl _ (gOut rp k) _ _ trivial
      hp.unmetered,
    ioMutex.unlock_wp (fits (Lo := lo) (workOf := workOf)) rfl rfl rfl,
    (fits (Lo := lo) (workOf := workOf)).wp_hold (g' := gHold rp k),
    (fits (Lo := lo) (workOf := workOf)).wp_hold (g' := gHold rp (k + 1)),
    U_hold (Lo := lo), shape_next, sum_le4, sum_next,
    set_out, set_hold, ph_out, ph_hold, work.again4]

/-- `work`: two runs of its loop. -/
theorem work_spec (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t (gOut rp 0)) m) (hc : m.current = t) :
    P.WP t (work sPtr) (fun _ G' m' _ => m'.current = t ∧ P.inv (upd G' t (gOut rp 2)) m') G m d := by
  unfold work
  fsym [WP.loop _ _ (workInv rp t) (fun _ => 0) (workPost rp t) (loop4_body rp hp t)]

/-- The kid: `work` on the `Counter`, then its end. -/
theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : P.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : P.inv G m) :
    P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } d := by
  cases tgt with
  | work p =>
    obtain ⟨hp, rp, hplain, rfl⟩ := hg
    obtain rfl : p = sPtr := Option.some.inj hp
    have hu1 : u = 1 := by
      obtain ⟨rX, -, hU⟩ := id hi
      have := (shape_work hU.shape (t := u) (k := 0) (by show (G u).2 = _; rw [hgu])).1
      unfold ThreadId at *; omega
    subst hu1
    show P.WP 1 ((fun _ => ()) <$> work sPtr) _ G _ d
    refine WP.map (WP.mono ?_ (work_spec rp (Res.plain_of hplain) 1 G _ d
      (by rw [show gOut rp 0 = G 1 from hgu.symm, upd_same]
          exact fits.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
    rintro _ G' m' _ ⟨-, hi'⟩
    exact qkid (FAssn.Unshared.plain rp hplain) hi'
  | producer p => exact absurd hg.1 (by simp [workOf])
  | producerAll p => exact absurd hg.1 (by simp [workOf])
  | gateWaiter p => exact absurd hg.1 (by simp [workOf])
  | writer p => exact absurd hg.1 (by simp [workOf])
  | semWork p => exact absurd hg.1 (by simp [workOf])

/-! ## `main` -/

theorem main_spec (σ : Placement) (io : Io) (d : Nat) :
    P.WP 0 (mutexCounter io) QM G0 { mem0 σ with current := 0 } d := by
  cases io
  have := FOwned.start0_facts (σ := σ) (m := mem0 σ) rfl
  unfold mutexCounter
  -- the `Counter` (block 0, a stack block) and its stores in the plain mode; the protocol's start
  -- at the spawn; `work`; the join of the kid, the load of the counter, the free
  fsym [FTriple.allocStack', inv_start (Lo := lo) (workOf := workOf),
    inv_spawn (Lo := lo) (workOf := workOf), work_spec, inv_end (Lo := lo) (workOf := workOf),
    wp_join (Lo := lo) (workOf := workOf), WP.liftMem_pure (StructLo.proj (S := lo.st) _ _) rfl,
    Mem.Freeable.of_clocksLe, joinedAll_of_threads, StructLo.BlkOk, Layout.st]

/-! ## The results -/

/-- **`mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 := by
  obtain ⟨_, _, hv, -⟩ := P.run_sound env (Proto.of_available henv) dispatch G0 dispatch_spec
    (fun _ _ _ _ _ hq => hq.2) rfl (main_spec σ io) h
  exact hv

/-- **No run of `mutexCounter` gives an error**: no data race on the counter, no deadlock at the
futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run ≠ some (.error e) :=
  P.run_safe env (Proto.of_available henv) dispatch G0 rfl dispatch_spec (fun _ _ _ _ hq => hq.2) rfl (main_spec σ io)

/-- One schedule completes: under the oracle that always picks option 0, the mutex counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (mutexCounter ⟨⟩) (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Sync.MutexCounter
