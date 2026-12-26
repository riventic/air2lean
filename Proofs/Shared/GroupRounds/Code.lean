import Proofs.Shared.GroupRounds.Ops
import Proofs.Threadsync.WaitGroup.Code

/-!
# The client `twice` of a wait group, once for every translation and every implementation

`twice` uses one wait group for two tasks, one after the other: `main` starts one finish, spawns a task
(which adds 1 to a counter under a mutex and finishes the group) and waits; it resets the group, checks
that the group is done and its event unset, and does the round again; then it joins the tasks and
returns the counter.

`GroupTwiceCode` is its generated code: the names of a translation with their equations over the normal
forms (`taskFn` is `threadsync.waitGroup`'s, `mainOf`), and the sync objects as their contracts
(`MutexImpl`, `WaitGroupImpl`, and `EventImpl` for the client's own `isSet` of the group's event). The
walks use only the contracts' rules (`Ops.lean`), so the results hold for every implementation.
`run_spec` and `run_safe` are stated once: the result is 2 under every schedule, and no schedule gives an
error (no data race, no deadlock, no failed assertion on `isDone` or `isSet`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Threadsync.WG (Layout st)
open Threadsync.WG.ThreadWaitGroupCode (taskFn tally0 bs0 bs0_facts)

namespace Zig.GroupRounds

namespace GroupTwiceCode

section Forms

variable {Tgt σ E μT : Type}

/-- `main` after its second spawn: the second wait, the joins, the counter. -/
def tailOf [Enc μT] (wait : Ptr → ConcM Tgt Unit) (nOf : μT → BitVec 32)
    (ret : Except ErrName (BitVec 32) → E) (p : Ptr) (t u : ThreadId) : CM Tgt σ E := do
  let _ ← callC (wait p)
  let _ ← joinC t
  let _ ← joinC u
  let x ← Zig.load μT 8 p
  pure (ret (.ok (nOf x)))

/-- `main`: the two rounds, with the reset of the group between them. The match on the exit of the
second spawn's block is `k`. -/
def mainOf [Enc μT] (sw : Ptr → Tgt) (zT : μT) (startMany : Ptr → BitVec 64 → ConcM Tgt Unit)
    (wait reset : Ptr → ConcM Tgt Unit) (isDone isSet : Ptr → ConcM Tgt Bool)
    (asrt : Bool → Result Unit) (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E)
    (k : Ptr → ThreadId → E → CM Tgt σ E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
    (init : Ptr → σ) (bOf : σ → Ptr) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := μT) 8 (bOf s) zT
      let _ ← callC (startMany (bOf s) (1 : BitVec 64))
      let r ← spawnC (sw (bOf s))
      match r with
      | .error _ => do
        let n ← callRC (unwrapErr r)
        pure (ret (.error n))
      | .ok t => do
        let _ ← callC (wait (bOf s))
        let _ ← callC (reset (bOf s))
        let b ← callC (isDone (bOf s))
        let _ ← callRC (asrt b)
        let q ← callMC (ptrProject (bOf s) (·.add 8))
        let b ← callC (isSet q)
        let _ ← callRC (asrt (!b))
        let _ ← callC (startMany (bOf s) (1 : BitVec 64))
        let e ← (do
          let r ← spawnC (sw (bOf s))
          if isNonErr r then do
            let u ← callRC (unwrapPayload r)
            pure (br u)
          else do
            let _ ← callRC (unwrapErr r)
            let n ← callRC (unwrapErr r)
            let _ ← joinC t
            pure (ret (.error n)))
        k (bOf s) t e) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end Forms

end GroupTwiceCode

/-- `twice` in a program's generated code (module doc). -/
structure GroupTwiceCode (Tgt : Type) where
  /-- The sync objects the code calls, and the event in the group (`isSet`). -/
  M : MutexImpl Tgt
  Wg : WaitGroupImpl Tgt
  Ev : EventImpl Tgt
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  asrt : Bool → Result Unit
  asrt_true : asrt true = pure () := by rfl
  /-- The `Tally`: its start value, which `main` stores (its bytes are `tally0`), its counter, and
  its decoding. -/
  μT : Type
  [encT : Enc μT]
  zT : μT
  zT_bytes : Enc.encode zT = tally0
  nOf : μT → BitVec 32
  size_eq : Enc.size μT = 24
  decode : Threadsync.WG.Decodes μT nOf
  /-- The tasks' spawn target and its reader. -/
  sw : Ptr → Tgt
  taskOf : Tgt → Option Ptr
  hsw : ∀ p, taskOf (sw p) = some p := by intros; rfl
  /-- The task, with its locals and exits. -/
  FT : UnitFrame Tgt
  task : Ptr → ConcM Tgt Unit
  task_eq : ∀ p, task p = taskFn (σ := FT.σ) M.lock M.unlock Wg.finish FT.ret FT.fin p
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, taskOf tgt = some p → dispatch tgt = (fun _ => ()) <$> task p
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∃ (σ E : Type) (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E)
      (k : Ptr → ThreadId → E → CM Tgt σ E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
      (init : Ptr → σ) (bOf : σ → Ptr),
    main = GroupTwiceCode.mainOf (σ := σ) sw zT Wg.startMany Wg.wait Wg.reset Wg.isDone Ev.isSet asrt ret
        br k fin init bOf ∧
      (∀ p t u, k p t (br u) = GroupTwiceCode.tailOf Wg.wait nOf ret p t u) ∧
      (∀ v, fin (ret v) = pure v) ∧ ∀ p, bOf (init p) = p

namespace GroupTwiceCode

attribute [instance] GroupTwiceCode.encT

variable {Tgt : Type} (K : GroupTwiceCode Tgt)

/-- The `Tally`'s layout of the instance: its mutex's contended value. -/
abbrev lo : Layout := ⟨K.M.c, K.c_ok⟩

/-- The `Tally`'s site after `n` globals, with the environments of the instance's sync objects. -/
abbrev site (n : Nat) : StructSite := ⟨n, K.M.env ⟨⟩ ⋆ K.Wg.env⟩

section Walks

variable [StructSite]

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto K.lo K.taskOf

variable (hM : K.P.Gives (K.M.env ⟨⟩)) (hWg : K.P.Gives K.Wg.env)

/-! ## The tasks -/

include hM hWg

set_option maxHeartbeats 800000 in
/-- **A task** (thread 1 or 2, `lk`, plain part `rp`): `lock`, the counter's load, `+ 1` and store
(the holder's steps, `FLock.Fits.wp_hold`, at `hl` and `un`), `unlock`, and the group's `finish`. -/
theorem task_wp {u : ThreadId} (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (_hu : u = 1 ∨ u = 2) (hi : K.P.inv (upd G u (gO rp { ph := .lk })) m) (hc : m.current = u) :
    K.P.WP u (K.task sPtr) (fun _ G' m' _ => m'.current = u ∧
      ∃ c, K.P.inv (upd G' u (gX rp { ph := .fin, fc := c })) m') G m d := by
  rw [K.task_eq, taskFn]
  fsym [WP.liftMem_pure (projI (Lo := K.lo) (taskOf := K.taskOf) _ _) rfl,
    wp_lockT (Lo := K.lo) (taskOf := K.taskOf) K.M rfl rfl ⟨⟩ hM hp,
    wp_unlockT (Lo := K.lo) (taskOf := K.taskOf) K.M rfl rfl ⟨⟩ hM hp,
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_hold (g' := fun r => gH rp r { ph := .hl }),
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_hold (g' := fun r => gH rp r { ph := .un }),
    U_hold (Lo := K.lo), cnt1_le, cnt2_le, cnt_un_l, cnt_un_r, cnt_hl, Nat.zero_add, Nat.add_zero,
    wp_finish (Lo := K.lo) (taskOf := K.taskOf) K.Wg hWg hp, K.FT.fin_ret]

/-- **The spawn targets**: a target the protocol admits is a task's on the `Tally` (thread 1 or 2,
`task12`), so `dispatch` runs the task, then its end (`qkid_fin`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : K.P.init tgt g) (u : ThreadId) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : K.P.inv G m) :
    K.P.WP u (K.dispatch tgt) (K.P.QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu12 : u = 1 ∨ u = 2 := task12 hi (by rw [hgu]; rfl)
  rw [K.dispatch_eq tgt _ hp]
  have hi1 : K.P.inv (upd G u (gO rp { ph := .lk })) { m with current := u } := by
    rw [show gO rp { ph := .lk } = G u from hgu.symm, upd_same]
    exact fitsL.inv_cur u hi (by rw [hgu]; nofun)
  refine WP.map (WP.mono ?_ (K.task_wp hM hWg G _ d (Res.plain_of hpP) hu12 hi1 rfl))
  rintro _ G' m' _ ⟨-, c, hi'⟩
  exact qkid_fin hu ⟨rfl, rfl, rfl, FAssn.Unshared.plain rp hpP⟩ hi'

/-! ## `main` -/

omit hM

set_option maxHeartbeats 1600000 in
/-- **`main`**, from the start memory `m₀` of globals that fit and give the site's environment. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = StructSite.b)
    (hEv : (Mem.ofGlobals σ₀ gs).Knows StructSite.env) {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs)
    (d : Nat) : K.P.WP 0 K.main QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rG, hrG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hEv hm₀
  rw [hgs] at hb
  clear hm₀ hEv
  have hzT : (Enc.encode K.zT).size = 24 := by rw [K.zT_bytes]; decide +kernel
  obtain ⟨hs, hG, hE, hM, hN⟩ := bs0_facts
  obtain ⟨σ, E, ret, br, k, fin, init, bOf, he, hk, hfin, hbo⟩ := K.main_eq
  rw [he, mainOf]
  fsym [inv_of_box (Lo := K.lo) (taskOf := K.taskOf) (hEv := hrG) (hs := hs) (hG := hG) (hE := hE)
      (hM := hM) (hN := hN),
    inv_spawn1 (Lo := K.lo) (taskOf := K.taskOf), inv_spawn2 (Lo := K.lo) (taskOf := K.taskOf),
    WP.liftMem_pure (projI (Lo := K.lo) (taskOf := K.taskOf) _ _) rfl,
    wp_startMany (Lo := K.lo) (taskOf := K.taskOf) K.Wg hWg (.inl ⟨rfl, rfl⟩),
    wp_startMany (Lo := K.lo) (taskOf := K.taskOf) K.Wg hWg (.inr ⟨rfl, rfl⟩),
    wp_wait1 (Lo := K.lo) (taskOf := K.taskOf) K.Wg hWg,
    wp_wait2 (Lo := K.lo) (taskOf := K.taskOf) K.Wg hWg,
    wp_reset (Lo := K.lo) (taskOf := K.taskOf) K.Wg,
    wp_isDone (Lo := K.lo) (taskOf := K.taskOf) K.Wg,
    wp_isSet (Lo := K.lo) (taskOf := K.taskOf) K.Ev rfl, K.asrt_true,
    wp_join1 (Lo := K.lo) (taskOf := K.taskOf),
    wp_join2 (Lo := K.lo) (taskOf := K.taskOf) K.size_eq K.decode,
    End.wp_load (Lo := K.lo) (taskOf := K.taskOf) (nOf := K.nOf) K.size_eq,
    End.blk (nOf := K.nOf), End.races (nOf := K.nOf), End.joined (nOf := K.nOf),
    StructLo.BlkOk.freeable_races (S := st) (b := StructSite.b) (hb := rfl), allConsumed_of_threads,
    K.hsw, K.zT_bytes, hb, hk, tailOf, hfin, hbo]

end Walks

/-! ## The results, for every instance

From the start memory of any globals `gs` that fit and give the sync objects' environments (`hEv`):
their protocol is at the block after them (`site`). -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat} {o : Nat → Nat}
  {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hEv : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩ ⋆ K.Wg.env))

include henv hfit hEv

/-- **`twice` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 2 := by
  letI := K.site gs.length
  obtain ⟨_, _, hv, -⟩ := K.P.run_sound env (Proto.of_available henv) K.dispatch G0
    (K.dispatch_wp gives.left gives.right) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (K.main_wp gives.right hfit rfl hEv rfl) h
  exact hv

/-- **No run of `twice` gives an error**: no data race, no deadlock at a futex, no failed assertion, no
panic, under every schedule. -/
theorem run_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  letI := K.site gs.length
  K.P.run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (K.dispatch_wp gives.left gives.right) (fun _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (K.main_wp gives.right hfit rfl hEv rfl) he

end Results

end GroupTwiceCode

end Zig.GroupRounds
