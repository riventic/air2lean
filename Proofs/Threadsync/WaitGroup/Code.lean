import Proofs.Threadsync.WaitGroup.Group
import Proofs.Threadsync.WaitGroup.Join
import ZigLean.Sep.Std.ThreadGroup
import ZigLean.Sep.Fsym.AutoWP

/-!
# `threadsync.waitGroup`, once for every translation and every implementation

`waitGroup` of `examples/threadsync` as a code structure (`ThreadWaitGroupCode`), as
`ThreadHandoffCode` (`Proofs/Shared/Handoff/ThreadCode.lean`) is for its hand-off: the program's generated
functions with their unfolding equations over a normal form (`taskFn`, `mainOf`), and the sync
objects the code calls as contracts (`MutexImpl`, `WaitGroupImpl`). The walks (`task_wp`,
`main_wp`) and the results (`run_spec`, `run_safe`) are stated once, for every instance: they use
only the contracts' rules and the protocol's steps (`Proofs/Threadsync/WaitGroup/`), and never
unfold an implementation. An instance supplies a translation's names (its spawn target, locals,
exits, the `Tally` value its `main` stores, whose bytes are `tally0`, and the `Tally`'s decoding,
`Decodes`) and the code equations; it proves nothing about the protocol. The program's
`Thread.WaitGroup` is an instance of the contract by `ThreadGroupCode.impl`
(`ZigLean/Sep/Std/ThreadGroup.lean`).

The `Tally`: the group's state at 0, its event at 8, the mutex at 16 (contended value the
mutex's: Linux `FutexImpl` 3, macOS `os_unfair_lock` 1), the counter at 20. The calls pass no
`Io` (the contracts' `Io` argument is `⟨⟩`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Threadsync.WG

namespace ThreadWaitGroupCode

/-- The `Tally`'s bytes after `main`'s store: the group's state, the event, the mutex and the
counter are 0 (the padding after the event is undefined). -/
def tally0 : Array Byte :=
  Enc.fields 24 [(0, Enc.encode (0 : BitVec 64)), (8, Enc.encode (0 : BitVec 32)),
    (16, Enc.encode (0 : BitVec 32)), (20, Enc.encode (0 : BitVec 32))]

/-- The `Tally`'s block after `main`'s store. -/
abbrev bs0 : Array Byte := writeBytes (Array.replicate 24 Byte.undef) 0 tally0

/-- `bs0` field by field, as `inv_of_box` reads it (the kernel computes `Enc.fields`). -/
theorem bs0_facts : bs0.size = 24 ∧ bs0.extract 0 8 = Enc.encode (0 : BitVec 64) ∧
    bs0.extract 8 12 = Enc.encode (0 : BitVec 32) ∧
    bs0.extract 16 20 = Enc.encode (0 : BitVec 32) ∧
    bs0.extract 20 24 = Enc.encode (0 : BitVec 32) := by
  decide +kernel

variable {Tgt σ E μT : Type}

/-- A task in normal form: under the mutex (`lock`, `unlock` at `p + 16`) the counter (at
`p + 20`) `+= 1`, then the group's `finish`. -/
def taskFn [Inhabited σ] (lock unlock : Ptr → Io → ConcM Tgt Unit)
    (finish : Ptr → ConcM Tgt Unit) (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pm ← callMC (ptrProject p (·.add 16))
      let _ ← callC (lock pm ⟨⟩)
      let pn ← callMC (ptrProject p (·.add 20))
      let n ← Zig.load (BitVec 32) 4 pn
      let n' ← Zig.add false n (1 : BitVec 32)
      Zig.store (α := BitVec 32) 4 pn n'
      let pm' ← callMC (ptrProject p (·.add 16))
      let _ ← callC (unlock pm' ⟨⟩)
      let _ ← callC (finish p)
      pure ret) : CM Tgt σ E) default
  fin e

/-- `main` in normal form: the `Tally` (a stack block; the locals `init` hold its pointer, `bOf`)
and the store of its start value `zT`, `startMany(2)`, the spawns of the two tasks (`sw`; a
failure is the result, after the join of a spawned task), the group's wait, the load of the whole
`Tally`, whose counter (`nOf`) is the result, the joins; the free of the `Tally`, and `fin`, the
match on the function's exit. -/
def mainOf [Enc μT] (sw : Ptr → Tgt) (zT : μT) (startMany : Ptr → BitVec 64 → ConcM Tgt Unit)
    (wait : Ptr → ConcM Tgt Unit) (nOf : μT → BitVec 32) (ret : Except ErrName (BitVec 32) → E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := μT) 8 (bOf s) zT
      let _ ← callC (startMany (bOf s) (2 : BitVec 64))
      let t1 ← spawnC (sw (bOf s))
      match t1 with
      | .error _ => do
        let n ← callRC (unwrapErr t1)
        pure (ret (.error n))
      | .ok tid1 => do
        let t2 ← spawnC (sw (bOf s))
        match t2 with
        | .error _ => do
          let n ← callRC (unwrapErr t2)
          let _ ← joinC tid1
          pure (ret (.error n))
        | .ok tid2 => do
          let _ ← callC (wait (bOf s))
          let x ← Zig.load μT 8 (bOf s)
          let _ ← joinC tid1
          let _ ← joinC tid2
          pure (ret (.ok (nOf x)))) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end ThreadWaitGroupCode

/-- `threadsync.waitGroup`'s code in a program's generated code (module doc). -/
structure ThreadWaitGroupCode (Tgt : Type) where
  /-- The sync objects the code calls. -/
  M : MutexImpl Tgt
  Wg : WaitGroupImpl Tgt
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  /-- The `Tally`: its start value, which `main` stores (its bytes are `tally0`), its counter, and
  its decoding. -/
  μT : Type
  [encT : Enc μT]
  zT : μT
  zT_bytes : Enc.encode zT = ThreadWaitGroupCode.tally0
  nOf : μT → BitVec 32
  size_eq : Enc.size μT = 24
  decode : Decodes μT nOf
  /-- The tasks' spawn target and its reader. -/
  sw : Ptr → Tgt
  taskOf : Tgt → Option Ptr
  hsw : ∀ p, taskOf (sw p) = some p := by intros; rfl
  /-- The task, with its locals and exits. -/
  FT : UnitFrame Tgt
  task : Ptr → ConcM Tgt Unit
  task_eq : ∀ p, task p =
    ThreadWaitGroupCode.taskFn (σ := FT.σ) M.lock M.unlock Wg.finish FT.ret FT.fin p
  /-- The spawn targets: the tasks' target runs the task. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, taskOf tgt = some p → dispatch tgt = (fun _ => ()) <$> task p
  /-- `main`: its locals (with the `Tally`'s pointer) and exits. -/
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : main = ThreadWaitGroupCode.mainOf sw zT Wg.startMany Wg.wait nOf ret fin init bOf

namespace ThreadWaitGroupCode

attribute [instance] ThreadWaitGroupCode.encT

variable {Tgt : Type} (K : ThreadWaitGroupCode Tgt)

/-- The `Tally`'s layout of the instance: its mutex's contended value. -/
abbrev lo : Layout := ⟨K.M.c, K.c_ok⟩

/-- The `Tally`'s site after `n` globals, with the environments of the instance's sync objects. -/
abbrev site (n : Nat) : StructSite := ⟨n, K.M.env ⟨⟩ ⋆ K.Wg.env⟩

/-! The walks are at any site whose protocol gives the sync objects' environments (`hM`, `hWg`). -/

variable [StructSite]

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto K.lo K.taskOf

/-! ## The tasks -/

/-- **The group's `finish`** at `un` (`wp_finish`): the task's end (`fin`, the task's part `rp`
without shares). -/
theorem finish_wp (hWg : K.P.Gives K.Wg.env) {t : ThreadId} (G : ThreadId → Gh) (m : Mem) (d : Nat)
    {rp : Res} (hpP : rp.Plain) (hrp : ∀ l, rp.shared l = none)
    (hi : K.P.inv (upd G t (gO rp { ph := .un })) m) :
    K.P.WP t (K.Wg.finish sPtr) (fun _ G' m' _ => m'.current = t ∧
      ∃ g, K.P.fin g ∧ K.P.inv (upd G' t g) m') G m d := by
  refine WP.mono ?_ (wp_finish K.Wg hWg hpP hi)
  rintro _ G' m' d' ⟨-, hc, c, b, h⟩
  exact ⟨hc, _, ⟨rfl, rfl, rfl, hrp⟩, h⟩

set_option maxHeartbeats 800000 in
/-- **A task** (thread 1 or 2, `lk`, plain part `rp`): `lock`, the counter's load, `+ 1` and
store (the holder's steps, `FLock.Fits.wp_hold`, at `hl` and `un`), `unlock`, and the group's
`finish` (`finish_wp`); it ends `gone` at `fin`. -/
theorem task_wp (hM : K.P.Gives (K.M.env ⟨⟩)) (hWg : K.P.Gives K.Wg.env) {u : ThreadId}
    (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hrp : ∀ l, rp.shared l = none) (_hu : u = 1 ∨ u = 2)
    (hi : K.P.inv (upd G u (gO rp { ph := .lk })) m) (hc : m.current = u) :
    K.P.WP u (K.task sPtr) (fun _ G' m' _ => m'.current = u ∧
      ∃ g, K.P.fin g ∧ K.P.inv (upd G' u g) m') G m d := by
  rw [K.task_eq, taskFn]
  fsym [WP.liftMem_pure (projI (Lo := K.lo) (taskOf := K.taskOf) _ _) rfl,
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_tick_plain,
    wp_lockT (Lo := K.lo) (taskOf := K.taskOf) K.M rfl rfl ⟨⟩ hM hp,
    wp_unlockT (Lo := K.lo) (taskOf := K.taskOf) K.M rfl rfl ⟨⟩ hM hp,
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_hold (g' := fun r => gH rp r { ph := .hl }),
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_hold (g' := fun r => gH rp r { ph := .un }),
    U_hold (Lo := K.lo), cnt1_le, cnt2_le, cnt_un_l, cnt_un_r, cnt_hl, Nat.zero_add,
    Nat.add_zero, K.finish_wp hWg (hpP := hp), K.FT.fin_ret]

/-- **The spawn targets**: a target the protocol admits is a task's on the `Tally` (thread 1 or
2, `task12`), so `dispatch` runs the task, then its end (`qkid_fin`). -/
theorem dispatch_wp (hM : K.P.Gives (K.M.env ⟨⟩)) (hWg : K.P.Gives K.Wg.env)
    (tgt : Tgt) (g : Gh) (hg : K.P.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : K.P.inv G m) :
    K.P.WP u (K.dispatch tgt) (K.P.QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu12 : u = 1 ∨ u = 2 := task12 hu hi (by rw [hgu]; rfl)
  rw [K.dispatch_eq tgt _ hp]
  have hi1 : K.P.inv (upd G u (gO rp { ph := .lk })) { m with current := u } := by
    rw [show gO rp { ph := .lk } = G u from hgu.symm, upd_same]
    exact fitsL.inv_cur u hi (by rw [hgu]; nofun)
  refine WP.map (WP.mono ?_ (K.task_wp hM hWg G _ d (Res.plain_of hpP) (FAssn.Unshared.plain rp hpP)
    hu12 hi1 rfl))
  rintro _ G' m' _ ⟨-, g', hfin, hi'⟩
  exact qkid_fin hu hfin hi'

/-! ## `main` -/

/-- **`main`**, from the start memory `m₀` of globals that fit and give the site's environment: the
`Tally` (the block after the globals, a stack block in the plain mode, which `main` keeps) and its
store; the protocol's start with `main`'s part (`inv_of_box`); `startMany(2)`; the two spawns; the
group's wait; the read of the whole `Tally` (its counter is 2); the joins and the free of the
`Tally`. -/
theorem main_wp (hWg : K.P.Gives K.Wg.env) {σ₀ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
    (hgs : gs.length = StructSite.b) (hEv : (Mem.ofGlobals σ₀ gs).Knows StructSite.env) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (d : Nat) :
    K.P.WP 0 K.main QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rG, hrG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hEv hm₀
  rw [hgs] at hb
  clear hm₀ hEv
  have hzT : (Enc.encode K.zT).size = 24 := by rw [K.zT_bytes]; decide +kernel
  obtain ⟨hs, hG, hE, hM, hN⟩ := bs0_facts
  rw [K.main_eq, mainOf]
  fsym [inv_of_box (Lo := K.lo) (taskOf := K.taskOf) (hEv := hrG) (hs := hs) (hG := hG) (hE := hE)
      (hM := hM) (hN := hN),
    inv_spawn1 (Lo := K.lo) (taskOf := K.taskOf), inv_spawn2 (Lo := K.lo) (taskOf := K.taskOf),
    WP.liftMem_pure (projI (Lo := K.lo) (taskOf := K.taskOf) _ _) rfl,
    wp_startMany (Lo := K.lo) (taskOf := K.taskOf) K.Wg hWg,
    wp_wait (Lo := K.lo) (taskOf := K.taskOf) K.Wg hWg,
    wp_read (Lo := K.lo) (taskOf := K.taskOf) K.size_eq K.decode,
    wp_join1 (Lo := K.lo) (taskOf := K.taskOf), wp_join2 (Lo := K.lo) (taskOf := K.taskOf),
    StructLo.BlkOk.freeable_races (S := st) (b := StructSite.b) (hb := rfl), joinedAll_of_threads,
    K.hsw, K.b_init, K.zT_bytes, K.fin_ret, hb]

/-! ## The results, for every instance

From the start memory of any globals `gs` that fit and give the sync objects' environments
(`hEv`): their protocol is at the block after them (`site`). -/

section Results

omit [StructSite]

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hEv : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩ ⋆ K.Wg.env))

include henv hfit hEv

/-- **`waitGroup` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 2 := by
  letI := K.site gs.length
  obtain ⟨_, _, hv, -⟩ := K.P.run_sound env (Proto.of_available henv) K.dispatch G0
    (K.dispatch_wp gives.left gives.right) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (K.main_wp gives.right hfit rfl hEv rfl) h
  exact hv

/-- **No run of `waitGroup` gives an error**: no data race on the `Tally` (its whole read
included), no deadlock at a futex, no panic, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  letI := K.site gs.length
  K.P.run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (K.dispatch_wp gives.left gives.right) (fun _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (K.main_wp gives.right hfit rfl hEv rfl)

end Results

end ThreadWaitGroupCode

end Threadsync.WG
