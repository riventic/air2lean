import Proofs.Threadsync.WaitGroup.Task
import Proofs.Threadsync.WaitGroup.Join
import ZigLean.Sep.Full.ThreadMutex
import ZigLean.Sep.Full.AutoWP

/-!
# `threadsync.waitGroup`, once for every translation and every implementation

`waitGroup` of `examples/threadsync` as a code structure (`ThreadWaitGroupCode`), as
`ThreadHandoffCode` (`Proofs/Handoff/ThreadCode.lean`) is for its hand-off: the program's generated
functions with their unfolding equations over a normal form (`startManyOf`, `finishOf`, `waitOf`,
`taskFn`, `mainOf`), and the sync objects the code calls as contracts (`MutexImpl`, `EventImpl`).
The walks (`task_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are stated once, for
every instance: they use only the contracts' rules, the protocol's steps
(`Proofs/Threadsync/WaitGroup/`) and `debug.assert` at `true` (`ThreadFutexCode.wp_dassert`), and
never unfold an implementation. An instance supplies a translation's names (its spawn target,
locals, exits, the `Tally` value its `main` stores, whose bytes are `tally0`, and the `Tally`'s
decoding, `Decodes`) and the code equations; it proves nothing about the protocol.

The `Tally`: the group's state at 0, its event at 8, the mutex at 16 (contended value the
mutex's: Linux `FutexImpl` 3, macOS `os_unfair_lock` 1), the counter at 20. The calls pass no
`Io` (the contracts' `Io` argument is `⟨⟩`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn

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

/-- `WaitGroup.startMany(p, n)` in normal form: the group's state `+= 2n` (relaxed) and std's
assertion `prev / one_pending < maxInt(usize) / one_pending`: the pending count before the add
stays below `2^63 - 1`. `fin` is the generated match on the function's exit. -/
def startManyOf [Inhabited σ] (dassert : Bool → Result Unit) (ret : E) (fin : E → ConcM Tgt Unit)
    (p : Ptr) (n : BitVec 64) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let k ← Zig.mul false (2 : BitVec 64) n
      let v ← atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.relaxed 8 p k
      let h ← Zig.divTrunc false v (2 : BitVec 64)
      let _ ← callRC (dassert (Zig.lt false h (9223372036854775807 : BitVec 64)))
      pure ret) : CM Tgt σ E) default
  fin e

/-- `WaitGroup.finish(p)` in normal form: the group's state `-= 2` (acq-rel), the assertion that a
task was pending; at 3 (the last task, `main` waits) the event's `set` (at `p + 8`). -/
def finishOf [Inhabited σ] (dassert : Bool → Result Unit) (set : Ptr → Io → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let v ← atomicRmwC Zig.RmwOp.sub false Zig.AtomicOrder.acqRel 8 p (2 : BitVec 64)
      let h ← Zig.divTrunc false v (2 : BitVec 64)
      let _ ← callRC (dassert (Zig.gt false h (0 : BitVec 64)))
      if v == (3 : BitVec 64) then do
        let pe ← callMC (ptrProject p (·.add 8))
        let _ ← callC (set pe ⟨⟩)
        pure ret
      else pure ret) : CM Tgt σ E) default
  fin e

/-- `WaitGroup.wait(p)` in normal form: the group's state `+= 1` (acquire), the assertion that no
other thread waits; with a task pending the event's wait (`ewait`, at `p + 8`). -/
def waitOf [Inhabited σ] (dassert : Bool → Result Unit) (ewait : Ptr → Io → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let v ← atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.acquire 8 p (1 : BitVec 64)
      let _ ← callRC (dassert ((v &&& (1 : BitVec 64)) == (0 : BitVec 64)))
      let h ← Zig.divTrunc false v (2 : BitVec 64)
      if Zig.gt false h (0 : BitVec 64) then do
        let pe ← callMC (ptrProject p (·.add 8))
        let _ ← callC (ewait pe ⟨⟩)
        pure ret
      else pure ret) : CM Tgt σ E) default
  fin e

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
  /-- The sync objects the code calls, and the program's `debug.assert` (`F.dassert`). -/
  M : MutexImpl Tgt
  Ev : EventImpl Tgt
  F : ThreadFutexCode Tgt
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
  /-- `WaitGroup.startMany`, `finish` and `wait`, and the task: each with its locals and exits. -/
  FS : UnitFrame Tgt
  startMany : Ptr → BitVec 64 → ConcM Tgt Unit
  startMany_eq : ∀ p n, startMany p n =
    ThreadWaitGroupCode.startManyOf (σ := FS.σ) F.dassert FS.ret FS.fin p n
  FF : UnitFrame Tgt
  finish : Ptr → ConcM Tgt Unit
  finish_eq : ∀ p, finish p =
    ThreadWaitGroupCode.finishOf (σ := FF.σ) F.dassert Ev.set FF.ret FF.fin p
  FW : UnitFrame Tgt
  wait : Ptr → ConcM Tgt Unit
  wait_eq : ∀ p, wait p =
    ThreadWaitGroupCode.waitOf (σ := FW.σ) F.dassert Ev.wait FW.ret FW.fin p
  FT : UnitFrame Tgt
  task : Ptr → ConcM Tgt Unit
  task_eq : ∀ p, task p =
    ThreadWaitGroupCode.taskFn (σ := FT.σ) M.lock M.unlock finish FT.ret FT.fin p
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
  main_eq : main = ThreadWaitGroupCode.mainOf sw zT startMany wait nOf ret fin init bOf

namespace ThreadWaitGroupCode

attribute [instance] ThreadWaitGroupCode.encT

-- Unification must not unfold `WP` into the program (as in `Proofs/Sync/RwLock.lean`).
attribute [local irreducible] Proto.WP

variable {Tgt : Type} (K : ThreadWaitGroupCode Tgt)

/-- The `Tally`'s layout of the instance: its mutex's contended value. -/
abbrev lo : Layout := ⟨K.M.c, K.c_ok⟩

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto K.lo K.taskOf

/-! ## The tasks -/

/-- **`finish`** at `un`: the group's `sub(2)`, at 3 the event's `set`; the task's end (`fin`,
the task's part `rp` without shares). -/
theorem finish_wp {t : ThreadId} (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res}
    (hpP : rp.Plain) (hrp : ∀ l, rp.shared l = none)
    (hi : K.P.inv (upd G t (gO rp { ph := .un })) m) (hc : m.current = t) :
    K.P.WP t (K.finish bPtr) (fun _ G' m' _ => m'.current = t ∧
      ∃ g, K.P.fin g ∧ K.P.inv (upd G' t g) m') G m d := by
  rw [K.finish_eq, finishOf]
  fsym [WP.liftMem_pure (projI (Lo := K.lo) (taskOf := K.taskOf) _ _) rfl,
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_tick_plain,
    wp_finRmw (Lo := K.lo) (taskOf := K.taskOf), K.F.wp_dassert,
    wp_setT (Lo := K.lo) (taskOf := K.taskOf) K.Ev rfl ⟨⟩ hpP, K.FF.fin_ret]
  all_goals exact hrp _

set_option maxHeartbeats 800000 in
/-- **A task** (thread 1 or 2, `lk`, plain part `rp`): `lock`, the counter's load, `+ 1` and
store (the holder's steps, `FLock.Fits.wp_hold`, at `hl` and `un`), `unlock`, and the group's
`finish` (`finish_wp`); it ends `gone` at `fin`. -/
theorem task_wp {u : ThreadId} (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hrp : ∀ l, rp.shared l = none) (_hu : u = 1 ∨ u = 2)
    (hi : K.P.inv (upd G u (gO rp { ph := .lk })) m) (hc : m.current = u) :
    K.P.WP u (K.task bPtr) (fun _ G' m' _ => m'.current = u ∧
      ∃ g, K.P.fin g ∧ K.P.inv (upd G' u g) m') G m d := by
  rw [K.task_eq, taskFn]
  fsym [WP.liftMem_pure (projI (Lo := K.lo) (taskOf := K.taskOf) _ _) rfl,
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_tick_plain,
    wp_lockT (Lo := K.lo) (taskOf := K.taskOf) K.M rfl rfl ⟨⟩ hp,
    wp_unlockT (Lo := K.lo) (taskOf := K.taskOf) K.M rfl rfl ⟨⟩,
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_hold (g' := fun r => gH rp r { ph := .hl }),
    (fitsL (Lo := K.lo) (taskOf := K.taskOf)).wp_hold (g' := fun r => gH rp r { ph := .un }),
    U_hold (Lo := K.lo), cnt1_le, cnt2_le, cnt_un_l, cnt_un_r, cnt_hl, Nat.zero_add,
    Nat.add_zero, K.finish_wp (hpP := hp), K.FT.fin_ret]

/-- **The spawn targets**: a target the protocol admits is a task's on the `Tally` (thread 1 or
2, `task12`), so `dispatch` runs the task, then its end (`qkid_fin`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : K.P.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : K.P.inv G m) :
    K.P.WP u (K.dispatch tgt) (K.P.QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu12 : u = 1 ∨ u = 2 := task12 hu hi (by rw [hgu]; rfl)
  rw [K.dispatch_eq tgt _ hp]
  have hi1 : K.P.inv (upd G u (gO rp { ph := .lk })) { m with current := u } := by
    rw [show gO rp { ph := .lk } = G u from hgu.symm, upd_same]
    exact fitsL.inv_cur u hi (by rw [hgu]; nofun)
  refine WP.map (WP.mono ?_ (K.task_wp G _ d (Res.plain_of hpP) (FAssn.Unshared.plain rp hpP)
    hu12 hi1 rfl))
  rintro _ G' m' _ ⟨-, g', hfin, hi'⟩
  exact qkid_fin hu hfin hi'

/-! ## `main` -/

/-- **`main`'s `startMany(2)`** at `pre`: to `sm`. -/
theorem wp_startMany {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hi : K.P.inv (upd G 0 (gO rM { ph := .pre })) m) :
    K.P.WP 0 (K.startMany bPtr 2) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      K.P.inv (upd G' 0 (gO rM { ph := .sm })) m') G m d := by
  rw [K.startMany_eq, startManyOf]
  fsym [wp_smRmw (Lo := K.lo) (taskOf := K.taskOf), K.F.wp_dassert, K.FS.fin_ret]

set_option maxHeartbeats 800000 in
/-- **`main`'s wait** at `run`: the group's `add(1)`; with a task pending the event's wait; to
`rd`. -/
theorem wp_wgWait {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} (hpl : rM.Plain)
    (hi : K.P.inv (upd G 0 (gO rM { ph := .run })) m) :
    K.P.WP 0 (K.wait bPtr) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ w, K.P.inv (upd G' 0 (gO rM { ph := .rd, wk := w })) m') G m d := by
  rw [K.wait_eq, waitOf]
  fsym [wp_waRmw (Lo := K.lo) (taskOf := K.taskOf), K.F.wp_dassert,
    WP.liftMem_pure (projI (Lo := K.lo) (taskOf := K.taskOf) _ _) rfl,
    wp_ewait (Lo := K.lo) (taskOf := K.taskOf) K.Ev rfl ⟨⟩ hpl, K.FW.fin_ret]

/-- **`main`**, from the start memory `m₀` of a translation with no globals: the `Tally` (block 0,
a stack block in the plain mode, which `main` keeps) and its store; the protocol's start with
`main`'s part (`inv_of_box`); `startMany(2)`; the two spawns; the group's wait; the read of the
whole `Tally` (its counter is 2); the joins and the free of the `Tally`. -/
theorem main_wp {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (d : Nat) :
    K.P.WP 0 K.main QM G0 { m₀ with current := 0 } d := by
  obtain ⟨ho, hpl, hth, hat, hq, hb⟩ := FOwned.start0_facts hm₀
  clear hm₀
  have hzT : (Enc.encode K.zT).size = 24 := by rw [K.zT_bytes]; decide +kernel
  obtain ⟨hs, hG, hE, hM, hN⟩ := bs0_facts
  rw [K.main_eq, mainOf]
  fsym [inv_of_box (Lo := K.lo) (taskOf := K.taskOf) (hs := hs) (hG := hG) (hE := hE) (hM := hM)
      (hN := hN),
    inv_spawn1 (Lo := K.lo) (taskOf := K.taskOf), inv_spawn2 (Lo := K.lo) (taskOf := K.taskOf),
    WP.liftMem_pure (projI (Lo := K.lo) (taskOf := K.taskOf) _ _) rfl, K.wp_startMany,
    K.wp_wgWait, wp_read (Lo := K.lo) (taskOf := K.taskOf) K.size_eq K.decode,
    wp_join1 (Lo := K.lo) (taskOf := K.taskOf), wp_join2 (Lo := K.lo) (taskOf := K.taskOf),
    Mem.Freeable.intro, joinedAll_of_threads, K.hsw, K.b_init, K.zT_bytes, K.fin_ret, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat}

include henv

/-- **`waitGroup` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 2 := by
  obtain ⟨_, _, hv, -⟩ := K.P.run_sound env (Proto.of_available henv) K.dispatch G0
    K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.main_wp rfl) h
  exact hv

/-- **No run of `waitGroup` gives an error**: no data race on the `Tally` (its whole read
included), no deadlock at a futex, no panic, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  K.P.run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.main_wp rfl)

end Results

end ThreadWaitGroupCode

end Threadsync.WG
