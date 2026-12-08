import Proofs.Client.Code
import Proofs.RwRead.Ops
import Proofs.RwRead.Start
import Proofs.RwRead.Threads
import Proofs.RwRead.Stop
import ZigLean.Sep.Full.AutoWP

/-!
# `rwLockRead` and `rwLockSnapshotPair`, once for every translation and every lock

The two programs of `examples/sync` around an `Io.RwLock` as a code structure (`IoRwReadCode`),
as the hand-off's `IoHandoffCode` (`Proofs/Handoff/IoCode.lean`): the programs' generated
functions with their unfolding equations over a normal form (the writer as a `CountWorker`,
`readShared` as `readOf`, the two `main`s as `readMainOf` and `pairMainOf`), their locals and exits
and the generated matches on them as fields, and the reader/writer lock the code calls as its
contract (`RwLockImpl`). The walks (`writer_spec`, `readShared_spec`, `dispatch_wp`, `read_main`,
`pair_main`) and the results are stated once, for every instance: they use only the contract's
rules (through the protocol's steps, `Proofs/RwRead/`) and never unfold an implementation. An
instance supplies a translation's names, the lock value `main` stores with its bytes
(`lockBytes`), and the code equations; it proves nothing about the protocol.

- `writer_spec`: the writer's two increments of `n`, each under the write lock.
- `readShared_spec`: a read of `n` under the read lock: the value is the writer's increments at
  the time of `lockSharedUncancelable` (`cnt Y`, with the threads' fact `Thr Y`: `0..2`, and `2`
  after the join).
-/

namespace Zig
namespace RwRead

open Conc Conc.Proto Full Full.FAssn Client

/-- The bytes of a fresh `Io.RwLock`: its state 0 (at 0); its semaphore's permit count 0 (at 8),
mutex word `unlocked` (at 16), condition's state and epoch 0 (at 20 and 24); its mutex's word
`unlocked` (at 32); the paddings (28..32, 36..40) are undefined. -/
def lockBytes : Array Byte :=
  Enc.fields 40 [(0, Enc.encode (0 : BitVec 64)), (8, Enc.encode (0 : BitVec 64)),
    (16, Enc.encode (0 : BitVec 32)), (20, Enc.encode (0 : BitVec 32)),
    (24, Enc.encode (0 : BitVec 32)), (32, Enc.encode (0 : BitVec 32))]

namespace IoRwReadCode

variable {Tgt σ E μL : Type}

/-- `readShared` in normal form: the lock's `lockShared` (at `p + 16`), the load of `n` (at
`p + 56`), `unlockShared`; the `io` of each call is read from the `Shared`. `fin` is the generated
match on the function's exit. -/
def readOf [Inhabited σ] (lockShared unlockShared : Ptr → Io → ConcM Tgt Unit)
    (ret : BitVec 32 → E) (fin : E → ConcM Tgt (BitVec 32)) (p : Ptr) :
    ConcM Tgt (BitVec 32) := do
  let e ← StateT.run' ((do
      let pl ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lockShared pl io)
      let pn ← callMC (ptrProject p (·.add 56))
      let v ← Zig.load (BitVec 32) 4 pn
      let pl ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (unlockShared pl io)
      pure (ret v)) : CM Tgt σ E) default
  fin e

/-- The start of both `main`s in normal form, up to the spawn's success: the `Shared` (a stack
block; the locals `init` hold its pointer, `bOf`), the stores of `io`, the lock (`zL`) and
`n = 0`, the spawn of the writer (`sw`; its failure is the result); then `k`, the rest of `main`
with the writer's thread; the free of the `Shared`, and `fin`, the match on the function's exit. -/
def mainOf [Enc μL] (sw : Ptr → Tgt) (zL : μL) (ret : Except ErrName (BitVec 32) → E)
    (k : Io → Ptr → ThreadId → CM Tgt σ E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
    (init : Ptr → σ) (bOf : σ → Ptr) (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 64 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (bOf s) io
      let pl ← callMC (ptrProject (bOf s) (·.add 16))
      Zig.store (α := μL) 8 pl zL
      let pn ← callMC (ptrProject (bOf s) (·.add 56))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => k io (bOf s) tid) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

/-- `rwLockRead` after the spawn, in normal form: a read (`read`) while the writer runs, the join,
a read after it; the result is `10 * first + last`. -/
def readTailOf (read : Ptr → ConcM Tgt (BitVec 32)) (ret : Except ErrName (BitVec 32) → E)
    (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let a ← callC (read p)
  let _ ← joinC tid
  let x ← Zig.mul false (10 : BitVec 32) a
  let b ← callC (read p)
  let y ← Zig.add false x b
  pure (ret (.ok y))

/-- `rwLockSnapshotPair` after the spawn, in normal form: two loads of `n` under one read lock
(`lockShared`, `unlockShared` at `p + 16` with `main`'s `io`), the join; the result is
`10 * first + second`. -/
def pairTailOf (lockShared unlockShared : Ptr → Io → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (io : Io) (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let pl ← callMC (ptrProject p (·.add 16))
  let _ ← callC (lockShared pl io)
  let pn ← callMC (ptrProject p (·.add 56))
  let a ← Zig.load (BitVec 32) 4 pn
  let pn ← callMC (ptrProject p (·.add 56))
  let b ← Zig.load (BitVec 32) 4 pn
  let pl ← callMC (ptrProject p (·.add 16))
  let _ ← callC (unlockShared pl io)
  let _ ← joinC tid
  let x ← Zig.mul false (10 : BitVec 32) a
  let y ← Zig.add false x b
  pure (ret (.ok y))

end IoRwReadCode

/-- `rwLockRead`'s and `rwLockSnapshotPair`'s code in a program's generated code (module doc). -/
structure IoRwReadCode (Tgt : Type) where
  /-- The reader/writer lock the code calls; its mutexes' contended value is 2. -/
  R : RwLockImpl Tgt
  hR : R.c = 2
  /-- The lock's start value, which both `main`s store (`lockBytes`). -/
  μL : Type
  [encL : Enc μL]
  zL : μL
  zL_bytes : Enc.encode zL = lockBytes
  /-- The writer: two increments of `n` (at 56), each under the write lock (at 16). -/
  W : CountWorker Tgt R.lock R.unlock 16 56
  /-- The writer's spawn target and its reader; the spawn targets: the writer's runs the writer. -/
  sw : Ptr → Tgt
  wOf : Tgt → Option Ptr
  hsw : ∀ p, wOf (sw p) = some p := by intros; rfl
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, wOf tgt = some p → dispatch tgt = (fun _ => ()) <$> W.work p
  /-- `readShared`: its locals and exit, the generated match on its exit. -/
  σr : Type
  [inhr : Inhabited σr]
  Er : Type
  rret : BitVec 32 → Er
  rfin : Er → ConcM Tgt (BitVec 32)
  rfin_ret : ∀ v, rfin (rret v) = pure v := by intros; rfl
  readShared : Ptr → ConcM Tgt (BitVec 32)
  read_eq : ∀ p, readShared p =
    IoRwReadCode.readOf (σ := σr) R.lockShared R.unlockShared rret rfin p
  /-- `rwLockRead`'s `main`: its frame, the generated match after the spawn (at its success, the
  reads around the join), its code. -/
  F1 : MainFrame Tgt
  k1 : Io → Ptr → ThreadId → CM Tgt F1.σ F1.E
  k1_eq : ∀ io p tid, k1 io p tid = IoRwReadCode.readTailOf readShared F1.ret p tid := by
    intros; rfl
  readMain : Io → ConcM Tgt (Except ErrName (BitVec 32))
  readMain_eq : ∀ io, readMain io = IoRwReadCode.mainOf sw zL F1.ret k1 F1.fin F1.init F1.bOf io
  /-- `rwLockSnapshotPair`'s `main`, as `rwLockRead`'s with both loads under one read lock. -/
  F2 : MainFrame Tgt
  k2 : Io → Ptr → ThreadId → CM Tgt F2.σ F2.E
  k2_eq : ∀ io p tid, k2 io p tid =
    IoRwReadCode.pairTailOf R.lockShared R.unlockShared F2.ret io p tid := by intros; rfl
  pairMain : Io → ConcM Tgt (Except ErrName (BitVec 32))
  pairMain_eq : ∀ io, pairMain io = IoRwReadCode.mainOf sw zL F2.ret k2 F2.fin F2.init F2.bOf io

namespace IoRwReadCode

attribute [instance] IoRwReadCode.encL IoRwReadCode.inhr

-- Unification must not unfold `WP` into the program (as in `Proofs/Handoff/IoCode.lean`).
attribute [local irreducible] Proto.WP

variable {Tgt : Type} (K : IoRwReadCode Tgt)

/-! ## The writer -/

/-- The writer's loop invariant: thread `t` did `get1` increments and holds no lock. -/
def wrInv (rp : Res) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) :
    Prop :=
  m.current = t ∧ ∃ k, (proto K.wOf).inv (upd G t (gO rp (.wr k))) m ∧
    (K.W.get1 s).toNat = k ∧ k ≤ 2

/-- The writer's loop ends after 2 increments. -/
def wrPost (rp : Res) (t : ThreadId) (r : K.W.E × K.W.σ) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = K.W.stop ∧ m.current = t ∧ ∃ k, (proto K.wOf).inv (upd G t (gO rp (.wr k))) m ∧ k = 2

/-- One run of the writer's loop: `io`, `lockUncancelable`, the increment of `n`, `io`, `unlock`.
Walked by `fsym` in its `WP` mode, with the protocol's steps and the lock's contract as rules. -/
theorem loop_body (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (h : K.wrInv rp t s G m d) :
    (proto K.wOf).WP t ((K.W.body cPtr).run s) (fun r G' m' d' =>
      if K.W.again r.1 then K.wrInv rp t r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.W.σ) => 0) s)
      else K.wrPost rp t r G' m' d') G m d := by
  obtain ⟨hc, k, hi, hk, hle⟩ := h
  rw [K.W.body_eq, CountWorker.bodyOf]
  fsym [wp_tickO (wOf := K.wOf) hp,
    WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    wp_ioAt (wOf := K.wOf) (gO_live _ _), wp_ioAt (wOf := K.wOf) (gW_live _ _ _),
    wp_lock (wOf := K.wOf) K.R K.hR rfl _ hp,
    wp_ownN (wOf := K.wOf), wp_own (wOf := K.wOf),
    wp_unlockN (wOf := K.wOf) K.R K.hR rfl _ _ hp,
    K.W.get_set, K.W.again_rep, K.W.again_stop, wrInv, wrPost]

/-- The writer: two runs of its loop. -/
theorem writer_spec (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (hi : (proto K.wOf).inv (upd G t (gO rp (.wr 0))) m) (hc : m.current = t) :
    (proto K.wOf).WP t (K.W.work cPtr) (fun _ G' m' _ => m'.current = t ∧
      (proto K.wOf).inv (upd G' t (gO rp (.wr 2))) m') G m d := by
  rw [K.W.work_eq, CountWorker.workOf]
  fsym [WP.loop _ _ (K.wrInv rp t) (fun _ => 0) (K.wrPost rp t) (K.loop_body rp hp t),
    K.W.get_set, K.W.k_stop, K.W.fin_ret, wrInv, wrPost]

/-- **The spawn targets**: a target the protocol admits is the writer's on the `Shared`, so
`dispatch` runs the writer, then its end (`kid_end`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (proto K.wOf).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (proto K.wOf).inv G m) :
    (proto K.wOf).WP u (K.dispatch tgt) ((proto K.wOf).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hplain, rfl⟩ := hg
  have hu1 : u = 1 :=
    ((thr_of hi).wr (u := u) (k := 0) (by show (G u).2.x = _; rw [hgu]; rfl)).1
  subst hu1
  have hcur : (proto K.wOf).inv G { m with current := 1 } := by
    obtain ⟨-, -, -, h⟩ :=
      (fits (wOf := K.wOf)).m.cur 1 hi (by rw [hgu]; exact gO_live rp (.wr 0))
    exact h
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.writer_spec rp (Res.plain_of hplain) 1 G _ d
    (by rw [show gO rp (.wr 0) = G 1 from hgu.symm, upd_same]; exact hcur) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact kid_end (FAssn.Unshared.plain rp hplain) hi'

/-! ## `readShared` and `main`'s reads -/

/-- `readShared` by a thread at the place `y`: `io`, `lockSharedUncancelable`, the load of `n`
through the share, `io`, `unlockShared`. Its value is the writer's increments at the time of the
lock (`cnt Y`, at client parts `Y` with the threads' fact and the caller at `y`). -/
theorem readShared_spec (rp : Res) (hp : rp.Plain) (t : ThreadId) (y : Ph) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (hi : (proto K.wOf).inv (upd G t (gO rp y)) m) (hc : m.current = t) :
    (proto K.wOf).WP t (K.readShared cPtr) (fun v G' m' _ => m'.current = t ∧
      (∃ (Y : ThreadId → Ph) (ts : Array ThreadRec), Thr Y ts ∧ Y t = y ∧
        v = BitVec.ofNat 32 (cnt Y)) ∧
      (proto K.wOf).inv (upd G' t (gO rp y)) m') G m d := by
  rw [K.read_eq, readOf]
  fsym [WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    wp_ioAt (wOf := K.wOf) (gO_live _ _), wp_ioAt (wOf := K.wOf) (gR_live _ _ _ _),
    wp_lockShared (wOf := K.wOf) K.R K.hR rfl _ hp,
    wp_loadShare (wOf := K.wOf),
    wp_unlockShared (wOf := K.wOf) K.R K.hR rfl _ hp, K.rfin_ret]

/-- `main`'s read of `n` while the writer runs (`readShared_spec` at `run`): 0, 1 or 2. -/
theorem readShared_run (rp : Res) (hp : rp.Plain) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G 0 (gO rp .run)) m) (hc : m.current = 0) :
    (proto K.wOf).WP 0 (K.readShared cPtr) (fun v G' m' _ => m'.current = 0 ∧ v.toNat ≤ 2 ∧
      (proto K.wOf).inv (upd G' 0 (gO rp .run)) m') G m d := by
  refine WP.mono ?_ (K.readShared_spec rp hp 0 .run G m d hi hc)
  rintro v G' m' _ ⟨hc', ⟨Y, ts, hT, -, rfl⟩, hi'⟩
  refine ⟨hc', ?_, hi'⟩
  show (BitVec.ofNat 32 (cnt Y)).toNat ≤ 2
  rw [BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) hT.cnt_le

/-- `main`'s read of `n` after its join (`readShared_spec` at `done`): 2. -/
theorem readShared_done (rp : Res) (hp : rp.Plain) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G 0 (gO rp .done)) m) (hc : m.current = 0) :
    (proto K.wOf).WP 0 (K.readShared cPtr) (fun v G' m' _ => m'.current = 0 ∧ v.toNat = 2 ∧
      (proto K.wOf).inv (upd G' 0 (gO rp .done)) m') G m d := by
  refine WP.mono ?_ (K.readShared_spec rp hp 0 .done G m d hi hc)
  rintro v G' m' _ ⟨hc', ⟨Y, ts, hT, h0, rfl⟩, hi'⟩
  refine ⟨hc', ?_, hi'⟩
  show (BitVec.ofNat 32 (cnt Y)).toNat = 2
  rw [hT.done h0]
  rfl

/-! ## The two `main`s -/

/-- **`rwLockRead`'s `main`**, from the start memory `m₀` of a translation with no globals: the
`Shared` on its stack starts the protocol (`inv_start`), the spawn, a read while the writer runs,
the join, the read after it, the free. -/
theorem read_main {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (io : Io)
    (d : Nat) : (proto K.wOf).WP 0 (K.readMain io) QRead G0 { m₀ with current := 0 } d := by
  subst hm₀
  cases io
  have := FOwned.start0_facts (σ := σ₀) (m := Mem.ofGlobals σ₀ []) rfl
  have hzL : (Enc.encode K.zL).size = 40 := by rw [K.zL_bytes]; decide +kernel
  rw [K.readMain_eq, mainOf]
  fsym [FTriple.allocStack', inv_start (wOf := K.wOf), inv_spawn (wOf := K.wOf), K.readShared_run,
    inv_joins (wOf := K.wOf), wp_join (wOf := K.wOf), WP.liftMem_mul, K.readShared_done,
    wp_free (wOf := K.wOf), QRead.of_toNat, K.hsw, K.F1.b_init, K.F1.fin_ret, K.k1_eq,
    readTailOf, K.zL_bytes, lockBytes]

/-- **`rwLockSnapshotPair`'s `main`**: as `read_main`, with both loads of `n` under one read
lock. -/
theorem pair_main {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (io : Io)
    (d : Nat) : (proto K.wOf).WP 0 (K.pairMain io) QPair G0 { m₀ with current := 0 } d := by
  subst hm₀
  cases io
  have := FOwned.start0_facts (σ := σ₀) (m := Mem.ofGlobals σ₀ []) rfl
  have hzL : (Enc.encode K.zL).size = 40 := by rw [K.zL_bytes]; decide +kernel
  rw [K.pairMain_eq, mainOf]
  fsym [FTriple.allocStack', inv_start (wOf := K.wOf), inv_spawn (wOf := K.wOf),
    WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    wp_lockShared (wOf := K.wOf) K.R K.hR rfl,
    wp_loadShare (wOf := K.wOf),
    wp_unlockShared (wOf := K.wOf) K.R K.hR rfl,
    inv_joins (wOf := K.wOf), wp_join (wOf := K.wOf), WP.liftMem_mul,
    wp_free (wOf := K.wOf), QPair.of_toNat, Thr.cnt_le, K.hsw, K.F2.b_init, K.F2.fin_ret, K.k2_eq,
    pairTailOf, K.zL_bytes, lockBytes]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io)

include henv

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`): the
first read sees 0, 1 or 2 increments, the read after the join sees both. -/
theorem read_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.readMain io) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 := by
  obtain ⟨_, _, hq⟩ := (proto K.wOf).run_sound env (Proto.of_available henv) K.dispatch G0
    K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.read_main rfl io) h
  exact QRead.result hq

/-- **No run of `rwLockRead` gives an error**: no data race on `n`, no deadlock, no panic, under
every schedule. -/
theorem read_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.readMain io) (Mem.ofGlobals σ₀ [])).run ≠
      some (.error e) :=
  (proto K.wOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.read_main rfl io)

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule** (every oracle `o`, every
`fuel`): both loads are under one read lock and read one value, 0, 1 or 2 increments. -/
theorem pair_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.pairMain io) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 := by
  obtain ⟨_, _, hq⟩ := (proto K.wOf).run_sound env (Proto.of_available henv) K.dispatch G0
    K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.pair_main rfl io) h
  exact QPair.result hq

/-- **No run of `rwLockSnapshotPair` gives an error**: no data race on `n`, no deadlock, no
panic, under every schedule. -/
theorem pair_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.pairMain io) (Mem.ofGlobals σ₀ [])).run ≠
      some (.error e) :=
  (proto K.wOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.pair_main rfl io)

end Results

end IoRwReadCode

end RwRead
end Zig
