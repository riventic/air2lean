import Proofs.Counted.Loop
import Proofs.RwRead.Start
import Proofs.RwRead.Threads
import Proofs.RwRead.Stop

/-!
# `rwLockRead` and `rwLockSnapshotPair`, once for every translation and every implementation

The two reader/writer lock clients of `examples/sync` as a code structure (`RwReadCode`): the
programs' generated functions with their unfolding equations over a normal form (`writer`: the
counted loop of `Proofs/Counted/Loop.lean`, under the write lock; `readShared`: `readOf`; the two
`main`s: `mainOf` with the tails `readTailOf` and `pairTailOf`), and the lock the code calls as
its contract (`RwLockImpl`). The walks (`writer_wp`, `readShared_wp`, `read_wp`, `pair_wp`) and
the results (`read_spec`, `read_safe`, `pair_spec`, `pair_safe`) are stated once, for every
instance: they use only the contract's rules (through the protocol's operations,
`Proofs/RwRead/Ops.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the value its `main`s store into the lock
with its bytes) and the code equations; it proves nothing about the protocol.

- `writer_wp`: the writer's two increments of `n`, each under the write lock.
- `readShared_wp`: a read of `n` under the read lock: the value is the writer's increments at
  the time of the shared lock (`cnt Y`, with the threads' fact `Thr Y`: `0..2`, and `2` after
  the join).

The `Shared`'s layout: `io` at 0, the lock at 16 (its state word at 16, its semaphore at 24, its
outer mutex at 48), `n` at 56.
-/

namespace Zig
namespace RwRead

open Conc Conc.Proto Full Full.FAssn

namespace RwReadCode

variable {Tgt σ E μ : Type}

/-- `readShared` in normal form: the shared lock (at `p + 16`), the load of `n` (at `p + 56`),
the shared unlock; `fin` is the generated match on the function's exit. The `io` of each call is
read from the `Shared`. -/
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

/-- `rwLockRead`'s `main` after its spawn, in normal form: a read while the writer runs, the
join, the read after it; the result is `10 * first + last`. -/
def readTailOf (readShared : Ptr → ConcM Tgt (BitVec 32))
    (ret : Except ErrName (BitVec 32) → E) (_ : Io) (p : Ptr) (tid : ThreadId) :
    CM Tgt σ E := do
  let a ← callC (readShared p)
  let _ ← joinC tid
  let x ← Zig.mul false (10 : BitVec 32) a
  let b ← callC (readShared p)
  let y ← Zig.add false x b
  pure (ret (.ok y))

/-- `rwLockSnapshotPair`'s `main` after its spawn, in normal form: both loads of `n` under one
shared lock, then the join; the result is `10 * first + second`. -/
def pairTailOf (lockShared unlockShared : Ptr → Io → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (io : Io) (p : Ptr) (tid : ThreadId) :
    CM Tgt σ E := do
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

/-- A `main` in normal form: the `Shared` (a stack block; the locals `init` hold its pointer,
`cOf`), the stores of its fields (`zL`: the lock's start value), the spawn of the writer (`sw`;
its failure is the result), then the program's `tail`; the free of the `Shared`, and `fin`, the
match on the function's exit. -/
def mainOf [Enc μ] (sw : Ptr → Tgt) (zL : μ) (ret : Except ErrName (BitVec 32) → E)
    (tail : Io → Ptr → ThreadId → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (cOf : σ → Ptr)
    (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 64 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (cOf s) io
      let pl ← callMC (ptrProject (cOf s) (·.add 16))
      Zig.store (α := μ) 8 pl zL
      let pn ← callMC (ptrProject (cOf s) (·.add 56))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let t ← spawnC (sw (cOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => tail io (cOf s) tid) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end RwReadCode

/-- The code of `rwLockRead` and `rwLockSnapshotPair` in a program's generated code (module
doc). -/
structure RwReadCode (Tgt : Type) where
  /-- The reader/writer lock the code calls; its mutexes' contended value is the protocol's. -/
  Lk : RwLockImpl Tgt
  hLk : Lk.c = 2
  /-- The lock's start value, which each `main` stores: no reader and no writer, a semaphore
  with no permit, free mutexes. -/
  μ : Type
  [enc : Enc μ]
  zL : μ
  zL_bytes : Enc.encode zL = Enc.fields 40 [(0, Enc.encode (0 : BitVec 64)),
    (32, Enc.encode (0 : BitVec 32)), (8, Enc.fields 24 [(0, Enc.encode (0 : BitVec 64)),
      (8, Enc.encode (0 : BitVec 32)), (12, Enc.encode (0 : BitVec 64))])]
  /-- `writer`: the counted loop under the write lock. -/
  W : Counted.Code Tgt Lk.lock Lk.unlock 16 56
  /-- `readShared`: its locals and exit, the generated match on its exit. -/
  σs : Type
  [inhs : Inhabited σs]
  Es : Type
  sret : BitVec 32 → Es
  sfin : Es → ConcM Tgt (BitVec 32)
  sfin_ret : ∀ v, sfin (sret v) = pure v := by intros; rfl
  readShared : Ptr → ConcM Tgt (BitVec 32)
  readShared_eq : ∀ p, readShared p =
    RwReadCode.readOf (σ := σs) Lk.lockShared Lk.unlockShared sret sfin p
  /-- The writer's spawn target and its reader; the writer's target runs `writer`. -/
  sw : Ptr → Tgt
  wOf : Tgt → Option Ptr
  hsw : ∀ p, wOf (sw p) = some p := by intros; rfl
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, wOf tgt = some p → dispatch tgt = (fun _ => ()) <$> W.work p
  /-- `rwLockRead`'s `main`: its locals (with the `Shared`'s pointer) and its exit. -/
  σr : Type
  initr : Ptr → σr
  cOfr : σr → Ptr
  c_initr : ∀ p, cOfr (initr p) = p := by intros; rfl
  Er : Type
  retr : Except ErrName (BitVec 32) → Er
  finr : Er → ConcM Tgt (Except ErrName (BitVec 32))
  finr_ret : ∀ v, finr (retr v) = pure v := by intros; rfl
  read : Io → ConcM Tgt (Except ErrName (BitVec 32))
  read_eq : ∀ io, read io = RwReadCode.mainOf sw zL retr
    (RwReadCode.readTailOf readShared retr) finr initr cOfr io
  /-- `rwLockSnapshotPair`'s `main`: its locals (with the `Shared`'s pointer) and its exit. -/
  σp : Type
  initp : Ptr → σp
  cOfp : σp → Ptr
  c_initp : ∀ p, cOfp (initp p) = p := by intros; rfl
  Ep : Type
  retp : Except ErrName (BitVec 32) → Ep
  finp : Ep → ConcM Tgt (Except ErrName (BitVec 32))
  finp_ret : ∀ v, finp (retp v) = pure v := by intros; rfl
  pair : Io → ConcM Tgt (Except ErrName (BitVec 32))
  pair_eq : ∀ io, pair io = RwReadCode.mainOf sw zL retp
    (RwReadCode.pairTailOf Lk.lockShared Lk.unlockShared retp) finp initp cOfp io

namespace RwReadCode

attribute [instance] RwReadCode.enc RwReadCode.inhs

-- Unification must not unfold `WP` into the program (as in `Proofs/Sync/Mutex.lean`).
attribute [local irreducible] Proto.WP

variable {Tgt : Type} (K : RwReadCode Tgt)

/-! ## `writer` -/

/-- `writer`'s loop invariant: thread `t` did `cnt` increments and holds no lock. -/
def wrInv (rp : Res) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) :
    Prop :=
  m.current = t ∧ ∃ k, (proto K.wOf).inv (upd G t (gO rp (.wr k))) m ∧
    (K.W.cnt s).toNat = k ∧ k ≤ 2

/-- `writer`'s loop ends after 2 increments. -/
def wrPost (rp : Res) (t : ThreadId) (r : K.W.E × K.W.σ) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = K.W.stop ∧ m.current = t ∧ ∃ k, (proto K.wOf).inv (upd G t (gO rp (.wr k))) m ∧ k = 2

/-- One run of `writer`'s loop: `io`, `lockUncancelable`, the increment of `n`, `io`, `unlock`.
Walked by `fsym` in its `WP` mode, with the protocol's steps and the lock's contract as rules. -/
theorem loop_body (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (h : K.wrInv rp t s G m d) :
    (proto K.wOf).WP t ((K.W.body cPtr).run s) (fun r G' m' d' =>
      if K.W.again r.1 then K.wrInv rp t r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.W.σ) => 0) s)
      else K.wrPost rp t r G' m' d') G m d := by
  obtain ⟨hc, k, hi, hk, hle⟩ := h
  rw [K.W.body_eq, Counted.bodyOf]
  fsym [wp_tickO (wOf := K.wOf) hp,
    WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    wp_ioAt (wOf := K.wOf) (gO_live _ _), wp_ioAt (wOf := K.wOf) (gW_live _ _ _),
    wp_lock (wOf := K.wOf) K.Lk K.hLk rfl _ hp,
    wp_ownN (wOf := K.wOf), wp_own (wOf := K.wOf),
    wp_unlockN (wOf := K.wOf) K.Lk K.hLk rfl _ _ hp,
    K.W.kB_mid, K.W.kB_stop, Counted.stepOf, K.W.cnt_set, K.W.again_rep, K.W.again_stop,
    wrInv, wrPost]

/-- **`writer`**: two runs of its loop. -/
theorem writer_wp (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (hi : (proto K.wOf).inv (upd G t (gO rp (.wr 0))) m) (hc : m.current = t) :
    (proto K.wOf).WP t (K.W.work cPtr) (fun _ G' m' _ => m'.current = t ∧
      (proto K.wOf).inv (upd G' t (gO rp (.wr 2))) m') G m d := by
  rw [K.W.work_eq, Counted.workOf]
  fsym [WP.loop _ _ (K.wrInv rp t) (fun _ => 0) (K.wrPost rp t) (K.loop_body rp hp t),
    K.W.cnt_set, K.W.kW_stop, K.W.fin_ret, wrInv, wrPost]

/-- **The spawn targets**: a target the protocol admits is the writer's on the `Shared`, so
`dispatch` runs `writer`, then its end (`kid_end`). -/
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
  refine WP.map (WP.mono ?_ (K.writer_wp rp (Res.plain_of hplain) 1 G _ d
    (by rw [show gO rp (.wr 0) = G 1 from hgu.symm, upd_same]; exact hcur) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact kid_end (FAssn.Unshared.plain rp hplain) hi'

/-! ## `readShared` -/

/-- **`readShared`** by a thread at the place `y`: `io`, the shared lock, the load of `n` through
the share, `io`, the shared unlock. Its value is the writer's increments at the time of the lock
(`cnt Y`, at client parts `Y` with the threads' fact and the caller at `y`). -/
theorem readShared_wp (rp : Res) (hp : rp.Plain) (t : ThreadId) (y : Ph) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (hi : (proto K.wOf).inv (upd G t (gO rp y)) m) (hc : m.current = t) :
    (proto K.wOf).WP t (K.readShared cPtr) (fun v G' m' _ => m'.current = t ∧
      (∃ (Y : ThreadId → Ph) (ts : Array ThreadRec), Thr Y ts ∧ Y t = y ∧
        v = BitVec.ofNat 32 (cnt Y)) ∧
      (proto K.wOf).inv (upd G' t (gO rp y)) m') G m d := by
  rw [K.readShared_eq, readOf]
  fsym [WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    wp_ioAt (wOf := K.wOf) (gO_live _ _), wp_ioAt (wOf := K.wOf) (gR_live _ _ _ _),
    wp_lockShared (wOf := K.wOf) K.Lk K.hLk rfl _ hp,
    wp_loadShare (wOf := K.wOf),
    wp_unlockShared (wOf := K.wOf) K.Lk K.hLk rfl _ hp, K.sfin_ret]

/-- `main`'s read of `n` while the writer runs (`readShared_wp` at `run`): 0, 1 or 2. -/
theorem readShared_run (rp : Res) (hp : rp.Plain) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G 0 (gO rp .run)) m) (hc : m.current = 0) :
    (proto K.wOf).WP 0 (K.readShared cPtr) (fun v G' m' _ => m'.current = 0 ∧ v.toNat ≤ 2 ∧
      (proto K.wOf).inv (upd G' 0 (gO rp .run)) m') G m d := by
  refine WP.mono ?_ (K.readShared_wp rp hp 0 .run G m d hi hc)
  rintro v G' m' _ ⟨hc', ⟨Y, ts, hT, -, rfl⟩, hi'⟩
  refine ⟨hc', ?_, hi'⟩
  show (BitVec.ofNat 32 (cnt Y)).toNat ≤ 2
  rw [BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) hT.cnt_le

/-- `main`'s read of `n` after its join (`readShared_wp` at `done`): 2. -/
theorem readShared_done (rp : Res) (hp : rp.Plain) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G 0 (gO rp .done)) m) (hc : m.current = 0) :
    (proto K.wOf).WP 0 (K.readShared cPtr) (fun v G' m' _ => m'.current = 0 ∧ v.toNat = 2 ∧
      (proto K.wOf).inv (upd G' 0 (gO rp .done)) m') G m d := by
  refine WP.mono ?_ (K.readShared_wp rp hp 0 .done G m d hi hc)
  rintro v G' m' _ ⟨hc', ⟨Y, ts, hT, h0, rfl⟩, hi'⟩
  refine ⟨hc', ?_, hi'⟩
  show (BitVec.ofNat 32 (cnt Y)).toNat = 2
  rw [hT.done h0]
  rfl

/-! ## The `main`s -/

/-- **`rwLockRead`'s `main`**, from the start memory `m₀` of a translation with no globals: the
`Shared` on its stack starts the protocol (`inv_start`), the spawn, a read while the writer runs,
the join, the read after it, the free. -/
theorem read_wp {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (io : Io) (d : Nat) :
    (proto K.wOf).WP 0 (K.read io) QRead G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨ho, hpl, hth, hat, hq, hb⟩ := FOwned.start0_facts hm₀
  clear hm₀
  have hzL : (Enc.encode K.zL).size = 40 := by rw [K.zL_bytes]; decide +kernel
  rw [K.read_eq, mainOf]
  fsym [FTriple.allocStack', inv_start (wOf := K.wOf), inv_spawn (wOf := K.wOf),
    K.readShared_run, inv_joins (wOf := K.wOf), wp_join (wOf := K.wOf), WP.liftMem_mul,
    K.readShared_done, wp_free (wOf := K.wOf), QRead.of_toNat,
    K.hsw, K.c_initr, K.zL_bytes, K.finr_ret, readTailOf, hb]

/-- **`rwLockSnapshotPair`'s `main`**: as `read_wp`, with both loads of `n` under one read
lock. -/
theorem pair_wp {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (io : Io) (d : Nat) :
    (proto K.wOf).WP 0 (K.pair io) QPair G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨ho, hpl, hth, hat, hq, hb⟩ := FOwned.start0_facts hm₀
  clear hm₀
  have hzL : (Enc.encode K.zL).size = 40 := by rw [K.zL_bytes]; decide +kernel
  rw [K.pair_eq, mainOf]
  fsym [FTriple.allocStack', inv_start (wOf := K.wOf), inv_spawn (wOf := K.wOf),
    WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    wp_lockShared (wOf := K.wOf) K.Lk K.hLk rfl,
    wp_loadShare (wOf := K.wOf),
    wp_unlockShared (wOf := K.wOf) K.Lk K.hLk rfl,
    inv_joins (wOf := K.wOf), wp_join (wOf := K.wOf), WP.liftMem_mul,
    wp_free (wOf := K.wOf), QPair.of_toNat, Thr.cnt_le,
    K.hsw, K.c_initp, K.zL_bytes, K.finp_ret, pairTailOf, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io)

include henv

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`):
the first read sees 0, 1 or 2 increments, the read after the join sees both. -/
theorem read_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.read io) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 := by
  obtain ⟨_, _, hq⟩ := (proto K.wOf).run_sound env (Proto.of_available henv) K.dispatch G0
    K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.read_wp rfl io) h
  exact QRead.result hq

/-- **No run of `rwLockRead` gives an error**: no data race on `n`, no deadlock, no panic, under
every schedule. -/
theorem read_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.read io) (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  (proto K.wOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.read_wp rfl io)

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule** (every oracle `o`, every
`fuel`): both loads are under one read lock and read one value, 0, 1 or 2 increments. -/
theorem pair_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.pair io) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 := by
  obtain ⟨_, _, hq⟩ := (proto K.wOf).run_sound env (Proto.of_available henv) K.dispatch G0
    K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.pair_wp rfl io) h
  exact QPair.result hq

/-- **No run of `rwLockSnapshotPair` gives an error**: no data race on `n`, no deadlock, no
panic, under every schedule. -/
theorem pair_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.pair io) (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  (proto K.wOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.pair_wp rfl io)

end Results

end RwReadCode

end RwRead
end Zig
